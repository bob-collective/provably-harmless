#!/usr/bin/env node
// The GitHub App: checks each pull request in a container and reports a check run.
//
// Needs HARMLESS_APP_ID, HARMLESS_APP_KEY (PEM) and HARMLESS_WEBHOOK_SECRET, Docker, git, and the image:
//   docker build -t provably-harmless -f policy/Dockerfile .
import { spawn } from 'node:child_process';
import { createHmac, createSign, timingSafeEqual } from 'node:crypto';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { client, file, name, publish, weakened } from './github.mjs';

const base64 = (value) => Buffer.from(typeof value === 'string' ? value : JSON.stringify(value)).toString('base64url');

/** Proves to GitHub that this is the App. */
export function identity(app, key, now = Math.floor(Date.now() / 1000)) {
  const body = `${base64({ alg: 'RS256', typ: 'JWT' })}.${base64({ iat: now - 60, exp: now + 540, iss: app })}`;
  return `${body}.${createSign('RSA-SHA256').update(body).sign(key, 'base64url')}`;
}

export function genuine(secret, body, signature = '') {
  const expected = Buffer.from(`sha256=${createHmac('sha256', secret).update(body).digest('hex')}`);
  const given = Buffer.from(signature);
  return expected.length === given.length && timingSafeEqual(expected, given);
}

/** The commit an event asks us to check, if any. */
export function request(event, payload) {
  const { repository: repo, installation } = payload;
  if (!repo || !installation) return undefined;
  const wanted = (sha, base) => ({ repo: repo.full_name, id: repo.id, installation: installation.id, sha, base });
  if (event === 'pull_request' && ['opened', 'reopened', 'synchronize'].includes(payload.action)) {
    return wanted(payload.pull_request.head.sha, payload.pull_request.base.sha);
  }
  if (event === 'push' && payload.ref === `refs/heads/${repo.default_branch}` && !payload.deleted) return wanted(payload.after, payload.before);
  if (event === 'check_run' && payload.action === 'rerequested' && payload.check_run.name === name) {
    return wanted(payload.check_run.head_sha, payload.check_run.pull_requests[0]?.base.sha);
  }
}

const run = (command, args, options = {}) =>
  new Promise((done, fail) => {
    const child = spawn(command, args, { stdio: ['ignore', 'ignore', 'pipe'], ...options });
    let err = '';
    child.stderr.on('data', (d) => (err = (err + d).slice(-4000)));
    child.on('error', fail);
    child.on('close', (code) => (options.accept?.includes(code) || code === 0 ? done() : fail(new Error(`${command} failed (${code})\n${err}`))));
  });

/** Only `fetch` has a network, and it runs no code from the repository. */
export const contain = (dir, stage) => {
  const args = ['run', '--rm', '--name', `${basename(dir)}-${stage}`, '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges', '--pids-limit', '4096', '--memory', process.env.HARMLESS_MEMORY ?? '24g', '--cpus', process.env.HARMLESS_CPUS ?? '8', '--read-only', '--tmpfs', '/tmp:exec,size=4g', '-v', `${dir}/repo:/repo${stage === 'fetch' ? '' : ':ro'}`, '-v', `${dir}/work:/work`];
  if (stage !== 'fetch') args.push('--network', 'none');
  return run('docker', [...args, process.env.HARMLESS_IMAGE ?? 'provably-harmless', stage, '/repo'], { accept: stage === 'check' ? [0, 1] : [0], timeout: 3_600_000 });
};

export async function review(job, { app, key, contained = contain, api: base, git = 'https://github.com' }) {
  const { token } = await client(identity(app, key), base)('POST', `/app/installations/${job.installation}/access_tokens`, { repository_ids: [job.id], permissions: { contents: 'read', checks: 'write' } });
  const api = client(token, base);
  const settings = (await file(api, job.repo, 'harmless.json', job.sha)) ?? (await file(api, job.repo, '.github/harmless.json', job.sha));
  if (!settings) return 'not configured';
  const { id } = await api('POST', `/repos/${job.repo}/check-runs`, { name, head_sha: job.sha, status: 'in_progress', output: { title: 'Reading the code', summary: 'The code is being compiled and Lean is checking it against the policies.' } });
  const dir = mkdtempSync(join(tmpdir(), 'harmless-'));
  try {
    mkdirSync(join(dir, 'repo'));
    mkdirSync(join(dir, 'work'));
    const auth = `AUTHORIZATION: basic ${Buffer.from(`x-access-token:${token}`).toString('base64')}`;
    const env = { ...process.env, GIT_CONFIG_COUNT: '1', GIT_CONFIG_KEY_0: 'http.extraheader', GIT_CONFIG_VALUE_0: auth, GIT_TERMINAL_PROMPT: '0' };
    await run('git', ['init', '-q', join(dir, 'repo')]);
    await run('git', ['-C', join(dir, 'repo'), 'fetch', '-q', '--depth', '1', `${git}/${job.repo}.git`, job.sha], { env });
    await run('git', ['-C', join(dir, 'repo'), 'checkout', '-q', 'FETCH_HEAD']);
    rmSync(join(dir, 'repo/.git'), { recursive: true });
    // The container runs as an unprivileged user of its own.
    for (const part of ['.', 'repo', 'work']) chmodSync(join(dir, part), 0o777);
    for (const stage of ['fetch', 'extract', 'check']) await contained(dir, stage);
    const report = join(dir, 'work/report.json');
    if (!existsSync(report)) throw new Error('no report');
    const lock = 'harmless.lock.json';
    const changes = /[^0]/.test(job.base ?? '') ? weakened(await file(api, job.repo, lock, job.base), await file(api, job.repo, lock, job.sha)) : [];
    await publish(api, job.repo, id, JSON.parse(readFileSync(report)), changes);
    return 'done';
  } catch (error) {
    const lines = error.message.replaceAll(token, '…').split('\n').slice(-30).join('\n');
    await api('PATCH', `/repos/${job.repo}/check-runs/${id}`, { status: 'completed', conclusion: 'failure', output: { title: 'The check could not run', summary: `\`\`\`\n${lines}\n\`\`\`` } });
    throw error;
  } finally {
    // A stage that ran out of time leaves its container behind. Files it created belong to its user.
    await run('docker', ['rm', '-f', ...['fetch', 'extract', 'check'].map((stage) => `${basename(dir)}-${stage}`)]).catch(() => {});
    await run('docker', ['run', '--rm', '--user', '0', '--network', 'none', '--entrypoint', 'rm', '-v', `${dir}:/dir`, process.env.HARMLESS_IMAGE ?? 'provably-harmless', '-rf', '/dir/repo', '/dir/work']).catch(() => {});
    rmSync(dir, { recursive: true, force: true });
  }
}

export function serve({ secret, handle, log = console.error }) {
  const queue = new Map();
  let busy = false;
  const next = async () => {
    if (busy || queue.size === 0) return;
    busy = true;
    const [key, job] = queue.entries().next().value;
    queue.delete(key);
    try {
      log(`${job.repo}@${job.sha.slice(0, 8)}: ${await handle(job)}`);
    } catch (error) {
      log(`${job.repo}@${job.sha.slice(0, 8)}: ${error.message.split('\n')[0]}`);
    }
    busy = false;
    next();
  };
  return createServer((req, res) => {
    if (req.method !== 'POST' || req.url !== '/webhook') return res.writeHead(req.url === '/health' ? 200 : 404).end();
    const chunks = [];
    let size = 0;
    req.on('data', (d) => {
      size += d.length;
      if (size > 25e6) return req.destroy();
      chunks.push(d);
    });
    req.on('end', () => {
      const body = Buffer.concat(chunks);
      if (!genuine(secret, body, req.headers['x-hub-signature-256'])) return res.writeHead(401).end();
      let job;
      try {
        job = request(req.headers['x-github-event'], JSON.parse(body));
      } catch {
        return res.writeHead(400).end();
      }
      if (job) queue.set(`${job.repo}@${job.sha}`, job);
      res.writeHead(202).end();
      next();
    });
  });
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { HARMLESS_APP_ID: app, HARMLESS_APP_KEY: key, HARMLESS_WEBHOOK_SECRET: secret, PORT = '8413', HOST = '127.0.0.1' } = process.env;
  if (!app || !key || !secret) throw new Error('Set HARMLESS_APP_ID, HARMLESS_APP_KEY and HARMLESS_WEBHOOK_SECRET');
  serve({ secret, handle: (job) => review(job, { app, key }) }).listen(Number(PORT), HOST, () => console.error(`Listening on ${HOST}:${PORT}`));
}
