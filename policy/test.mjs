// Needs cargo with rustup, and Lean. Run with: node --test policy/test.mjs
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHmac, createVerify, generateKeyPairSync } from 'node:crypto';
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { contain, review, serve } from './app.mjs';
import { weakened } from './github.mjs';
import { check, sentences } from './harmless.mjs';
import { contract } from './link.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const scratch = mkdtempSync(join(tmpdir(), 'harmless-test-'));
after(() => rmSync(scratch, { recursive: true, force: true }));

/** A copy of the library with some of its promises broken. */
async function library(...features) {
  const root = join(scratch, features.join('-') || 'intact');
  cpSync(join(here, 'fixture'), root, { recursive: true, filter: (path) => !path.endsWith('/target') });
  const settings = JSON.parse(readFileSync(join(root, 'harmless.json')));
  if (features.length) settings.cargo = ['--workspace', '--features', features.join(',')];
  writeFileSync(join(root, 'harmless.json'), JSON.stringify(settings));
  return { root, outcome: await check(root, join(scratch, 'work')) };
}
const verdict = (outcome, id) => outcome.results.find((r) => r.promise.id === id);

test('an intact library keeps every promise it kept when the policies were compiled', async () => {
  const { outcome } = await library();
  assert.deepEqual(outcome.problems, []);
  assert.deepEqual(outcome.worse, []);
  assert.equal(verdict(outcome, 'email-never-to-telemetry').verdict, 'proved');
  assert.equal(verdict(outcome, 'borrowing-rule').verdict, 'proved');
  // The fixture reports the reader's number, and its policy does not say so.
  assert.equal(verdict(outcome, 'telemetry-report-contents').verdict, 'broken');
  assert.equal(outcome.conclusion, 'neutral');
});

test('an email address that leaks through a closure is traced to the call that sends it', async () => {
  const { outcome } = await library('leak-email');
  const { verdict: found, claims } = verdict(outcome, 'email-never-to-telemetry');
  assert.equal(found, 'broken');
  assert.match(claims[0].answers[0].paths[0].steps.at(-1).code, /telemetry::capture/);
  assert.equal(outcome.conclusion, 'failure');
});

test('a network address that leaks through iterator adapters is found', async () => {
  const { outcome } = await library('leak-address');
  assert.equal(verdict(outcome, 'address-never-to-telemetry').verdict, 'broken');
  assert.equal(verdict(outcome, 'email-never-to-telemetry').verdict, 'proved');
});

test('a changed limit yields the first value that shows the difference', async () => {
  const { outcome } = await library('long-loans');
  const { verdict: found, claims } = verdict(outcome, 'borrowing-rule');
  assert.equal(found, 'broken');
  const [inputs] = claims[0].answers.find((a) => a.verdict === 'refuted').cases;
  assert.equal(inputs.overdue, 31);
});

test('a dropped condition is a broken rule, not an unknown', async () => {
  const { outcome } = await library('skip-check');
  const { verdict: found, claims } = verdict(outcome, 'borrowing-rule');
  assert.equal(found, 'broken');
  const [inputs] = claims[0].answers.find((a) => a.verdict === 'refuted').cases;
  assert.equal(inputs.adult, 1);
  assert.ok(inputs.age < 18);
});

test('a new field that sounds like tracked data stops the check until someone classifies it', async () => {
  const { outcome } = await library('second-email');
  assert.match(outcome.problems.join(), /backup_email/);
  assert.equal(outcome.conclusion, 'failure');
});

test('a changed policy stops the check until it is compiled again', async () => {
  const { root } = await library('leak-email', 'long-loans');
  writeFileSync(join(root, 'Privacy.md'), readFileSync(join(root, 'Privacy.md'), 'utf8').replace('The report never contains', 'We sell books. The report never contains'));
  const outcome = await check(root, join(scratch, 'work'));
  assert.match(outcome.problems.join(), /We sell books/);
});

test('every way out in the zoo is found, and nothing else is', async () => {
  const root = join(scratch, 'policy/zoo');
  for (const part of ['zoo', 'fixture/vendor']) cpSync(join(here, part), join(scratch, 'policy', part), { recursive: true });
  const outcome = await check(root, join(scratch, 'zoo-work'));
  const found = new Set(verdict(outcome, 'secret').claims[0].answers[0].sinks.map((at) => Number(at.split(':')[1])));
  const wrong = readFileSync(join(root, 'src/lib.rs'), 'utf8').split('\n').flatMap((line, i) => {
    const mark = line.match(/\/\/ (LEAK|SAFE)$/)?.[1];
    return mark && (mark === 'LEAK') !== found.has(i + 1) ? [`${mark} ${i + 1}: ${line.trim()}`] : [];
  });
  assert.deepEqual(wrong, []);
});

test('folding a graph never changes what leads to what', () => {
  let seed = 7;
  const random = (n) => (seed = (seed * 48271) % 2147483647) % n;
  const reach = (edges, from) => {
    const seen = new Set([from]);
    for (const at of seen) for (const [a, b] of edges) if (a === at) seen.add(b);
    return seen;
  };
  for (let round = 0; round < 3000; round++) {
    const size = 2 + random(9);
    const edges = Array.from({ length: random(16) }, () => [random(size), random(size), random(6)]);
    const fixed = new Set(Array.from({ length: 1 + random(3) }, () => random(size)));
    const ends = [...fixed];
    const { edges: folded, expand } = contract(edges, fixed);
    for (const a of ends) {
      const [before, after] = [reach(edges, a), reach(folded, a)];
      for (const b of ends) assert.equal(after.has(b), before.has(b), JSON.stringify({ edges, ends, a, b }));
    }
    // An unfolded step is a real walk through the original graph.
    for (const [a, b] of folded) {
      const walk = expand([a, b]);
      for (let i = 1; i < walk.length; i++) assert.ok(edges.some(([x, y]) => x === walk[i - 1] && y === walk[i]));
    }
  }
});

test('policy text survives Markdown, HTML and templates', () => {
  const expected = ['Your data', 'We log your IP address.', 'We keep it for 30 days.'];
  assert.deepEqual(sentences('# Your data\n\nWe log your **IP address**. We keep it\nfor 30 days.\n'), expected);
  assert.deepEqual(sentences('<script>if (a < b) {}</script><h2>Your data</h2><p>We log your <a href="/ip">IP address</a>. We keep it for 30&nbsp;days.</p>'), expected);
});

test('a pull request cannot quietly weaken the check', () => {
  const lock = { data: { email: { is: [{ field: 'a' }] } }, recipients: {}, promises: [{ id: 'p', reads: 'email stays here', never: {}, verdict: 'proved' }] };
  const change = (f) => { const copy = structuredClone(lock); f(copy); return weakened(JSON.stringify(lock), JSON.stringify(copy)); };
  assert.deepEqual(change(() => {}), []);
  assert.match(change((l) => l.promises.pop())[0], /no longer checks/);
  assert.match(change((l) => (l.promises[0].verdict = 'broken'))[0], /accepted answer/);
  assert.match(change((l) => l.data.email.is.pop())[0], /counts as email/);
  assert.equal(weakened(JSON.stringify(lock), undefined).length, 2);
});

test('the App checks a pull request and reports what broke, next to the code', async () => {
  const { root } = await library('leak-email', 'leak-address');
  for (const args of [['init', '-q', '-b', 'main'], ['add', '-A'], ['-c', 'user.name=t', '-c', 'user.email=t@example.com', 'commit', '-qm', 'x'], ['config', 'uploadpack.allowAnySHA1InWant', 'true']]) {
    assert.equal(spawnSync('git', ['-C', root, ...args]).status, 0);
  }
  const sha = spawnSync('git', ['-C', root, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).stdout.trim();
  const { publicKey, privateKey } = generateKeyPairSync('rsa', { modulusLength: 2048 });
  const seen = [];
  const github = createServer((req, res) => {
    let body = '';
    req.on('data', (d) => (body += d));
    req.on('end', () => {
      const answer = (value) => res.writeHead(200, { 'content-type': 'application/json' }).end(JSON.stringify(value));
      const token = req.headers.authorization.replace('Bearer ', '');
      if (req.url === '/app/installations/9/access_tokens') {
        const [head, claims, signature] = token.split('.');
        assert.ok(createVerify('RSA-SHA256').update(`${head}.${claims}`).verify(publicKey, signature, 'base64url'));
        assert.deepEqual(JSON.parse(body).repository_ids, [5]);
        return answer({ token: 'installation-token' });
      }
      assert.equal(token, 'installation-token');
      if (req.url.startsWith('/repos/o/library/contents/harmless.json')) return answer({ content: readFileSync(join(root, 'harmless.json')).toString('base64') });
      if (req.url.includes('/contents/')) return res.writeHead(404).end();
      seen.push([req.method, req.url, JSON.parse(body)]);
      answer({ id: 77 });
    });
  });
  await new Promise((ready) => github.listen(0, '127.0.0.1', ready));
  // With HARMLESS_DOCKER=1 the stages run in the image, as they do on a server.
  const contained = process.env.HARMLESS_DOCKER ? contain : async (dir, stage) => {
    const { status, stderr } = spawnSync(process.execPath, [join(here, 'harmless.mjs'), stage, join(dir, 'repo')], { env: { ...process.env, HARMLESS_WORK: join(dir, 'work'), HARMLESS_STAGED: '1' }, encoding: 'utf8' });
    assert.ok(status === 0 || (stage === 'check' && status === 1), stderr);
  };
  let settled;
  const done = new Promise((resolve, reject) => (settled = { resolve, reject }));
  const app = serve({
    secret: 'shh',
    log: () => {},
    handle: (job) => review(job, { app: '1', key: privateKey, contained, api: `http://127.0.0.1:${github.address().port}`, git: `file://${scratch}` }).then(settled.resolve, settled.reject),
  });
  await new Promise((ready) => app.listen(0, '127.0.0.1', ready));
  // The "o" owner directory that the clone URL expects.
  spawnSync('sh', ['-c', `mkdir -p "${scratch}/o" && ln -s "${root}" "${scratch}/o/library.git"`]);
  const body = JSON.stringify({ action: 'opened', repository: { full_name: 'o/library', id: 5, default_branch: 'main' }, installation: { id: 9 }, pull_request: { head: { sha }, base: { sha: '0'.repeat(40) } } });
  const send = (secret) => fetch(`http://127.0.0.1:${app.address().port}/webhook`, { method: 'POST', body, headers: { 'x-github-event': 'pull_request', 'x-hub-signature-256': `sha256=${createHmac('sha256', secret).update(body).digest('hex')}` } });
  assert.equal((await send('wrong')).status, 401);
  assert.equal(seen.length, 0);
  assert.equal((await send('shh')).status, 202);
  await done;
  app.close();
  github.close();
  assert.equal(seen[0][2].head_sha, sha);
  const [method, url, result] = seen.at(-1);
  assert.deepEqual([method, url, result.conclusion], ['PATCH', '/repos/o/library/check-runs/77', 'failure']);
  const line = readFileSync(join(root, 'src/main.rs'), 'utf8').split('\n').findIndex((l) => l.includes('{who} {}')) + 1;
  assert.ok(result.output.annotations.some((a) => a.path === 'src/main.rs' && a.start_line === line && a.message.includes('email address')));
});
