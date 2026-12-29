#!/usr/bin/env node
// Publishes an outcome as a GitHub check run. The App and the workflow action both use this.
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { annotations, markdown } from './report.mjs';

export const name = 'Provably Harmless';

export function client(token, base = process.env.GITHUB_API_URL ?? 'https://api.github.com') {
  return async (method, path, body) => {
    const response = await fetch(`${base}${path}`, {
      method,
      headers: { accept: 'application/vnd.github+json', authorization: `Bearer ${token}`, 'x-github-api-version': '2022-11-28', 'user-agent': 'provably-harmless' },
      body: body && JSON.stringify(body),
      signal: AbortSignal.timeout(30_000),
    });
    if (response.status === 404 && method === 'GET') return undefined;
    if (!response.ok) throw new Error(`${method} ${path} answered ${response.status}: ${(await response.text()).slice(0, 500)}`);
    return response.status === 204 ? undefined : response.json();
  };
}

export async function file(api, repo, path, ref) {
  const found = await api('GET', `/repos/${repo}/contents/${path}?ref=${ref}`);
  return found && Buffer.from(found.content, 'base64').toString();
}

/** What a pull request changes about the check itself. A green check must not hide a weaker one. */
export function weakened(before, after) {
  if (!before || before === after) return [];
  const [old, now] = [JSON.parse(before), JSON.parse(after ?? '{"data":{},"recipients":{},"promises":[]}')];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const bare = ({ verdict, ...rest }) => rest;
  const out = [];
  for (const p of old.promises) {
    const q = now.promises.find((q) => q.id === p.id);
    if (!q) out.push(`no longer checks “${p.reads}”`);
    else if (!same(bare(p), bare(q))) out.push(`changes how “${p.reads}” is checked`);
    else if (p.verdict !== q.verdict) out.push(`changes the accepted answer for “${p.reads}” from ${p.verdict} to ${q.verdict}`);
  }
  for (const kind of ['data', 'recipients']) {
    for (const key of Object.keys(old[kind])) if (!same(old[kind][key], now[kind][key])) out.push(`changes which code counts as ${key}`);
  }
  return out;
}

const limit = 65_000;

/** Completes a check run. GitHub takes 50 annotations at a time. */
export async function publish(api, repo, id, outcome, changes = []) {
  let { conclusion } = outcome;
  if (changes.length && conclusion === 'success') conclusion = 'neutral';
  const broken = outcome.results.filter((r) => r.verdict === 'broken').length;
  const proved = outcome.results.filter((r) => ['proved', 'found'].includes(r.verdict)).length;
  const title = [outcome.problems.length && 'The lockfile needs attention', `${proved} of ${outcome.results.length} promises hold`, broken && `${broken} broken`].filter(Boolean).join(', ');
  const note = changes.length ? `**This pull request changes the check itself.** It:\n${changes.map((c) => `- ${c}`).join('\n')}\n\n` : '';
  let summary = note + markdown(outcome);
  if (summary.length > limit) summary = `${summary.slice(0, limit)}\n\n…`;
  const spots = annotations(outcome);
  for (let i = 0; i === 0 || i < spots.length; i += 50) {
    await api('PATCH', `/repos/${repo}/check-runs/${id}`, { status: 'completed', conclusion, output: { title, summary, annotations: spots.slice(i, i + 50) } });
  }
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { GITHUB_TOKEN: token, GITHUB_REPOSITORY: repo, HARMLESS_SHA: sha, HARMLESS_BASE: base } = process.env;
  const api = client(token);
  const { id } = await api('POST', `/repos/${repo}/check-runs`, { name, head_sha: sha, status: 'in_progress' });
  try {
    const outcome = JSON.parse(readFileSync(process.argv[2]));
    const changes = base ? weakened(await file(api, repo, 'harmless.lock.json', base), await file(api, repo, 'harmless.lock.json', sha)) : [];
    await publish(api, repo, id, outcome, changes);
  } catch (error) {
    await api('PATCH', `/repos/${repo}/check-runs/${id}`, { status: 'completed', conclusion: 'failure', output: { title: 'The check could not run', summary: 'See the workflow log.' } });
    throw error;
  }
}
