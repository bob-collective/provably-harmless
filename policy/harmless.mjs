#!/usr/bin/env node
// Compiles privacy policies and terms of service into statements about a Rust codebase, and has Lean settle them.
//
//   harmless compile [repo]   asks a model to read the policies, then writes harmless.lock.json for review
//   harmless check [repo]     settles every statement in the lockfile; no model, no judgement calls
//
// `check` is three stages, which the App runs in separate containers: `fetch` downloads and runs no code from the
// repository, `extract` compiles the repository without a network, and `check` settles what they left behind.
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve as absolute } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { Unbound, load, lookalikes, route, source, state, trace, write } from './link.mjs';
import { inventory, prompt } from './compile.mjs';
import { markdown } from './report.mjs';

/** The App runs one stage at a time, in an image where everything is already built. */
const staged = process.env.HARMLESS_STAGED === '1';

const here = dirname(fileURLToPath(import.meta.url));
const library = dirname(here);
const toolchain = readFileSync(join(here, 'extract/rust-toolchain.toml'), 'utf8').match(/channel = "(.+)"/)[1];

const run = (command, args, options = {}) =>
  new Promise((done, fail) => {
    const child = spawn(command, args, { stdio: ['ignore', 'pipe', 'pipe'], ...options });
    let out = '', err = '';
    child.stdout.on('data', (d) => (out += d));
    child.stderr.on('data', (d) => ((err += d), options.echo && process.stderr.write(d)));
    child.on('error', fail);
    child.on('close', (code) => (code === 0 ? done(out) : fail(new Error(`${command} ${args.slice(0, 3).join(' ')} failed (${code})\n${(err || out).slice(-4000)}`))));
  });

const config = (root) => {
  const file = ['harmless.json', '.github/harmless.json'].map((f) => join(root, f)).find(existsSync);
  if (!file) throw new Error('Add a harmless.json that lists your policies: {"policies": ["https://example.com/privacy"]}');
  const read = JSON.parse(readFileSync(file));
  if (!Array.isArray(read.policies) || read.policies.length === 0) throw new Error(`${file} lists no policies`);
  return { cargo: ['--workspace'], outside: [], ...read };
};

const entities = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", nbsp: ' ', rsquo: '’', lsquo: '‘', ldquo: '“', rdquo: '”', ndash: '–', mdash: '—' };

/** The sentences of a policy, whether it is a page, a Markdown file or a template in the repository. */
export function sentences(text) {
  if (/<(p|div|html|h\d)[\s>]/i.test(text)) {
    text = text
      .replace(/<(script|style|nav|header|footer|svg|noscript)\b[\s\S]*?<\/\1>/gi, '\n')
      .replace(/<!--[\s\S]*?-->/g, '')
      .replace(/<\/?(a|b|i|em|strong|code|span|abbr|small|sup|sub|u)\b[^>]*>/gi, '')
      .replace(/<\/?(p|div|li|ul|ol|h\d|section|article|main|br|tr|td|th|table|title)\b[^>]*>/gi, '\n\n')
      .replace(/<[^>]*>/g, ' ')
      .replace(/&(#?\w+);/g, (all, name) => entities[name] ?? (/^#\d+$/.test(name) ? String.fromCodePoint(Number(name.slice(1))) : all));
  }
  return text
    .replace(/^---\n[\s\S]*?\n---\n/, '')
    .split(/\n\s*\n|\n(?=\s*(?:[-*#|]|\d+\.)\s)/)
    .map((block) => block.replace(/!?\[([^\]]*)\]\([^)]*\)/g, '$1').replace(/^[\s\-*#>]+/, '').replace(/[*_`\\]/g, '').replace(/\s+/g, ' ').trim())
    .flatMap((block) => block.split(/(?<=[.!?][”")]?)\s+(?=[A-Z“"(])/))
    .filter((s) => /[a-z]{2}/i.test(s));
}

const mark = (s) => createHash('sha256').update(s).digest('hex').slice(0, 12);

async function read(root, from) {
  if (!/^https?:/.test(from)) return sentences(readFileSync(join(root, from), 'utf8'));
  const response = await fetch(from, { headers: { accept: 'text/markdown, text/html;q=0.9', 'user-agent': 'provably-harmless' }, signal: AbortSignal.timeout(30_000) });
  if (!response.ok) throw new Error(`${from} answered ${response.status}`);
  return sentences(await response.text());
}

const compiler = { ...process.env, RUSTUP_TOOLCHAIN: toolchain, CARGO_BUILD_RUSTC_WRAPPER: '', RUSTC_WRAPPER: '' };

async function fetchAll(root, work, { policies }) {
  await run('cargo', ['fetch', '--locked'], { cwd: root, env: compiler });
  const texts = await Promise.all(policies.map(async (from) => ({ from, text: await read(root, from) })));
  mkdirSync(work, { recursive: true });
  writeFileSync(join(work, 'policies.json'), JSON.stringify(texts));
}

/** Builds the workspace with the extractor in place of rustc. Runs build scripts: sandbox untrusted code. */
async function extract(root, work, { cargo, outside }) {
  const env = compiler;
  const binary = join(here, 'extract/target/release/harmless-extract');
  if (!staged) await run('cargo', ['build', '--release', '--locked'], { cwd: join(here, 'extract'), env });
  const facts = join(work, 'facts'), target = join(work, 'target');
  rmSync(facts, { recursive: true, force: true });
  mkdirSync(facts, { recursive: true });
  const { packages } = JSON.parse(await run('cargo', ['metadata', '--no-deps', '--format-version', '1', '--locked'], { cwd: root, env }));
  const crates = packages.filter((p) => !outside.includes(p.name));
  // Cargo would skip crates it has already checked, and their facts with them.
  await run('cargo', ['clean', '--target-dir', target, ...packages.flatMap((p) => ['-p', p.name])], { cwd: root, env });
  const sysroot = (await run('rustc', ['--print', 'sysroot'], { env })).trim();
  await run('cargo', ['check', '--locked', '--target-dir', target, ...cargo], {
    cwd: root,
    echo: process.stderr.isTTY,
    env: {
      ...env,
      LD_LIBRARY_PATH: join(sysroot, 'lib'),
      RUSTC_WORKSPACE_WRAPPER: binary,
      HARMLESS_OUT: facts,
      HARMLESS_WORKSPACE: crates.flatMap((p) => p.targets.map((t) => t.name.replaceAll('-', '_'))).join(','),
    },
  });
}

/** Runs Lean on every claim and reads back what it could establish. */
async function settle(program, lock, root, work, title, options) {
  const claims = state(program, lock, options);
  const dir = join(work, 'lean');
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  const { names, expand } = await write(program, claims, dir, title);
  if (!staged) await run('lake', ['build', 'ProvablyHarmless.Policy'], { cwd: library });
  const path = (await run('lake', ['env', 'printenv', 'LEAN_PATH'], { cwd: library })).trim();
  const out = await run('lake', ['env', 'sh', '-c', 'cd "$1" && exec lean -M "$2" Policy.lean', 'sh', dir, process.env.HARMLESS_LEAN_MB ?? '24000'], { cwd: library, env: { ...process.env, LEAN_NUM_THREADS: '8', LEAN_PATH: path } });
  const answers = out.split('\n').filter((line) => line.startsWith('{"'));
  const calls = new Map(program.calls.map((c) => [program.names[c.node].slice(1), c.at]));
  return claims.map((claim) => {
    const mine = answers.map((line) => JSON.parse(line)).filter((a) => a.claim.split('.')[0] === claim.id);
    if (mine.length !== (claim.kind === 'rule' && !mine.some((a) => a.verdict === 'unreachable') ? 2 : 1)) {
      throw new Error(`Lean did not settle ${claim.id}\n${out.slice(0, 4000)}`);
    }
    for (const answer of mine) {
      answer.sinks = answer.sinks?.map((n) => calls.get(program.names[names[n]].slice(1)));
      answer.paths = answer.paths?.map(({ places }, i) => {
        const found = trace(program, expand.never(places.map((n) => names[n])), root);
        // The data can enter the program in the very call that sends it.
        const at = answer.sinks[i];
        if (found.steps.at(-1)?.at !== at) found.steps.push({ at, why: 0, code: source(root, at) });
        return found;
      });
      if (claim.kind === 'rule' && answer.path) {
        const taken = answer.path.map((n) => names[n]);
        answer.avoids = !taken.some((block) => claim.decided.has(block));
        answer.route = route(program, expand.rule(taken, true));
        delete answer.path;
      }
    }
    return { ...claim, answers: mine };
  });
}

/** One verdict per promise. */
export function judge(claims) {
  const promises = new Map();
  for (const claim of claims) {
    const known = promises.get(claim.promise) ?? { promise: claim.promise, verdict: 'proved', claims: [] };
    promises.set(claim.promise, known);
    known.claims.push(claim);
    const worst = (v) => (known.verdict = order.indexOf(v) > order.indexOf(known.verdict) ? v : known.verdict);
    for (const { claim: id, verdict, paths } of claim.answers) {
      if (claim.promise.does) worst(verdict === 'refuted' ? 'found' : 'missing');
      else if (verdict === 'unreachable') worst('missing');
      else if (id.endsWith('.always')) worst(verdict === 'refuted' ? 'broken' : 'proved');
      else if (verdict === 'refuted') worst(paths && claim.kind === 'never' && !paths.some((p) => p.clear) ? 'open' : 'broken');
      else worst(verdict === 'proved' ? 'proved' : 'open');
    }
  }
  return [...promises.values()];
}
/** From best to worst. `missing` means the check itself cannot be trusted. */
const order = ['proved', 'found', 'open', 'broken', 'missing'];

export async function check(root, work) {
  root = absolute(root);
  mkdirSync(work, { recursive: true });
  const settings = config(root);
  const file = join(root, 'harmless.lock.json');
  if (!existsSync(file)) throw new Error('There is no harmless.lock.json yet. Run `harmless compile` and review what it writes.');
  const lock = JSON.parse(readFileSync(file));
  if (!staged) {
    await fetchAll(root, work, settings);
    await extract(root, work, settings);
  }
  const policies = JSON.parse(readFileSync(join(work, 'policies.json')));
  const program = load(join(work, 'facts'));
  const problems = [];
  for (const [i, from] of settings.policies.entries()) {
    const known = lock.policies[i];
    if (known?.from !== from) {
      problems.push(`${from} has not been compiled.`);
      continue;
    }
    const now = policies[i].text;
    const fresh = now.filter((s) => !known.sentences.includes(mark(s)));
    const gone = known.sentences.length - now.filter((s) => known.sentences.includes(mark(s))).length;
    if (fresh.length || gone > 0) problems.push(`${from} has changed since it was compiled.${fresh.length ? ` New: “${fresh.slice(0, 3).join('” “')}”` : ''}`);
  }
  for (const [data, names] of lookalikes(program, lock)) {
    problems.push(`${names.map((n) => `\`${n}\``).join(', ')} may hold the ${data}. The lockfile says neither that ${names.length > 1 ? 'they do' : 'it does'} nor why not.`);
  }
  let results = [];
  try {
    results = judge(await settle(program, lock, root, work, settings.policies.join(', ')));
  } catch (error) {
    if (!(error instanceof Unbound)) throw error;
    problems.push(`The code no longer matches the lockfile: ${error.message}.`);
  }
  const worse = results.filter((r) => order.indexOf(r.verdict) > order.indexOf(r.promise.verdict ?? 'proved'));
  const broken = results.some((r) => ['open', 'broken'].includes(r.verdict));
  return {
    conclusion: problems.length || worse.length ? 'failure' : broken ? 'neutral' : 'success',
    problems,
    results,
    worse,
    size: { flows: program.flows.length, steps: program.steps.length },
  };
}

async function compile(root, work) {
  root = absolute(root);
  const settings = config(root);
  await fetchAll(root, work, settings);
  await extract(root, work, settings);
  const policies = JSON.parse(readFileSync(join(work, 'policies.json')));
  const program = load(join(work, 'facts'));
  const dir = join(work, 'compile');
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  symlinkSync(root, join(dir, 'repo'));
  inventory(program, policies, dir);
  const draft = join(dir, 'lock.json');
  const file = join(root, 'harmless.lock.json');
  if (existsSync(file)) writeFileSync(draft, readFileSync(file));
  const [command, ...args] = (process.env.HARMLESS_MODEL ?? 'claude -p --allowedTools Read,Grep,Glob,Write,Edit').split(' ');
  let complaint = '', reviewed = false;
  for (let round = 0; round <= 8; round++) {
    if (round > 0 || !existsSync(draft)) {
      process.stderr.write(`Reading the policies, round ${round || 1}\n`);
      await run(command, [...args, complaint ? `${prompt}\n\nlock.json already exists. Fix exactly these problems in it:\n${complaint}` : prompt], { cwd: dir, timeout: 3_600_000 });
    }
    try {
      const lock = finish(JSON.parse(readFileSync(draft)), policies);
      const similar = lookalikes(program, lock);
      if (similar.length) throw new Unbound(similar.map(([data, names]) => `"${data}": decide whether these hold it, and add each to "is" or "not": ${names.join(', ')}`).join('\n'));
      const results = judge(await settle(program, lock, root, work, settings.policies.join(', '), { drafting: true }));
      const missing = results.filter((r) => r.verdict === 'missing');
      if (missing.length) {
        throw new Unbound(missing.map(({ promise }) => promise.does
          ? `${promise.id}: the policy says ${promise.does.data} goes to ${promise.does.recipient}, but no path was found. A binding is incomplete, or the code does not do this; if so, move the sentences to "outside" and say so.`
          : `${promise.id}: the action can never run from this entry point, so the rule says nothing. Fix "entry", "action" or "within".`).join('\n'));
      }
      // A way around every condition is either a finding or a condition we looked for in the wrong place.
      const around = results.flatMap((r) => r.claims.flatMap((c) => c.answers.filter((a) => a.avoids).map((a) => `${r.promise.id}: the action was reached without passing any condition you named, by way of:\n  ${a.route.slice(-25).join('\n  ')}`)));
      if (around.length && !reviewed) {
        reviewed = true;
        throw new Unbound(`Look once more at these rules. If the policy's condition is checked elsewhere on this way, for example inside a function it calls, name that function's result in "inputs". If the condition is really not checked, leave the rule as it is: that is a finding. Never change "allow" to fit the code.\n${around.join('\n')}`);
      }
      for (const r of results) r.promise.verdict = r.verdict;
      writeFileSync(file, JSON.stringify(lock, null, 2) + '\n');
      return { conclusion: 'neutral', problems: [], results, worse: [], size: { flows: program.flows.length, steps: program.steps.length } };
    } catch (error) {
      if (!(error instanceof Unbound) && !(error instanceof SyntaxError)) throw error;
      complaint = error.message;
      process.stderr.write(`${complaint}\n`);
    }
  }
  throw new Error(`The model could not produce a consistent lockfile. The last problem:\n${complaint}`);
}

/** Checks that every sentence is accounted for, and quotes the policy itself rather than the model. */
function finish(lock, policies) {
  const complaints = [];
  const seen = policies.map(() => new Map());
  const spread = (list) => list.flatMap((n) => (Array.isArray(n) ? Array.from({ length: n[1] - n[0] + 1 }, (_, i) => n[0] + i) : [n]));
  for (const entry of [...lock.promises, ...lock.outside]) {
    const { text } = policies[entry.policy] ?? {};
    if (!text) {
      complaints.push(`${entry.id ?? entry.because}: there is no policy ${entry.policy}`);
      continue;
    }
    for (const n of spread(entry.sentences)) {
      if (!text[n]) complaints.push(`policy ${entry.policy} has no sentence ${n}`);
      else if (entry.id || !seen[entry.policy].has(n)) seen[entry.policy].set(n, entry);
    }
    if (entry.id) entry.says = spread(entry.sentences).map((n) => text[n]).join(' ');
    else if (!entry.because) complaints.push('every "outside" entry needs a "because"');
  }
  policies.forEach(({ text }, i) => {
    const missed = text.map((_, n) => n).filter((n) => !seen[i].has(n));
    if (missed.length) complaints.push(`policy ${i}: sentences ${missed.join(', ')} are neither promises nor outside`);
  });
  const ids = lock.promises.map((p) => p.id);
  if (new Set(ids).size !== ids.length) complaints.push('promise ids must be unique');
  for (const p of lock.promises) if (!p.reads) complaints.push(`${p.id} needs "reads"`);
  if (complaints.length) throw new Unbound(complaints.join('\n'));
  return { ...lock, policies: policies.map(({ from, text }) => ({ from, sentences: text.map(mark) })) };
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [command, root = '.'] = process.argv.slice(2);
  const work = absolute(process.env.HARMLESS_WORK ?? join(root, 'target/harmless'));
  if (!['compile', 'check', 'fetch', 'extract'].includes(command)) {
    console.error('usage: harmless compile|check [repository]');
    process.exit(2);
  }
  mkdirSync(work, { recursive: true });
  if (command === 'fetch' || command === 'extract') await (command === 'fetch' ? fetchAll : extract)(absolute(root), work, config(root));
  else {
    if (spawnSync('lake', ['--version']).error) throw new Error('Lean is not installed: https://lean-lang.org/install/');
    const outcome = await (command === 'check' ? check : compile)(root, work);
    const internal = ['from', 'to', 'tests', 'decided', 'entry'];
    writeFileSync(join(work, 'report.json'), JSON.stringify(outcome, (key, value) => (internal.includes(key) ? undefined : value), 1));
    writeFileSync(join(work, 'report.md'), markdown(outcome));
    console.log(markdown(outcome));
    process.exitCode = outcome.conclusion === 'failure' ? 1 : 0;
  }
}
