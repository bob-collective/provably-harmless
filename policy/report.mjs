// Shows an outcome to the people who wrote the policy and the people who wrote the code.
const verdicts = {
  proved: ['✅', 'Proved'],
  found: ['✅', 'Happens as disclosed'],
  open: ['❔', 'Not proved'],
  broken: ['❌', 'Broken'],
  missing: ['⚠️', 'Check is invalid'],
};

const cut = (s, n) => (s.length > n ? `${s.slice(0, n - 1).trimEnd()}…` : s);
const cell = (s) => s.replaceAll('|', '\\|').replaceAll('\n', ' ');
const named = (s) => (/^[A-Z]/.test(s) ? s : `the ${s}`);
const quantity = (n) => n.toLocaleString('en-US');

function flow(claim) {
  const [answer] = claim.answers;
  if (answer.verdict !== 'refuted') return [];
  const clear = answer.paths.filter((p) => p.clear);
  const shown = clear.length ? clear : answer.paths.slice(0, 1);
  const out = ['', `**The ${claim.data} reaches ${named(claim.recipient)}** in ${clear.length || `up to ${answer.sinks.length}`} place${(clear.length || answer.sinks.length) === 1 ? '' : 's'}${clear.length ? '' : ', if every approximation along the way is real'}:`, ''];
  for (const { steps } of shown.slice(0, 12)) out.push(`- \`${steps.at(-1).at}\` \`${cut(steps.at(-1).code.replaceAll('`', "'"), 110)}\``);
  if (shown.length > 12) out.push(`- and ${shown.length - 12} more`);
  out.push('', '<details><summary>One path, step by step</summary>', '', '```');
  for (const s of shown[0].steps) out.push(`${s.why > 2 ? '~ ' : '  '}${s.at}  ${cut(s.code, 120)}`);
  out.push('```', shown[0].clear ? '' : 'Steps marked ~ are approximations.', '</details>');
  return out;
}

const spans = [[86400, 'day'], [3600, 'hour'], [60, 'minute'], [1, 'second']];

function amount(value, unit) {
  if (unit !== 'seconds') return `${quantity(value)}${unit ? ` ${unit}` : ''}`;
  const parts = [];
  for (const [size, word] of spans) {
    const n = Math.floor(value / size);
    if (n) parts.push(`${n} ${word}${n === 1 ? '' : 's'}`);
    value %= size;
  }
  return parts.join(' ') || '0 seconds';
}

const plain = (claim, inputs) => Object.entries(inputs).map(([name, value]) => `${name} ${claim.flags.includes(name) ? (value ? 'yes' : 'no') : amount(value, claim.units?.[name])}`).join(', ');
function list(claim, cases, limit) {
  const kinds = new Map();
  for (const c of cases) {
    const kind = claim.flags.map((flag) => c[flag]).join();
    if (!kinds.has(kind)) kinds.set(kind, []);
    if (kinds.get(kind).length < limit) kinds.get(kind).push(c);
  }
  return [...kinds.values()].flat().slice(0, 6).map((c) => `- ${plain(claim, c)}`);
}

function rule(claim) {
  const out = [];
  for (const { claim: id, verdict, cases, why, avoids, route } of claim.answers) {
    if (verdict === 'unreachable') out.push('', 'The action can never run from the entry point, so the rule says nothing.');
    if (id.endsWith('onlyIf') && verdict === 'proved') out.push('', 'The code never does this unless the policy allows it.');
    if (id.endsWith('onlyIf') && verdict === 'refuted') {
      out.push('', '**The policy forbids it, but the code can go ahead:**', '', ...list(claim, cases, 3));
      if (avoids) out.push('', '<details><summary>One way there that never asks</summary>', '', '```', ...route.slice(-20), '```', '</details>');
    }
    if (id.endsWith('onlyIf') && verdict === 'open') out.push('', `Lean could not show that the code always follows the rule. ${cut(why?.[0] ?? '', 300)}`);
    if (id.endsWith('always') && verdict === 'refuted') out.push('', '**The policy allows it, but the code always refuses:**', '', ...list(claim, cases, 1));
  }
  if (claim.questions?.length) out.push('', `The code asks: ${claim.questions.map((q) => `\`${q.ask}\` at \`${q.at}\``).join(', ')}.`);
  return out;
}

export function markdown({ problems, results, worse = [], size }) {
  const fresh = new Set(worse.map((r) => r.promise.id));
  const label = (r) => (fresh.has(r.promise.id) ? `${verdicts[r.verdict][0]} Now ${verdicts[r.verdict][1].toLowerCase()}` : verdicts[r.verdict].join(' '));
  const count = (v) => results.filter((r) => r.verdict === v).length;
  const summary = [`${count('proved')} proved`, `${count('broken')} broken`, `${count('open')} not proved`, `${count('found')} disclosed flows confirmed`];
  const out = [`# What the policies promise, checked against the code`, '', `${summary.join(', ')}. Lean checked each answer against ${quantity(size.flows)} ways a value can move and ${quantity(size.steps)} ways the program can proceed.`];
  if (problems.length) out.push('', '## Needs attention', '', ...problems.map((p) => `- ${p}`));
  out.push('', '| | The policy says | What we checked |', '| --- | --- | --- |');
  const sorted = ['missing', 'broken', 'open', 'proved', 'found'].flatMap((v) => results.filter((r) => r.verdict === v)).sort((a, b) => fresh.has(b.promise.id) - fresh.has(a.promise.id));
  for (const r of sorted) out.push(`| ${label(r)} | “${cell(cut(r.promise.says, 180))}” | ${cell(r.promise.reads)} |`);
  for (const r of sorted.filter((r) => !['proved', 'found'].includes(r.verdict))) {
    out.push('', `## ${label(r).replace(/^\S+ /, '')}: ${r.promise.reads}`, '', `> ${r.promise.says}`);
    for (const claim of r.claims) {
      if (claim.kind === 'never') out.push(...flow(claim));
      if (claim.kind === 'rule') out.push(...rule(claim));
      if (claim.kind === 'covers' && claim.answers[0].missing) out.push('', `**Missing from the code**: ${claim.answers[0].missing.join(', ')}.`);
    }
  }
  return out.join('\n') + '\n';
}

/** Where the code and a policy part ways, for GitHub to show next to the code. */
export function annotations({ results }) {
  const out = [];
  for (const r of results) {
    if (r.verdict !== 'broken') continue;
    const title = cut(r.promise.reads, 250);
    const message = cut(`The policy says: “${r.promise.says}”`, 4000);
    for (const claim of r.claims) {
      const spots = claim.kind === 'never' ? (claim.answers[0].paths ?? []).filter((p) => p.clear).map((p) => p.steps.at(-1).at) : [claim.at].filter(Boolean);
      const example = claim.answers.flatMap((a) => (a.verdict === 'refuted' && a.cases ? [`${a.claim.endsWith('onlyIf') ? 'The code goes ahead with' : 'The code refuses'}: ${plain(claim, a.cases[0])}.`] : []));
      for (const at of spots) {
        const cutAt = at.lastIndexOf(':');
        const line = Number(at.slice(cutAt + 1));
        out.push({ path: at.slice(0, cutAt), start_line: line, end_line: line, annotation_level: 'warning', title, message: [message, ...example].join('\n') });
      }
    }
  }
  return out;
}
