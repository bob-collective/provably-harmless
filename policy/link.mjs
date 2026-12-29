// Links the facts of each crate and turns compiled promises into Lean statements.
import { createWriteStream, readdirSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { once } from 'node:events';

/** Loads what the extractor wrote. Names shared between crates become one node. */
export function load(dir) {
  const ids = new Map();
  const names = [];
  const intern = (name) => {
    let id = ids.get(name);
    if (id === undefined) ids.set(name, (id = names.push(name) - 1));
    return id;
  };
  const program = { names, ids, intern, flows: [], steps: [], calls: [], functions: [], branches: [], fields: [], formulas: new Map(), constants: new Map() };
  for (const file of readdirSync(dir).sort()) {
    const facts = JSON.parse(readFileSync(join(dir, file)));
    const map = facts.names.map(intern);
    for (const [a, b, why, at] of facts.flows) program.flows.push([map[a], map[b], why, map[at]]);
    for (const [a, b] of facts.steps) program.steps.push([map[a], map[b]]);
    for (const c of facts.calls) {
      program.calls.push({ ...c, node: map[c.node], block: map[c.block], callee: facts.names[c.callee], types: c.types.map((t) => facts.names[t]), at: facts.names[c.at], within: facts.names[c.within], macros: c.macros.map((m) => m.split('::').pop()) });
    }
    for (const f of facts.functions) program.functions.push({ path: facts.names[f.path], entry: map[f.entry], at: facts.names[f.at] });
    for (const b of facts.branches) {
      program.branches.push({ block: map[b.block], test: b.test, arms: b.arms.map(([name, to]) => [name, map[to]]), at: facts.names[b.at], within: facts.names[b.within] });
    }
    for (const f of facts.fields) program.fields.push({ ...f, node: map[f.node] });
    for (const f of facts.formulas) program.formulas.set(f.path, f.body);
    for (const [path, value] of facts.constants) program.constants.set(path, value);
  }
  return program;
}

const short = (path) => path.split('::').slice(-2).join('::');
const symbols = { gt: '>', lt: '<', ge: '≥', le: '≤', eq: '=', ne: '≠', add: '+', sub: '-', mul: '*', div: '/' };

/** Shows an expression the way bindings refer to it. */
export function render(e) {
  if (e.op === 'const') return /^-?\d+$/.test(e.value) ? e.value : JSON.stringify(e.value);
  if (e.op === 'var') return e.name;
  if (e.op === 'variant') return render(e.of);
  const args = e.args.map(render);
  if (e.op === 'binary') return symbols[e.name] && args.length === 2 ? `(${args[0]} ${symbols[e.name]} ${args[1]})` : `${e.name}(${args.join(', ')})`;
  return `${short(e.path)}(${args.join(', ')})`;
}

const seconds = { from_secs: 1, from_mins: 60, from_hours: 3600, from_days: 86400, seconds: 1, minutes: 60, hours: 3600, days: 86400, weeks: 604800 };
const units = { as_secs: 1, as_mins: 60, as_hours: 3600, num_seconds: 1, num_minutes: 60, num_hours: 3600, num_days: 86400 };

/** The input an expression stands for. Bindings name the start of the expression. */
function bound(inputs, e) {
  const text = render(e);
  for (const [of, input] of inputs) if (text.startsWith(of)) return input;
}

/** A term over the rule's inputs, or nothing if the expression depends on anything else. Durations are in seconds. */
function term(program, e, inputs, params = []) {
  const known = params.length ? undefined : bound(inputs, e);
  if (known) return known;
  if (e.op === 'const') return /^\d+$/.test(e.value) ? e.value : undefined;
  if (e.op === 'var') return params[Number(e.name.slice(1)) - 1];
  if (e.op === 'variant') return undefined;
  const args = e.args.map((a) => term(program, a, inputs, params));
  const name = e.op === 'call' ? e.path.split('::').pop() : e.name;
  if (e.op === 'call' && program.formulas.has(e.path)) return term(program, program.formulas.get(e.path), inputs, args);
  if (args.length === 0 || args[0] === undefined) return undefined;
  if (e.op === 'call') {
    if (/Duration|Delta/.test(e.path) && seconds[name]) return `(${args[0]} * ${seconds[name]})`;
    if (/Duration|Delta/.test(e.path) && units[name]) return `(${args[0]} / ${units[name]})`;
    if (name === 'try_from' || name === 'from' || name === 'into') return args[0];
    // Inputs are natural numbers, so a conversion to an unsigned type cannot fail.
    if (name === 'unwrap_or' && e.args[0].op === 'call' && e.args[0].path.endsWith('::try_from')) return args[0];
    if (name === 'div_ceil' && /^\d+$/.test(args[1])) return `((${args[0]} + ${Number(args[1]) - 1}) / ${args[1]})`;
    return undefined;
  }
  if (args[1] === undefined || !['add', 'mul', 'div'].includes(name)) return undefined;
  return `(${args[0]} ${symbols[name]} ${args[1]})`;
}

/** The question a branch asks about the inputs, and the arm for each answer. */
function question(program, branch, inputs, variants) {
  const { test, arms } = branch;
  if (test.op === 'variant') {
    const input = bound(variants, test);
    if (!input) return undefined;
    const yes = arms.filter(([name]) => name.split('|').includes(input.is));
    return yes.length === 1 && { ask: `(${input.name} = 1)`, yes: yes[0][1], no: arms.filter((arm) => arm !== yes[0]).map((arm) => arm[1]) };
  }
  let ask;
  const direct = bound(inputs, test);
  if (direct) ask = `(${direct} = 1)`;
  else if (test.op === 'binary' && ['gt', 'lt', 'ge', 'le', 'eq', 'ne'].includes(test.name)) {
    const [a, b] = test.args.map((e) => term(program, e, inputs));
    if (a !== undefined && b !== undefined) ask = `(${a} ${symbols[test.name]} ${b})`;
  } else if (test.op === 'call' && /::is_(some|ok|empty|none|err)$/.test(test.path)) {
    const input = bound(variants, test.args[0]);
    const is = { is_some: 'Some', is_ok: 'Ok', is_none: 'None', is_err: 'Err' }[test.path.split('::').pop()];
    if (input && is) ask = input.is === is ? `(${input.name} = 1)` : `(¬ ${input.name} = 1)`;
  }
  const arm = (name) => arms.filter((a) => a[0] === name).map((a) => a[1]);
  return ask && arm('true').length === 1 && { ask, yes: arm('true')[0], no: arm('false') };
}

const matches = (pattern, path) => (pattern.endsWith('*') ? path.startsWith(pattern.slice(0, -1)) : path === pattern);

export class Unbound extends Error {}

/** Groups of things by name, so that a pattern does not have to look at everything. */
const indexes = new WeakMap();
function indexed(program) {
  if (indexes.has(program)) return indexes.get(program);
  const index = { fields: new Map(), types: new Map(), calls: new Map(), functions: new Map(), carriers: new Map(), holders: new Map() };
  const add = (map, key, value) => (map.get(key) ?? map.set(key, []).get(key)).push(value);
  for (const f of program.fields) {
    add(index.fields, `${f.ty}.${f.name}`, f);
    for (const type of new Set([f.ty, ...f.types])) add(index.holders, type, f);
  }
  program.names.forEach((name, node) => name.startsWith('t|') && add(index.types, name.slice(2), node));
  for (const f of program.functions) add(index.functions, f.path, f);
  for (const c of program.calls) {
    add(index.calls, c.callee, c);
    for (const type of c.types) add(index.carriers, type, c);
  }
  indexes.set(program, index);
  return index;
}

function select(map, pattern) {
  if (!pattern.endsWith('*')) return map.get(pattern) ?? [];
  return [...map].flatMap(([key, values]) => (matches(pattern, key) ? values : []));
}

/** Every place a pattern stands for. A pattern that stands for nothing is an error, not an empty answer. */
export function resolve(program, pattern, role) {
  const index = indexed(program);
  const found = new Set();
  const add = (name) => program.ids.has(name) && found.add(program.ids.get(name));
  if (pattern.field) for (const f of select(index.fields, pattern.field)) found.add(f.node);
  if (pattern.type) {
    for (const node of select(index.types, pattern.type)) found.add(node);
    if (role === 'source') {
      // A foreign type is a source wherever a value of it is handed over. Asking such a value for one
      // named item, as in `headers.get("x")`, yields that item and not the whole value.
      for (const c of select(index.carriers, pattern.type)) {
        if (c.consts.some((v) => !/^-?\d+$/.test(v))) continue;
        for (const name of ['c', 'i', 'k']) add(name + program.names[c.node].slice(1));
        add(`${program.names[c.node]}!`);
      }
      for (const f of select(index.holders, pattern.type)) found.add(f.node);
    } else if (role === 'sink') {
      // Middleware that reports what it handles: whatever a call is given next to it goes there.
      for (const c of select(index.carriers, pattern.type)) add(`k${program.names[c.node].slice(1)}`);
    }
  }
  if (pattern.call) {
    for (const c of select(index.calls, pattern.call)) {
      if (pattern.const && !c.consts.some((v) => v.toLowerCase() === pattern.const.toLowerCase())) continue;
      if (pattern.macros && !pattern.macros.some((m) => c.macros.includes(m))) continue;
      if (pattern.except && pattern.except.some((m) => c.macros.includes(m))) continue;
      if (pattern.within && !matches(pattern.within, c.within)) continue;
      const rest = program.names[c.node].slice(1);
      if (role === 'step') found.add(c.block);
      else if (role === 'sink') add(program.ids.has('k' + rest) ? 'k' + rest : 'c' + rest);
      else for (const end of ['', '!']) add('c' + rest + end);
    }
    if (role === 'source' && !pattern.const) {
      for (const f of select(index.functions, pattern.call)) {
        const returned = `l${program.names[f.entry].slice(1, -1)}0`;
        add(returned);
        add(`${returned}!`);
      }
    }
  }
  if (found.size === 0) throw new Unbound(`nothing in the code matches ${JSON.stringify(pattern)}`);
  return [...found];
}

/**
 * Places whose name says they hold a kind of data the lockfile tracks, but which it does not mention.
 * An overlooked source would make "never" easy to prove.
 */
export function lookalikes(program, lock) {
  const found = [];
  for (const [name, { is, not = [], words }] of Object.entries(lock.data)) {
    const spoken = (text) => {
      const parts = text.replace(/([a-z0-9])([A-Z])/g, '$1_$2').toLowerCase().split(/[^a-z0-9]+/);
      return words.some((word) => ` ${parts.join(' ')} `.includes(` ${word.toLowerCase()} `));
    };
    const known = new Set(is.flatMap((p) => {
      try {
        return resolve(program, p, 'source');
      } catch (error) {
        if (error instanceof Unbound) return [];
        throw error;
      }
    }));
    const excused = (path) => not.some((n) => matches(n.name, path));
    const names = new Set();
    for (const f of program.fields) {
      const path = `${f.ty}.${f.name}`;
      if (!known.has(f.node) && spoken(f.name) && holdsText(f.shape) && !excused(path)) names.add(path);
    }
    for (const [path, [node]] of indexed(program).types) {
      const column = path.match(/::columns::(\w+)$/);
      if (column && spoken(column[1]) && !known.has(node) && !excused(path)) names.add(path);
    }
    for (const c of program.calls) {
      if (!/::(get|header|headers|remove|optional)$/.test(c.callee) || !/http|header|warp|axum/i.test(c.callee)) continue;
      for (const v of c.consts) {
        if (/^[\w-]+$/.test(v) && spoken(v) && !known.has(c.node) && !excused(v)) names.add(v);
      }
    }
    if (names.size) found.push([name, [...names].sort()]);
  }
  return found;
}

const holdsText = (shape) => !/^(std::option::Option<)?(bool|[iu](8|16|32|64|128|size)|f(32|64))>?$/.test(shape) && !/Duration|Timestamp|DateTime/.test(shape);

/** Turns the compiled promises into claims Lean can settle. */
export function state(program, lock, { drafting = false } = {}) {
  const all = (kind, name, role) => {
    const entry = lock[kind][name];
    const patterns = entry?.is ?? entry;
    if (!Array.isArray(patterns)) throw new Unbound(`${kind} has no entry "${name}"`);
    return [...new Set(patterns.flatMap((p) => resolve(program, p, role)))];
  };
  const claims = [], problems = [];
  const attempt = (what, f) => {
    try {
      f();
    } catch (error) {
      if (!(error instanceof Unbound)) throw error;
      problems.push(`${what}: ${error.message}`);
    }
  };
  for (const [kind, role] of [['data', 'source'], ['recipients', 'sink']]) {
    for (const [name, entry] of Object.entries(lock[kind])) for (const p of entry.is ?? entry) attempt(`${kind} "${name}"`, () => resolve(program, p, role));
  }
  if (problems.length) throw new Unbound(problems.join('\n'));
  for (const promise of lock.promises) attempt(promise.id, () => {
    const never = (data, recipient) =>
      claims.push({ promise, kind: 'never', data, recipient, from: all('data', data, 'source'), to: all('recipients', recipient, 'sink') });
    const known = (kind, names) => names.forEach((name) => lock[kind][name] || all(kind, name));
    if (promise.never) {
      for (const d of promise.never.data) for (const r of promise.never.recipients) never(d, r);
    } else if (promise.does) {
      never(promise.does.data, promise.does.recipient);
    } else if (promise.only) {
      // "We only share X with A and B" is a claim about everyone else.
      known('recipients', promise.only.recipients);
      for (const r of Object.keys(lock.recipients)) if (!promise.only.recipients.includes(r)) never(promise.only.data, r);
    } else if (promise.lists) {
      // "Our logs contain A and B" is a claim about everything else.
      known('data', promise.lists.data);
      for (const d of Object.keys(lock.data)) if (!promise.lists.data.includes(d)) never(d, promise.lists.recipient);
    } else if (promise.rule) {
      const { entry, action, inputs, allow } = promise.rule;
      const entries = program.functions.filter((f) => f.path === entry);
      if (entries.length !== 1) throw new Unbound(`${entries.length} functions are called ${entry}`);
      const named = new Map(), variants = new Map();
      for (const [name, input] of Object.entries(inputs)) {
        for (const of of [input.of].flat()) (input.is ? variants : named).set(of, input.is ? { name, is: input.is } : name);
      }
      const within = [entry, ...(promise.rule.within ?? [])];
      const questions = [], tests = [], decided = new Set();
      for (const b of program.branches) {
        if (!within.some((path) => b.within === path || b.within.startsWith(`${path}::{closure}`))) continue;
        const q = question(program, b, named, variants);
        if (!q) continue;
        let i = questions.findIndex((known) => known.ask === q.ask);
        if (i < 0) i = questions.push({ ask: q.ask, at: b.at }) - 1;
        decided.add(b.block);
        tests.push([i, true, b.block, q.yes], ...q.no.map((to) => [i, false, b.block, to]));
      }
      const used = questions.map((q) => q.ask).join(' ');
      // A condition the code has dropped is a finding. While drafting it is more likely a misspelling.
      if (drafting) for (const name of Object.keys(inputs)) {
        if (!new RegExp(`\\b${name}\\b`).test(used)) throw new Unbound(`no branch in ${within.join(', ')} depends on "${name}"`);
      }
      checkFormula(allow, Object.keys(inputs));
      const action_ = [...new Set(action.flatMap((p) => resolve(program, p, 'step')))];
      const flags = Object.keys(inputs).filter((name) => inputs[name].is || (new RegExp(`\\b${name}\\b`).test(used) && !new RegExp(`\\b${name}\\b(?! = 1\\b)`).test(used)));
      claims.push({ promise, kind: 'rule', at: entries[0].at, entry: entries[0].entry, to: action_, questions, tests, decided, inputs: Object.keys(inputs), units: Object.fromEntries(Object.entries(inputs).map(([name, i]) => [name, i.unit])), flags, allow: binary(allow, flags) });
    } else if (promise.covers) {
      const { items, constant, separator } = promise.covers;
      const value = program.constants.get(constant);
      if (value === undefined) throw new Unbound(`no constant is called ${constant}`);
      claims.push({ promise, kind: 'covers', items, actual: value.split(separator).map((s) => s.trim()) });
    } else throw new Unbound('this has no form that Lean can settle');
  });
  if (problems.length) throw new Unbound(problems.join('\n'));
  return claims;
}

/** Yes/no inputs are 1 or anything else, so that rule and code cannot disagree about a 2. */
function binary(text, flags) {
  for (const flag of flags) {
    text = text.replace(new RegExp(`\\b${flag} (= 0|≠ 1)`, 'g'), `(¬ ${flag} = 1)`).replace(new RegExp(`\\b${flag} (≠ 0|> 0|≥ 1)`, 'g'), `${flag} = 1`);
    if (new RegExp(`\\b${flag}\\b(?! = 1\\b)`).test(text)) throw new Unbound(`"${flag}" is a yes/no input: compare it with 0 or 1`);
  }
  return text;
}

/** A rule is arithmetic over its inputs and nothing else: it goes into the Lean file as written. */
function checkFormula(text, inputs) {
  const rest = text.replace(/[A-Za-z_]\w*/g, (word) => {
    if (!inputs.includes(word)) throw new Unbound(`the rule "${text}" uses "${word}", which is not an input`);
    return '';
  });
  if (!/^[\d\s()+*/<>=≤≥≠∧∨¬]*$/.test(rest)) throw new Unbound(`the rule "${text}" is not plain arithmetic`);
}

/** Boundary values of everything the rule and the code compare against. */
function candidates(claim) {
  const text = [claim.allow, ...claim.questions.map((q) => q.ask)].join(' ');
  return claim.inputs.map((name) => {
    if (claim.flags.includes(name)) return [0, 1];
    const values = new Set([0, 1, 2]);
    for (const part of text.split(/[∧∨]|(?<=\)) (?=\()/)) {
      if (!new RegExp(`\\b${name}\\b`).test(part)) continue;
      const numbers = (part.match(/\b\d+\b/g) ?? []).map(Number).filter((n) => n < 1e9);
      for (const n of numbers) for (const v of [n - 1, n, n + 1]) if (v >= 0) values.add(v);
      if (part.includes('*')) for (const a of numbers) for (const b of numbers) if (a * b < 1e9) for (const v of [a * b - 1, a * b, a * b + 1]) if (v >= 0) values.add(v);
    }
    // One of something makes a more natural example than none.
    return [...values].sort((a, b) => (b === 1) - (a === 1) || a - b);
  });
}

/** Extra length of a step by kind, so that a path avoids approximations if it can. */
const distance = [0, 1, 24, 48, 96, 48];

const quote = (s) => s.replaceAll('-/', '- /').replaceAll('/-', '/ -');

/**
 * Folds every place with a single way in into the place before it. Whatever reaches one reaches the
 * other, so no answer changes, and the graph shrinks to about a third.
 */
export function contract(edges, fixed) {
  const before = new Map();
  for (const edge of edges) if (edge[0] !== edge[1]) before.set(edge[1], before.has(edge[1]) ? null : edge);
  const folded = (n) => !fixed.has(n) && Boolean(before.get(n));
  const roots = new Map();
  const root = (n) => {
    const way = new Set();
    let at = n, length = 0;
    while (folded(at) && !roots.has(at)) {
      way.add(at);
      at = before.get(at)[0];
      // A ring that nothing leads into has to stay open somewhere.
      if (way.has(at)) {
        fixed.add(at);
        return root(n);
      }
    }
    [at, length] = roots.get(at) ?? [at, 0];
    for (const place of [...way].reverse()) roots.set(place, [at, (length += distance[before.get(place)[2]] + 1)]);
    return [at, length];
  };
  // Rings are only found on the way, so settle every place before keeping any edge.
  for (const [a] of edges) root(a);
  const kept = new Map();
  for (const [a, b, why] of edges) {
    if (folded(b)) continue;
    const [from, length] = root(a);
    const cost = length + distance[why], key = `${from},${b}`;
    if (from !== b && !(kept.get(key)?.[2] <= cost)) kept.set(key, [from, b, cost, a]);
  }
  /** The way from one place to the next, with everything that was folded. */
  const expand = (path) => path.flatMap((b, i) => {
    if (i === 0) return [b];
    const way = [b], edge = kept.get(`${path[i - 1]},${b}`);
    // The answer to a question is a step of its own.
    if (!edge) return way;
    for (let at = edge[3]; at !== path[i - 1]; at = before.get(at)[0]) way.unshift(at);
    return way;
  });
  return { edges: [...kept.values()], expand };
}

/** Writes the graphs and the Lean file. Returns what is needed to read the answers. */
export async function write(program, claims, dir, title) {
  const decided = new Set(claims.flatMap((c) => [...(c.decided ?? [])]));
  const number = new Map(), names = [];
  const id = (node) => {
    let n = number.get(node);
    if (n === undefined) number.set(node, (n = names.push(node) - 1));
    return n;
  };
  const graph = async (file, all, fixed) => {
    const { edges, expand } = contract(all, fixed);
    // Neighbouring numbers for the places of one function keep the rows small.
    for (const [a, b] of edges) id(a), id(b);
    const rows = new Map();
    for (const [a, b, cost] of edges) {
      const from = id(a), to = id(b), row = from >> 6;
      if (!rows.has(row)) rows.set(row, [row << 6]);
      rows.get(row).push(from & 63, to, cost);
    }
    const out = createWriteStream(join(dir, file));
    for (const row of [...rows.keys()].sort((a, b) => a - b)) {
      if (!out.write(rows.get(row).join(' ') + '\n')) await once(out, 'drain');
    }
    out.end();
    await once(out, 'finish');
    return expand;
  };
  // Each kind of data starts in one place that leads to all its sources, so that Lean reads the list once.
  const origins = new Map();
  for (const c of claims) {
    if (c.kind !== 'never') continue;
    const key = c.from.join();
    if (!origins.has(key)) origins.set(key, { place: `the ${c.data}`, from: c.from });
    c.origin = origins.get(key).place;
  }
  const flows = [...program.flows, ...[...origins.values()].flatMap(({ place, from }) => from.map((to) => [place, to, 0]))];
  const ends = claims.flatMap((c) => (c.kind === 'never' ? [c.origin, ...c.to] : []));
  const steps = program.steps.filter(([a]) => !decided.has(a)).map(([a, b]) => [a, b, 0]);
  const ends_ = claims.flatMap((c) => (c.kind === 'rule' ? [c.entry, ...c.to] : []));
  const branched = program.steps.filter(([a]) => decided.has(a)).flat();
  const expand = {
    never: await graph('flows.txt', flows, new Set(ends)),
    rule: await graph('steps.txt', steps, new Set([...ends_, ...branched])),
  };
  const lines = ['import ProvablyHarmless.Policy', '', `/-! ${quote(title)} -/`, '', 'open ProvablyHarmless.Policy', '', 'set_option maxRecDepth 100000', ''];
  if (claims.some((c) => c.kind === 'never')) lines.push('#graph flows from "flows.txt"');
  if (claims.some((c) => c.kind === 'rule')) lines.push('#graph steps from "steps.txt"');
  const asked = new Map();
  claims.forEach((c, i) => {
    // Two recipients can be the same calls, such as the logs and the service that collects them.
    const same = c.kind === 'never' ? `${c.origin} ${c.to}` : i;
    c.id = asked.get(same) ?? `claim${i + 1}`;
    if (asked.has(same)) return;
    asked.set(same, c.id);
    const says = quote(c.promise.says);
    lines.push('', `/-- ${says} -/`);
    if (c.kind === 'never') lines.push(`#never ${c.id} : flows from ${id(c.origin)} to ${c.to.map(id).join(', ')}`);
    if (c.kind === 'covers') lines.push(`#covers ${c.id} : ${JSON.stringify(c.items)} in ${JSON.stringify(c.actual)}`);
    if (c.kind === 'rule') {
      // Branches another rule decides stay open here.
      const open = program.steps.filter(([a]) => decided.has(a) && !c.decided.has(a)).map(([a, b]) => [a, b]);
      const tests = [...c.tests.map(([q, answer, a, b]) => `(${q}, ${answer}, ${id(a)}, ${id(b)})`), ...open.flatMap(([a, b]) => [`(0, true, ${id(a)}, ${id(b)})`, `(0, false, ${id(a)}, ${id(b)})`])];
      const values = candidates(c);
      const safe = (text) => c.inputs.reduce((t, name) => t.replace(new RegExp(`(?<!«)\\b${name}\\b`, 'g'), `«${name}»`), text);
      lines.push(`#rule ${c.id} : steps from ${id(c.entry)} to ${c.to.map(id).join(', ')}`);
      lines.push(`  with ${tests.join(', ')}`);
      lines.push(`  over ${c.inputs.map((name, j) => `(«${name}» : ${values[j].join(', ')})`).join(' ')}`);
      lines.push(`  asking ${c.questions.map((q) => safe(q.ask)).join(', ')}`);
      lines.push(`  allowing (${safe(c.allow)})`);
    }
  });
  const out = createWriteStream(join(dir, 'Policy.lean'));
  out.end(lines.join('\n') + '\n');
  await once(out, 'finish');
  return { names, expand };
}

/** Where each step of a path happens, and whether the path is concrete enough to call a counterexample. */
export function trace(program, nodes, root) {
  const wanted = new Set(nodes.slice(1).map((n, i) => `${nodes[i]},${n}`));
  const at = new Map();
  for (const [a, b, why, line] of program.flows) {
    const key = `${a},${b}`;
    if (wanted.has(key) && (!at.has(key) || at.get(key)[0] > why)) at.set(key, [why, program.names[line]]);
  }
  const lines = [], whys = [];
  for (let i = 1; i < nodes.length; i++) {
    const [why, line] = at.get(`${nodes[i - 1]},${nodes[i]}`) ?? [0, undefined];
    if (line && lines.at(-1)?.at !== line) lines.push({ at: line, why, code: source(root, line) });
    else if (line && lines.at(-1)) lines.at(-1).why = Math.max(lines.at(-1).why, why);
    whys.push(why);
  }
  // Assignments and calls are certain. A value inside another value is likely, twice. The rest are guesses.
  return { steps: lines, clear: whys.every((why) => why <= 2) && whys.filter((why) => why === 2).length <= 2 };
}

const files = new Map();
export function source(root, at) {
  const cut = at.lastIndexOf(':');
  const file = at.slice(0, cut);
  if (!files.has(file)) {
    try {
      files.set(file, readFileSync(join(root, file), 'utf8').split('\n'));
    } catch {
      files.set(file, []);
    }
  }
  return files.get(file)[Number(at.slice(cut + 1)) - 1]?.trim() ?? '';
}


/** The calls on a way through the program, to show how it avoids a condition. */
export function route(program, nodes) {
  const calls = new Map();
  for (const c of program.calls) if (!/^(core|alloc|std|tracing|tracing_core|log)::/.test(c.callee)) calls.set(c.block, `${c.callee} at ${c.at}`);
  return nodes.map((n) => calls.get(n)).filter(Boolean);
}
