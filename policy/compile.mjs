// What the model sees when it compiles a policy, and what it is asked to write.
import { createWriteStream, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { render } from './link.mjs';

export const prompt = `You compile privacy policies and terms of service into statements that a proof checker will settle against a Rust codebase. You decide what the policy promises and which code names that is about. You never decide whether the code complies. Report what the policy says, even if you can see that the code differs.

You are in a directory with:
- policy-N.txt: the numbered sentences of each policy
- repo/: the source code
- fields.txt: every struct field, as "Type.field: type @ file:line"
- calls.txt: calls to outside functions, as "count path [macros]"
- lookups.txt: outside calls with a constant string, such as headers.get("x-real-ip")
- functions.txt, constants.txt, columns.txt (database columns)
- types.txt: types from outside that calls are given, as "count type"
- branches.txt: every condition, as "function | file:line | expression | arms"

Read each policy completely. Search the text files and the source to find the right names; they are large, so use grep. Then write lock.json:

{
  "data": {
    "phone number": {
      "is": [PATTERN, ...],                      every place this data enters or is stored
      "words": ["phone", "mobile"],              lower-case words that name it in code
      "not": [{"name": "Type.field", "because": "..."}]   places with such a name that hold something else
    }
  },
  "recipients": { "ad network": [PATTERN, ...] }, the outside calls through which data leaves for them
  "promises": [
    {"id": "p1", "policy": 0, "sentences": [41], "reads": "one plain sentence: what this means for the code", ...one FORM}
  ],
  "outside": [ {"policy": 0, "sentences": [0, [3, 17]], "because": "why no code in this repository can show or break this"} ]
}

A PATTERN is one of:
  {"field": "crate::Type.name"}                  a struct field
  {"type": "crate::Type"}                        any value of this type; also a database column type from columns.txt
                                                 as a recipient, everything passed along with a value of this type, such as reporting middleware
  {"call": "path", "const": "x-real-ip"}  what an outside call returns, optionally only with this constant argument (data)
  {"call": "path", "except": ["debug","trace"], "within": "crate::module::*"}   what an outside call is given (recipients) or the call itself (actions). "macros" instead of "except" lists the only macros to count.
A name may end in * to match everything that starts with it.

A FORM is one of:
  "never": {"data": ["phone number"], "recipients": ["ad network"]}
      the policy says this data does not go there
  "only": {"data": "phone number", "recipients": ["SMS provider"]}
      the policy says this data goes to these recipients only; it is checked against every other recipient you list
  "lists": {"recipient": "ad network", "data": ["page visited"]}
      the policy lists what a recipient is given; it is checked against every other kind of data you list
  "does": {"data": "phone number", "recipient": "SMS provider"}
      the policy says this does happen. Add one for every flow the policy discloses that this code performs. It is a control: if the checker cannot find the flow, your patterns are incomplete.
  "rule": {"entry": "crate::lend", "action": [PATTERN], "within": [], "inputs": {"open": {"of": "store::count("}, "banned": {"of": "Ban::lookup(", "is": "Some"}}, "allow": "open < 5 ∧ banned = 0"}
      the policy says when something is allowed. "of" is the start of an expression exactly as branches.txt prints it, or a list of them. With "is", the input is 1 when the value is that variant and 0 otherwise. A true/false expression is an input that is 1 when true. "allow" is the policy's rule as arithmetic over the inputs, with ∧ ∨ ¬ < ≤ = ≠ + * / and whole numbers. Durations are in seconds: give those inputs "unit": "seconds". Take it from the policy's words, never from the code. A condition checked inside a function that "entry" calls counts only through that call: use the call as the input, such as {"of": "check_card(", "is": "Continue"} for \`check_card(..)?\`. "within" lists functions between "entry" and the action, if the action happens deeper than "entry".
  "covers": {"items": ["PDF", "PNG"], "constant": "crate::FORMATS", "separator": ","}
      the policy names a list and the code has a constant that must contain all of it

Rules:
- Account for every sentence: in a promise or in "outside". Headings and contact details go outside.
- A promise needs code in this repository that could break it. What depends on people, other systems, server settings or law goes outside, with the specific reason.
- List every kind of personal data that this code handles, also kinds the policy does not mention. Undisclosed data is what "lists" is for.
- List every recipient this code sends data to: logs, error monitoring, mail, chat, analytics, HTTP services. A log line may reach more than one: read how logging is set up. If a tracing layer forwards log events to a service, those events belong to that service as well.
- Middleware from outside that reports requests, is a recipient too. Bind its type from types.txt, for example {"type": "some_apm::layer::*"}.
- A whole request or header map holds everything a visitor sends. If the app reads some kind of data from headers, bind the request and header map types to that data as well, for example {"type": "http::request::Request"}.
- For data, prefer the fields and columns it is stored in and the header or request value it arrives as. Include all of them.
- Do not turn vague sentences into precise ones. "We may collect X" is a disclosure: use "does" if the code does it.
- Copy names exactly as the text files print them.
- Write lock.json and nothing else. Do not change repo/.`;

const lines = (file, items) => {
  const out = createWriteStream(file);
  for (const item of items) out.write(item + '\n');
  out.end();
};

const plumbing = /^(tracing(_core)?::(callsite|__macro_support|dispatcher|metadata|field)|log::|core::fmt|core::panicking)/;

export function inventory(program, policies, dir) {
  policies.forEach(({ from, text }, i) => writeFileSync(join(dir, `policy-${i}.txt`), `${from}\n\n${text.map((s, n) => `[${n}] ${s}`).join('\n')}\n`));
  lines(join(dir, 'fields.txt'), new Set(program.fields.map((f) => `${f.ty}.${f.name}: ${f.shape}`)));
  lines(join(dir, 'constants.txt'), [...program.constants].map(([path, value]) => `${path} = ${JSON.stringify(value).slice(0, 2000)}`));
  lines(join(dir, 'functions.txt'), program.functions.map((f) => `${f.path} @ ${f.at}`));
  lines(join(dir, 'columns.txt'), program.names.filter((n) => /^t\|.+::columns::\w+$/.test(n)).map((n) => n.slice(2)));
  const types = new Map();
  for (const c of program.calls) for (const t of c.types) types.set(t, (types.get(t) ?? 0) + 1);
  lines(join(dir, 'types.txt'), [...types].filter(([t]) => !/^(core|alloc|std)::/.test(t)).sort((a, b) => b[1] - a[1]).map(([t, n]) => `${n} ${t}`));
  const own = new Set(program.functions.map((f) => f.path));
  const calls = new Map(), lookups = new Map();
  for (const c of program.calls) {
    if (plumbing.test(c.callee)) continue;
    const key = `${c.callee}${own.has(c.callee) ? ' (own)' : ''}${c.macros.length ? ` [${c.macros.at(-1)}]` : ''}`;
    calls.set(key, (calls.get(key) ?? 0) + 1);
    const strings = c.consts.filter((v) => /^[\w:.\-/ ]{2,80}$/.test(v) && !/^\d+$/.test(v));
    if (strings.length && !own.has(c.callee)) lookups.set(`${c.callee}(${strings.map((v) => JSON.stringify(v)).join(', ')}) @ ${c.at}`, 1);
  }
  lines(join(dir, 'calls.txt'), [...calls].sort((a, b) => b[1] - a[1]).map(([key, n]) => `${n} ${key}`));
  lines(join(dir, 'lookups.txt'), lookups.keys());
  lines(join(dir, 'branches.txt'), program.branches
    .map((b) => [b, render(b.test)])
    .filter(([, text]) => !/STATIC_MAX_LEVEL|LevelFilter::current|__level_to_log|has_been_set|Log::enabled/.test(text))
    .map(([b, text]) => `${b.within} | ${b.at} | ${text.slice(0, 600)} | ${b.arms.map((a) => a[0]).join('/')}`));
}
