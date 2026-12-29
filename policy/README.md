# Policies

**Your privacy policy says what your code does. Check that it's true.**

List your policies in `harmless.json`:

```json
{ "policies": ["https://example.com/privacy", "docs/terms.md"] }
```

Then every pull request gets an answer for each promise that code can keep or break:

| | The policy says | What we checked |
| --- | --- | --- |
| ❌ Now broken | “We never send your email address to our telemetry provider.” | The reader's email address never reaches the telemetry provider. |
| ✅ Proved | “The report never contains your network address.” | The reader's network address never reaches the telemetry provider. |

A broken promise comes with the lines of code that break it. A broken rule comes with numbers: *the policy forbids it, but the code goes ahead with 1 open loan and 31 days overdue.*

## How it works

1. **Compile.** A model reads the policies and writes `harmless.lock.json`: what each sentence means for the code, and which fields and calls it is about. It accounts for every sentence, including the ones no code can break. You review this file once. It quotes the policy, not the model.
2. **Extract.** A compiler plugin builds your workspace and records which values can end up where and which code can run after which, including async code, closures and trait objects.
3. **Prove.** Lean settles each promise over that record. There is no model in this step. It either proves that no way exists or shows one.

`check` runs steps 2 and 3. It stops if the policy has changed, if the code no longer matches the lockfile, or if a new field sounds like data the policy is about.

## Try it

You need [Rust via rustup](https://rustup.rs/), [Lean via elan](https://lean-lang.org/install/) and Node.js 22 or newer. The first run builds the plugin.

```sh
node policy/harmless.mjs check policy/fixture
```

Now make the [library](fixture/src/main.rs) report `reader.email` instead of `reader.id` and run it again.

To compile your own policies, name a command that runs a coding agent. It gets the prompt as its last argument. The default is Claude Code.

```sh
HARMLESS_MODEL="claude -p --allowedTools Read,Grep,Glob,Write,Edit" node policy/harmless.mjs compile path/to/repository
```

## On GitHub

**As a workflow:**

```yaml
on: pull_request
permissions: { contents: read, checks: write }
jobs:
  policies:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v6
      - uses: bob-collective/provably-harmless@main
```

**As an App,** on a server with Docker:

```sh
docker build -t provably-harmless -f policy/Dockerfile .
node policy/register.mjs your-organization https://your-server.example ./store-credentials
HARMLESS_APP_ID=… HARMLESS_APP_KEY=… HARMLESS_WEBHOOK_SECRET=… node policy/app.mjs
```

`register.mjs` needs a browser and hands the credentials to a command of yours. The server listens on `127.0.0.1:8413`; put HTTPS in front of it. Each check runs in a fresh container. The stage that compiles your code has no network and no credentials. The stage before it downloads dependencies and policies, so run the server where it can't reach anything private.

A check fails when a promise gets worse than the lockfile records. A pull request that changes the lockfile says so in its check, so nobody weakens a promise unnoticed.

## What a proof means

**Proved** means Lean found no way through the recorded program. That is only as good as the record and the lockfile. In particular:

- **The lockfile decides what counts.** If it misses a place where email addresses enter, a proof says nothing about that place. Three things help: names that sound alike must be classified, flows the policy admits to must be found, and a rule whose action can never happen is an error.
- **Some ways out are not recorded.** Yes/no answers, how long something takes, and what a value reveals by which branch runs. Nor does the record follow data through a database and back unless the lockfile names the column.
- **Outside code is assumed to do what its types allow.** A library that writes its arguments to disk is a recipient you have to list.
- **Only Rust is read.** Not SQL, not the frontend, not your infrastructure.
- **Build scripts run.** One that wants to can forge the record. Review them like any other code.

**Broken** means there is a way through the record in concrete steps. It can still be one that never happens in practice, so read it. The usual cause is a value that holds many things: a request's headers are one value to the record, so whoever gets one header seems to get them all. **Not proved** means the only ways found go through approximations.

None of this is legal advice.
