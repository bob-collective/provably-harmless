# Provably Harmless

**Write the rules in Markdown. Prove what they allow.**

[Quickstart](#quickstart) · [Policies](policy/README.md) · [Using the library](#using-the-library) · [Examples](#examples) · [MIT](LICENSE)

Provably Harmless is a Lean 4 library for executable specifications. It turns Markdown lists into authorization checks and tables into state machines. Use the same functions in your application and in your proofs.

**The specification is a build input.** You can review a policy change without reading Lean. When you change a rule, Lean checks whether the guarantees still hold.

## A deployment policy

A build can go to staging as soon as it passes. Production needs a maintainer’s approval. Here’s the entire `Release.md`:

```markdown
# Releases

## Deploy

Allow when all of the following hold:

- The build passed.
- If the target is production, a maintainer approved the build.

## Guarantees

- An unapproved build never reaches production.
- A passing build can reach staging without approval.
```

Delete the second condition and unapproved builds can reach production. Make approval mandatory everywhere and staging breaks. **Both edits fail the build**, for different reasons. The second guarantee rules out a policy that simply denies everything.

## Quickstart

Install [Lean via elan](https://lean-lang.org/install/), then run:

```sh
git clone https://github.com/bob-collective/provably-harmless.git
cd provably-harmless
lake build
```

The repository pins [Lean 4.36.0](lean-toolchain). The library has no third-party package dependencies and needs no external solver.

<details>
<summary>Run the deployment policy above</summary>

Save the Markdown above as `Release.md` in the repository root. Save this as `Release.lean` next to it:

```lean
import ProvablyHarmless

open ProvablyHarmless

run_cmd markdown "Release.md" "Releases" do
  let deploy ← authorization "Deploy" `canDeploy [
    ("the build passed", `passed),
    ("the target is production", `production),
    ("a maintainer approved the build", `approved)]
  guarantees [
    ("An unapproved build never reaches production", `productionNeedsApproval,
      ← `(∀ passed, $deploy passed true false = false),
      ← `(tactic| (intro passed; cases passed <;> rfl))),
    ("A passing build can reach staging without approval", `stagingAllowsPreview,
      ← `($deploy true false false = true),
      ← `(tactic| rfl))]

#eval canDeploy true true false
#eval canDeploy true false false
```

Run `lake env lean Release.lean`. The same passing, unapproved build gets `false` for production and `true` for staging. Try either edit above and rerun the command. Lean names the guarantee it could not prove.

</details>

## Using the library

Add Provably Harmless to your project's `lakefile.toml`:

```toml
[[require]]
name = "provably-harmless"
git = "https://github.com/bob-collective/provably-harmless.git"
rev = "v0.1.0"
```

Run `lake update` and `lake build ProvablyHarmless`, then `import ProvablyHarmless` in your Lean file.

| API | What it does |
| --- | --- |
| [`authorization`](ProvablyHarmless.lean) | Builds a decision function from a checklist. Every bullet must hold. `Either` allows one or both alternatives. `If` adds a conditional requirement. |
| [`transitions`](ProvablyHarmless.lean) | Builds a function from a state and an event to the next state and an optional action. Unlisted pairs do nothing. Duplicate pairs are errors. |
| [`guarantees`](ProvablyHarmless.lean) | Checks a proof for each required claim. A missing guarantee or an unknown phrase stops the build. |
| [`atMostOnce`](ProvablyHarmless.lean) | Proves that an action happens at most once over any finite sequence of events, given a proof about each individual transition. |
| [`Postgres.check`](ProvablyHarmless/Postgres.lean) | Compares the expected rows with a read-only PostgreSQL snapshot. |

### What you need to prove

An engineer defines the vocabulary, maps each guarantee to a precise statement in Lean and supplies a proof. Reviewers can then change the rules in Markdown. Register the file as a [Lake build input](lakefile.toml) so edits trigger verification.

Provably Harmless is a research prototype. It accepts a defined vocabulary, not arbitrary English. Review the mapping from words to Lean as carefully as the rules themselves. The proof covers the model. A separate implementation needs its own evidence that it follows the model.

## Privacy policies and terms of service

You already have a specification: what you promise your users. [Policies](policy/README.md) compiles it into statements about a Rust codebase, and Lean proves or refutes each one on every pull request.

## Examples

### Single-use passes

[Door.md](Door.md) specifies who can enter and what happens to a pass after each visit. [Door.lean](Door.lean) proves that no sequence of visits can open the door twice with one pass.

<details>
<summary>Run the model and see a two-step counterexample</summary>

Try two visitors with the same pass:

```sh
lake exe play escorted staff
```

```text
Escorted visitor: door opens (Valid → Spent)
Staff member: door stays closed (Spent → Spent)
```

Change one word in [the transition table](Door.md#state-transitions) and run `lake build`:

```diff
-| Valid | Entry authorized | Spent | Open the door |
+| Valid | Entry authorized | Valid | Open the door |
```

```text
Door.md:21: broken guarantee: A pass opens the door at most once.
1. An eligible visitor presents the pass. The door opens. Pass: Valid → Valid. (Door.md:14)
2. Another eligible visitor uses the same pass. The door opens. Pass: Valid → Valid. (Door.md:14)
```

Restore `Spent` and rebuild. The [example](Door.lean) searches for a shortest counterexample to single use. **Broken guarantee** means Lean checked a specific violation. **Could not prove** means the proof failed without establishing a violation.

</details>

### PostgreSQL

A proof can pass on Monday and an administrator can edit a row on Tuesday. The [PostgreSQL example](CheckDoor.lean) checks the live table against the explicit rows in `Door.md`.

<details>
<summary>Check a read-only snapshot</summary>

Install `psql` and configure a [PostgreSQL service](https://www.postgresql.org/docs/current/libpq-pgservice.html) named `door_reader` with read-only access to `public.door_transitions`. Its text columns are `current_state`, `event`, `next_state` and `action`.

```sh
PGSERVICE=door_reader lake exe check-door
```

The command returns `0` for a match, `1` for missing, extra, changed or repeated rows, and `2` if it can't read a complete snapshot. Row order doesn't matter. A match says nothing about changes between checks. `lake build` never connects to PostgreSQL.

</details>

### Games

[Play four puzzles](https://provably-harmless.vercel.app/) or [play offline](https://github.com/bob-collective/provably-harmless/releases/latest/download/index.html). Find a loophole in the [rules](Bureau.md), fix it, then try the same trick again. Run `lake exe bureau` and open `.lake/bureau/public/index.html` to play locally. The optional online leaderboard checks your moves against the same Lean-generated tables before posting your nickname and score.

### The surprise audit

Try [The surprise audit](https://provably-harmless.vercel.app/audit/) in your browser with either of two ready-to-run Rust programs, or follow the local instructions below to write your own.

The Bank of Improbable Wealth wants you to check a Rust `fn split(deposit: u8) -> (u8, u8)`. For every deposit from 0 to 255, [practice](bureau/audit/Practice.md) checks that the old till’s total (the sum of the two balances modulo 256) equals the deposit. The [real audit](bureau/audit/Audit.md) checks that the full sum equals the deposit instead. After a successful check, pick a deposit to count again. Can the books pass while the money doesn’t add up?

<details>
<summary>Play with your own Rust or publish the static challenge</summary>

From the repository root, use the pinned Lean toolchain (via elan), Node.js 26, and a running Linux Docker engine with CPU and memory limits enabled. Your user must be able to run Docker. Build the image once (network access is needed for the base images and Rust’s Wasm target):

```sh
lake build
docker build -t bureau-audit bureau/audit
```

Start local play and open <http://127.0.0.1:8412/audit/> in a recent browser with WebAssembly and Web Workers. Don’t expose the loopback server publicly.

```sh
node bureau/audit/audit.mjs serve
```

Each check compiles once in a networkless, resource-limited container without host mounts, then records each pair from a fresh Wasm instance. Lean checks the selected Markdown guarantee against that table, not the correctness of Rust, the compiler, or the execution engines. The downloadable Lean receipt records the Rust and Wasm SHA-256 digests and the checked table. The page checks those bindings before replaying the same bytes in a separate, time-limited browser worker. The digests are not signatures. To inspect the proof, run `lake env lean /path/to/audit-receipt.lean` from the repository root; a rejected guarantee reports its counterexample and exits nonzero. Use `sha256sum /path/to/split.wasm` to compare the binary with the receipt.

To publish, build the usual Bureau and then run the optional static build (same prerequisites):

```sh
lake exe bureau
node bureau/audit/audit.mjs build
```

Serve `.lake/bureau/public` over HTTPS (or `python3 -m http.server 8000 --bind 127.0.0.1 --directory .lake/bureau/public` for a local preview). The build adds the Bank link and writes `/audit/` with Rust specimens compiled and checked by the same verifier. That page serves static files only and doesn’t change scores. The ordinary Bureau build and offline download remain unchanged.

</details>

## License

[MIT](LICENSE)

*Because mostly harmless isn't a specification.*
