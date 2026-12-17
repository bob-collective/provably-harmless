# Provably Harmless

**Write the rules in Markdown. Prove what they allow.**

[Read the specification](Door.md) · [Run the proof](#quickstart) · [How it works](#how-it-works) · [Limitations](#limitations)

A single-use pass opens a door. Someone changes one word in the specification:

```diff
-| Valid | Entry authorized | Spent | Open the door |
+| Valid | Entry authorized | Valid | Open the door |
```

The first visitor gets in either way. The difference is what happens when they hand the pass to the next person.

Provably Harmless rejects the change. The rule *a pass opens the door at most once* no longer holds.

## Quickstart

Install [Lean via elan](https://lean-lang.org/install/). From this directory, run:

```sh
lake build
```

Lake uses the pinned Lean toolchain. There are no third-party packages or solver services.

1. Open [Door.md](Door.md). That's the entire specification a reviewer needs to read.
2. In the first row, change the **next state** from **Spent** to **Valid**. Save it and run `lake build` again.
3. Look for the failed guarantee in the output:

   > Door.md:21: could not prove: A pass opens the door at most once.

4. Restore **Spent** and rebuild. The build succeeds.

## Reading a specification

**Who gets in?** All the bullets must hold. An **Either** bullet needs one or both alternatives. An **If** bullet adds a requirement only when its condition holds.

- The pass is signed.
- Either the holder is on staff or the holder has an escort.

**What happens next?** Each row names one event in one state. No row wins by priority. A second row for the same pair is an error. An unlisted event leaves the state alone and does nothing.

| Current state | Event | Next state | Action |
| --- | --- | --- | --- |
| Valid | Entry authorized | Spent | Open the door |
| Valid | Pass revoked | Revoked | None |

**What must stay true?** The guarantees cover both safety and useful behavior. A door that never opens would satisfy the single-use rule. It would fail the guarantee that eligible visitors get in.

## How it works

The Markdown is the input, not a report. [The reader](ProvablyHarmless.lean) translates a small, deliberately strict subset of Markdown into typed Lean definitions and proof obligations. Lean checks the proofs. The single-use proof covers every finite sequence of events, not just a collection of examples.

A reviewer edits the Markdown. An engineer defines the vocabulary, connects it to the system and proves the guarantees. [Door.lean](Door.lean) is the complete example of that binding. [Lake](lakefile.toml) tracks the Markdown as a build input.

Unknown phrases, extra prose, malformed tables, duplicate transitions and missing guarantees stop the build. There is no language model in the verification path.

## Limitations

This is a research prototype. It understands a controlled vocabulary, not arbitrary English. A new concept needs a new binding. Review that binding as carefully as the rules.

The example proves properties of a model. It says nothing about a particular lock, signature verifier or application until someone also proves that implementation follows the model.

*Because mostly harmless isn't a specification.*
