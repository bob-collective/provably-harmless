# Provably Harmless

**Can two people get in with one single-use pass?**

A visitor walks in and hands their pass to a friend. The door has to remember that the first visitor used it. In [the rules](Door.md), that comes down to one word:

```diff
-| Valid | Entry authorized | Spent | Open the door |
+| Valid | Entry authorized | Valid | Open the door |
```

Make that change and `lake build` shows how to get in twice:

```text
Door.md:21: broken guarantee: A pass opens the door at most once.
1. An eligible visitor presents the pass. The door opens. Pass: Valid → Valid. (Door.md:14)
2. Another eligible visitor uses the same pass. The door opens. Pass: Valid → Valid. (Door.md:14)
```

Both steps point to the same row. The problem isn't who got in. It's what the door forgot.

## Try it

1. Install [Lean via elan](https://lean-lang.org/install/). Run `lake build` in this directory. The original rules pass.
2. In [Door.md](Door.md), change **Spent** to **Valid** in the first row. Save and run `lake build` again.
3. Put **Spent** back. In the next row, change the next state from **Revoked** to **Valid**. Rebuild. This time someone revokes the pass and a visitor still gets in.
4. Restore **Revoked** and rebuild. All four guarantees pass again.

Lake uses the pinned toolchain and tracks the Markdown file. No other packages or services are required.

## What to review

Read [Door.md](Door.md) from top to bottom. You don't need to read Lean.

- **Entry** decides who qualifies. Every bullet must hold. **Either** means one or both. **If** adds a requirement only when its condition holds.
- **State transitions** say what happens to the pass and the door. An event without a row does nothing. Two rows for the same state and event are an error.
- **Guarantees** say what must always be true. They include a promise to let eligible people in. Otherwise a permanently locked door would pass the safety checks.

## What the proof covers

[The reader](ProvablyHarmless.lean) translates the Markdown into the rules Lean checks. [The door example](Door.lean) gives each phrase its meaning and proves the guarantees. The single-use proof covers **every finite sequence of events**, not just the two visits above.

For single use and revocation, the reader tries the shortest paths first. It reports a broken guarantee only if Lean evaluates that very guarantee to false for the example. **Could not prove** means something different: the proof failed, but the checker hasn't shown a way to break the rule.

This is a research prototype. It accepts a small vocabulary, not arbitrary English. Unknown phrases, malformed tables and missing guarantees stop the build. Engineers need to review the meaning assigned to each phrase. Proving the model doesn't prove that a real lock, app or signature reader follows it.

*Because mostly harmless isn't a specification.*
