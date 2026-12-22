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

## Try the door

Install [Lean via elan](https://lean-lang.org/install/) and run this in the repository:

```sh
lake exe play escorted staff
```

```text
Escorted visitor: door opens (Valid → Spent)
Staff member: door stays closed (Spent → Spent)
```

Each run starts with one valid pass. Try `lake exe play alone unsigned revoke escorted`. Mix the five moves in any order: `escorted`, `staff`, `alone` (a visitor without an escort), `unsigned` (a staff member with no signature on the pass) and `revoke`.

[The player](Play.lean) runs the entry decision and state transitions Lean proves, not a second copy of the rules. The people and signatures are fictional inputs. Lake tracks the Markdown and checks it before playing. No other packages or services are required.

## Break a rule

1. In [Door.md](Door.md), change **Spent** to **Valid** in the first row. Save and run `lake build` to see the two visits above.
2. Put **Spent** back. In the next row, change the next state from **Revoked** to **Valid**. Rebuild. This time someone revokes the pass and a visitor still gets in.
3. Restore **Revoked** and rebuild. All five guarantees pass again.

What if a stranger can **use up your pass without getting in**? Add this row to the table and try `lake exe play alone staff`:

```text
| Valid | Entry denied | Spent | None |
```

The door never opens twice, but the staff member loses their turn. That's why a rejected visit must leave the pass alone. Lean rejects this change before the player starts. Remove the row to play again.

## What to review

Read [Door.md](Door.md) from top to bottom. You don't need to read Lean.

- **Entry** decides who qualifies. Every bullet must hold. **Either** means one or both. **If** adds a requirement only when its condition holds.
- **State transitions** say what happens to the pass and the door. An event without a row does nothing. Two rows for the same state and event are an error.
- **Guarantees** say what must always be true. They include a promise to let eligible people in. Otherwise a permanently locked door would pass the safety checks.

## Does the database still match?

A proof can pass on Monday and an administrator can edit a rule on Tuesday. The optional [PostgreSQL check](CheckDoor.lean) compares a live snapshot with the **explicit rows** Lean read from `Door.md`. It doesn't connect to a database during `lake build`.

With `psql` installed, point a [PostgreSQL service](https://www.postgresql.org/docs/current/libpq-pgservice.html) named `door_reader` at a database where the role can only read `public.door_transitions`. Its text columns are `current_state`, `event`, `next_state` and `action`, in the same vocabulary as the Markdown.

```sh
PGSERVICE=door_reader lake exe check-door
```

The order of the rows doesn't matter. The checker exits with `0` for a match, `1` for different rows and `2` if it can't read a complete snapshot. It rejects extra, missing, changed and repeated rows. It points to the affected Markdown lines without printing database contents. A refused read or a row security policy that would filter the result is not a match.

The result describes one read-only snapshot. On a standby it also shows the primary's timestamp for the last replayed transaction, when available. That isn't a measure of lag. A match doesn't rule out edits between checks or a server that misrepresents its data.

## What the proof covers

[The reader](ProvablyHarmless.lean) translates the Markdown into the rules Lean checks. [The door example](Door.lean) gives each phrase its meaning and proves the guarantees. The single-use proof covers **every finite sequence of events**, not just the two visits above.

For single use and revocation, the reader tries the shortest paths first. For a rejected visit, one row can show the problem. It reports a broken guarantee only if Lean evaluates that very guarantee to false for the example. **Could not prove** means something different: the proof failed, but the checker hasn't shown a way to break the rule.

This is a research prototype. It accepts a small vocabulary, not arbitrary English. Unknown phrases, malformed tables and missing guarantees stop the build. Engineers need to review the meaning assigned to each phrase. Proving the model doesn't prove that a real lock, app or signature reader follows it.

*Because mostly harmless isn't a specification.*
