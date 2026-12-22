import ProvablyHarmless

open ProvablyHarmless
namespace Door

inductive Pass where | valid | revoked | spent
  deriving DecidableEq

inductive Event where | authorized | denied | revoke

def present (allowed : Bool) := if allowed then Event.authorized else .denied

private def outcome (row : Rule) : String :=
  let effect := if row.action == "None" then "The door stays closed." else "The door opens."
  s!"{effect} Pass: {row.state} → {row.next}. ({row.loc})"

private def witness (events : List Rule) (before : List Rule := []) : Spec Witness := do
  let inputs := events.toArray.map (·.input)
  let mut steps := #[]
  let mut presented := false
  for row in before ++ events do
    let event := match row.event with
      | "Entry authorized" => if presented then "Another eligible visitor uses the same pass."
        else "An eligible visitor presents the pass."
      | "Entry denied" => "Entry is denied."
      | _ => "Someone revokes the pass."
    presented := presented || row.event == "Entry authorized"
    steps := steps.push s!"{steps.size + 1}. {event} {outcome row}"
  return ⟨← `([$inputs,*]), "\n".intercalate steps.toList⟩

private def revokedExample (rules : Array Rule) : Spec (Option Witness) := do
  let revoke ← match rules.find? (fun r => r.state == "Valid" && r.event == "Pass revoked") with
    | some row => pure row
    | none => pure ⟨"default rule", "Valid", "Pass revoked", "Valid", "None", ← `(.revoke)⟩
  let later := if revoke.action == "None" then shortest rules revoke.next 0 else some []
  if later.isNone && revoke.next == "Revoked" then return none
  return some (← witness (later.getD []) [revoke])

run_cmd markdown "Door.md" "Single-use passes" do
  let grant ← authorization "Entry" `mayEnter [
    ("the pass is signed", `signed), ("the holder is on staff", `staff),
    ("the holder has an escort", `escorted)]
  let states : Words := [("Valid", ← `(.valid)), ("Revoked", ← `(.revoked)), ("Spent", ← `(.spent))]
  let step ← transitions `step (← `(Machine Pass Event Unit)) states
    [("Entry authorized", ← `(.authorized)), ("Entry denied", ← `(.denied)), ("Pass revoked", ← `(.revoke))]
    [("Open the door", ← `(()))]
  let rules := (← get).rules
  let rows := rules.toList.map fun r => (r.loc, [r.state, r.event, r.next, r.action])
  emit (← `(def $(Lean.mkIdent `transitionsTable) : List (String × List String) := $(Lean.quote rows)))
  let twice ← (shortest rules "Valid" 1).mapM (fun path => witness path)
  let denied ← (rules.find? fun r =>
    r.event == "Entry denied" && (r.next != r.state || r.action != "None")).mapM fun row => do
      return Witness.mk (← resolve states row.state) s!"The visitor fails the entry check. {outcome row}"
  guarantees [
    ("If the entry check rejects a visitor, the door stays closed and the pass stays unchanged", `denied,
      ← `(∀ pass, $step pass .denied = (pass, none)),
      ← `(tactic| (intro pass; cases pass <;> rfl))),
    ("A pass opens the door at most once", `oneEntry,
      ← `(∀ events, (run $step .valid events).2 ≤ 1),
      ← `(tactic| (
        intro events
        refine atMostOnce $step (fun s => s matches .spent) ?_ .valid events
        intro s e
        cases s <;> cases e <;> decide))),
    ("Revoking a valid pass marks it revoked and keeps the door closed from then on", `revoked,
      ← `(∀ events, (run $step .valid (.revoke :: events)).2 = 0 ∧ $step .valid .revoke = (.revoked, none)),
      ← `(tactic| (
        intro events
        refine ⟨?_, rfl⟩
        change (run $step .revoked events).2 = 0
        induction events with
        | nil => rfl
        | cons e _ ih => cases e <;> exact ih))),
    ("An unsigned pass never opens the door", `signedOnly,
      ← `(∀ pass staff escorted, ($step pass (present ($grant false staff escorted))).2 = none),
      ← `(tactic| (intro pass staff escorted; cases pass <;> rfl))),
    ("A valid signed pass opens the door for staff and escorted visitors", `admits,
      ← `(∀ staff escorted, ($step .valid (present ($grant true staff escorted))).2.isSome = (staff || escorted)),
      ← `(tactic| (intro staff escorted; cases staff <;> cases escorted <;> rfl)))]
    [(`denied, denied), (`oneEntry, twice), (`revoked, ← revokedExample rules)]

end Door
