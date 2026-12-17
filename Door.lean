import ProvablyHarmless

open ProvablyHarmless
namespace Door

inductive Pass where | valid | revoked | spent

inductive Event where | authorized | denied | revoke

def present (allowed : Bool) := if allowed then Event.authorized else .denied

run_cmd markdown "Door.md" "Single-use passes" do
  let grant ← authorization "Entry" `mayEnter [
    ("the pass is signed", `signed), ("the holder is on staff", `staff),
    ("the holder has an escort", `escorted)]
  let step ← transitions `step (← `(Machine Pass Event Unit))
    [("Valid", ← `(.valid)), ("Revoked", ← `(.revoked)), ("Spent", ← `(.spent))]
    [("Entry authorized", ← `(.authorized)), ("Entry denied", ← `(.denied)), ("Pass revoked", ← `(.revoke))]
    [("Open the door", ← `(()))]
  guarantees [
    ("A pass opens the door at most once", `oneEntry,
      ← `(∀ events, (run $step .valid events).2 ≤ 1),
      ← `(tactic| (
        intro events
        refine atMostOnce $step (fun s => s matches .spent) ?_ .valid events
        intro s e
        cases s <;> cases e <;> decide))),
    ("A revoked pass never opens the door", `revoked,
      ← `(∀ events, (run $step .revoked events).2 = 0 ∧ $step .valid .revoke = (.revoked, none)),
      ← `(tactic| (
        intro events
        refine ⟨?_, rfl⟩
        induction events with
        | nil => rfl
        | cons e _ ih => cases e <;> exact ih))),
    ("An unsigned pass never opens the door", `signedOnly,
      ← `(∀ pass staff escorted, ($step pass (present ($grant false staff escorted))).2 = none),
      ← `(tactic| (intro pass staff escorted; cases pass <;> rfl))),
    ("A valid signed pass opens the door for staff and escorted visitors", `admits,
      ← `(∀ staff escorted, ($step .valid (present ($grant true staff escorted))).2.isSome = (staff || escorted)),
      ← `(tactic| (intro staff escorted; cases staff <;> cases escorted <;> rfl)))]

end Door
