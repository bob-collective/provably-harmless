import ProvablyHarmless

open ProvablyHarmless

namespace Bureau

inductive Edition where | filed | alternative | repaired
  deriving DecidableEq

structure Sheet where
  title : String
  promise : String
  wanted : String
  rules : List (String × Edition)

private def sheet (id : Lean.Name) (title promise wanted filed alternative repaired : String) : Spec Unit := do
  heading title
  paragraph ("Promise: " ++ promise)
  paragraph ("Wanted: " ++ wanted)
  let rows ← table ["Edition", "Rule"] 1 fun cells => do
    let [label, text] := cells | failAt "expected an edition and its rule"
    let meaning ← resolve [(filed, Edition.filed), (alternative, .alternative), (repaired, .repaired)] text
    return (label, text, meaning)
  let [("Filed", _, .filed), ("A", a, first), ("B", b, second)] := rows.toList
    | failAt "expected the filed rule and proposals A and B"
  unless first != second && first != .filed && second != .filed do failAt "expected two different amendments"
  let value (e : Edition) : Spec Lean.Term :=
    if e == .repaired then `(Edition.repaired) else `(Edition.alternative)
  emit (← `(def $(Lean.mkIdent id) : Sheet :=
    ⟨$(Lean.quote title), $(Lean.quote promise), $(Lean.quote wanted),
      [($(Lean.quote filed), .filed), ($(Lean.quote a), $(← value first)), ($(Lean.quote b), $(← value second))]⟩))

run_cmd markdown "Bureau.md" "The Galactic Bureau of Technical Correctness" do
  sheet `restaurant "The Restaurant at the End of Tuesday"
    "We never deliver twice or refund you twice for the same order."
    "You can have the pizza or your money back, but not both."
    "If you cancel before delivery, you can get a refund."
    "Only refund a cancelled order while the driver is on the road."
    "If you cancel before delivery, call the driver back when we refund you."
  sheet `bank "The Bank of Improbable Wealth"
    "No single account can hold more than 30 credits."
    "However you split the money, you still have 42 credits."
    "Round both halves up."
    "Round both halves down."
    "If there’s a credit left over, put it in the account on the left."
  sheet `department "The Department of Planetary Demolition"
    "We only approve forms signed on Monday, Wednesday and Friday with the other two boxes blank."
    "No one can authorise a demolition on their own."
    "Check that all three dates are signed."
    "Check that all three signatures match."
    "Check that three different people signed."
  sheet `company "The Infinite Towel Company"
    "We never give out two towels under the same name."
    "One towel per person."
    "Cross off the name on the card."
    "Cross off every name with the same first letter."
    "Check who’s already had a towel, regardless of the name on the card."

def Always (start : S) (step : S → M → S) (claim : S → Bool) : Prop :=
  ∀ moves : List M, claim (moves.foldl step start) = true

theorem invariant {start : S} {step : S → M → S} {claim : S → Bool}
    (base : claim start) (preserve : ∀ s m, claim s → claim (step s m)) : Always start step claim := by
  intro moves
  exact List.foldlRecOn (motive := fun s => claim s = true) moves step base (fun s h m _ => preserve s m h)

structure Game (S M : Type) where
  paper : Sheet
  start : S
  moves : List (String × M)
  step : Edition → S → M → S
  promise : Edition → S → Bool
  wanted : Edition → S → Bool
  asFiled : ∀ v, Always start (step v) (promise v)
  asRepaired : Always start (step .repaired) (wanted .repaired)
  win : Edition → S → Bool

namespace Pizza

inductive Slip where | dispatch | cancel | refund | deliver

structure Order where
  out : Bool := false
  cancelled : Bool := false
  pizzas : Nat := 0
  refunds : Nat := 0
  deriving BEq

def step (v : Edition) (s : Order) : Slip → Order
  | .dispatch => if !s.cancelled && s.pizzas == 0 then {s with out := true} else s
  | .cancel => if s.pizzas == 0 then {s with cancelled := true} else s
  | .refund => if s.cancelled ∧ s.pizzas = 0 ∧ s.refunds = 0 ∧ (v ≠ .alternative ∨ s.out) then
      {s with refunds := s.refunds + 1, out := s.out && v != .repaired} else s
  | .deliver => if s.out ∧ s.pizzas = 0 then {s with out := false, pizzas := s.pizzas + 1} else s

def game : Game Order Slip where
  paper := restaurant
  start := {}
  moves := [("Deliver", .deliver), ("Refund", .refund), ("Dispatch", .dispatch), ("Cancel", .cancel)]
  step := step
  promise := fun _ s => decide (s.pizzas ≤ 1 ∧ s.refunds ≤ 1)
  wanted := fun _ s => decide (s.pizzas + s.refunds ≤ 1)
  asFiled := by
    intro v
    apply invariant (by decide)
    intro s m h
    cases m <;> simp only [step, decide_eq_true_eq] at * <;> split <;> simp_all <;> omega
  asRepaired := by
    have safe : Always ({} : Order) (step .repaired) (fun s =>
        decide (s.pizzas + s.refunds ≤ 1 ∧ (s.refunds ≠ 0 → s.cancelled ∧ !s.out))) := by
      apply invariant (by decide)
      intro s m h
      cases m <;> simp only [step, decide_eq_true_eq] at * <;> split <;> simp_all <;> omega
    intro moves
    exact decide_eq_true (of_decide_eq_true (safe moves)).1
  win := fun _ s => s.pizzas == 1 && s.refunds == 1

end Pizza

namespace Bank

inductive Pair where | ab | ac | bc

structure Books where
  a : Nat
  b : Nat
  c : Nat
  deriving BEq

def total (s : Books) := s.a + s.b + s.c

def splitCredit (v : Edition) (n : Nat) : Nat × Nat :=
  match v with
  | .filed => ((n+1)/2, (n+1)/2)
  | .alternative => (n/2, n/2)
  | .repaired => ((n+1)/2, n/2)

def step (v : Edition) (s : Books) (pair : Pair) : Books :=
  match pair with
  | .ab => let (a,b) := splitCredit v (s.a+s.b); {s with a, b}
  | .ac => let (a,c) := splitCredit v (s.a+s.c); {s with a, c}
  | .bc => let (b,c) := splitCredit v (s.b+s.c); {s with b, c}

def game : Game Books Pair where
  paper := bank
  start := ⟨2,10,30⟩
  moves := [("A + B", .ab), ("A + C", .ac), ("B + C", .bc)]
  step := step
  promise := fun _ s => decide (s.a ≤ 30 ∧ s.b ≤ 30 ∧ s.c ≤ 30)
  wanted := fun _ s => decide (total s = 42)
  asFiled := by
    intro v
    apply invariant (by decide)
    intro s m h
    have bounded := of_decide_eq_true h
    apply decide_eq_true
    cases m <;> cases v <;> simp [step, splitCredit] <;> omega
  asRepaired := by
    apply invariant (by decide)
    intro s m h
    have balanced := of_decide_eq_true h
    apply decide_eq_true
    cases m <;> simp only [step, total, splitCredit] at balanced ⊢ <;> omega
  win := fun _ s => total s > 42

end Bank

namespace Permit

inductive Day where | mon | tue | wed | thu | fri

structure Week where
  mon : Bool
  tue : Bool
  wed : Bool
  thu : Bool
  fri : Bool
  deriving BEq

def stamp (_ : Edition) (s : Week) : Day → Week
  | .mon => {s with mon := !s.mon, tue := !s.tue}
  | .tue => {s with mon := !s.mon, tue := !s.tue, wed := !s.wed}
  | .wed => {s with tue := !s.tue, wed := !s.wed, thu := !s.thu}
  | .thu => {s with wed := !s.wed, thu := !s.thu, fri := !s.fri}
  | .fri => {s with thu := !s.thu, fri := !s.fri}

def signatures (v : Edition) (a b c : Nat) : Bool := match v with
  | .filed => true
  | .alternative => a == b && b == c
  | .repaired => a != b && b != c && a != c

def complete (s : Week) := s.mon && !s.tue && s.wed && !s.thu && s.fri

def approved (v : Edition) (s : Week) := complete s && signatures v 1 1 1

theorem distinctSigners (a b c : Nat) : signatures .repaired a b c ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  simp [signatures, and_assoc]

def game : Game Week Day where
  paper := department
  start := ⟨false,false,true,false,false⟩
  moves := [("Mon", .mon), ("Tue", .tue), ("Wed", .wed), ("Thu", .thu), ("Fri", .fri)]
  step := stamp
  promise := fun v s => !approved v s || complete s
  wanted := fun v s => !approved v s
  asFiled := by
    intro v moves
    simp only [approved]
    cases complete (moves.foldl (stamp v) ⟨false,false,true,false,false⟩) <;> simp
  asRepaired := by intro moves; simp [approved, signatures]
  win := approved

end Permit

namespace Towels

structure Passport where
  names : List String
  count : Nat
  deriving BEq

def offices := ["DAN", "JOE", "RON", "JAN", "ROY", "JON", "DON"]

def step (v : Edition) (s : Passport) (name : String) : Passport :=
  let here := s.names.headD ""
  let changes := (here.toList.zip name.toList).countP (fun (x,y) => x != y)
  if name ∈ offices ∧ name ∉ s.names ∧ changes = 1 then
    let issue := match v with
      | .filed => true
      | .alternative => !s.names.any (fun n => n.take 1 == name.take 1)
      | .repaired => decide (s.count = 0)
    ⟨name :: s.names, s.count + issue.toNat⟩
  else s

def game : Game Passport String where
  paper := company
  start := ⟨["JOE"], 1⟩
  moves := offices.map fun name => (name, name)
  step := step
  promise := fun _ s => decide (s.names.Nodup ∧ s.count ≤ s.names.length)
  wanted := fun _ s => decide (s.count ≤ 1)
  asFiled := by
    intro v
    apply invariant (by decide)
    intro s m h
    simp only [step, decide_eq_true_eq] at *
    split
    · rename_i permitted
      simp only [List.nodup_cons, List.length_cons]
      exact ⟨⟨permitted.2.1, h.1⟩, Nat.add_le_add h.2 (Bool.toNat_le _)⟩
    · exact h
  asRepaired := by
    apply invariant (by decide)
    intro s m h
    simp only [step, decide_eq_true_eq] at *
    split
    · by_cases empty : s.count = 0 <;> simp [empty, h]
    · exact h
  win := fun _ s => s.count == offices.length

end Towels

end Bureau
