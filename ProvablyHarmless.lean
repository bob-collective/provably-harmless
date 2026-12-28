import Lean

namespace ProvablyHarmless

open Lean Elab Command

structure Rule where
  loc : String
  state : String
  event : String
  next : String
  action : String
  input : Term

structure Source where
  file : String
  lines : Array String
  pos : Nat := 0
  rules : Array Rule := #[]

abbrev Spec := StateT Source CommandElabM

def failAt (message : String) : Spec α := do
  let s ← get
  throwError "{s.file}:{s.pos + 1}: {message}"

private def peek : Spec String := do
  let s ← get
  return s.lines[s.pos]?.getD ""

private def advance : Spec Unit :=
  modify fun s => { s with pos := s.pos + 1 }

def expectLine (text : String) : Spec Unit := do
  let actual ← peek
  unless actual == text do failAt s!"expected '{text}', found '{actual}'"
  advance

private def spaces : Spec Unit := do
  while (← peek).isEmpty && (← get).pos < (← get).lines.size do advance

def paragraph (text : String) : Spec Unit := do
  expectLine text
  unless (← peek).isEmpty do failAt "expected a blank line between blocks"
  spaces

def heading (title : String) : Spec Unit :=
  paragraph ("## " ++ title)

def markdown (path title : String) (body : Spec Unit) : CommandElabM Unit := do
  let lines := ((← IO.FS.readFile path).crlfToLf.splitOn "\n").toArray
  let read : Spec Unit := do
    paragraph ("# " ++ title)
    body
    spaces
    unless (← get).pos == lines.size do failAt s!"unexpected text: {← peek}"
  discard <| read.run { file := path, lines }

private def block (read : String → Spec (List String × α)) : Spec (Array α) := do
  if (← peek).isEmpty then failAt "expected a nonempty list or table"
  let mut rows := #[]
  let mut seen := #[]
  while !(← peek).isEmpty do
    let (key, value) ← read (← peek)
    if seen.contains key then failAt s!"duplicate item: {" / ".intercalate key}"
    seen := seen.push key
    rows := rows.push value
    advance
  spaces
  return rows

private def resolveIn (column : Option String) (words : List (String × α)) (text : String) : Spec α := do
  match words.filter (·.1 == text) with
  | [(_, meaning)] => return meaning
  | [] =>
    let message := s!"unknown phrase '{text}'"
    match column with
    | none => failAt message
    | some name =>
      let alternatives := ", ".intercalate (words.map fun (phrase, _) => s!"'{phrase}'")
      failAt s!"{name}: {message}; valid alternatives: [{alternatives}]"
  | _ => failAt s!"ambiguous phrase '{text}'"

def resolve (words : List (String × α)) (text : String) : Spec α :=
  resolveIn none words text

def bullets (read : String → Spec α) : Spec (Array α) := do
  block fun line => do
    unless line.startsWith "- " && line.endsWith "." do
      failAt "expected a single bullet ending in a period"
    let text := ((line.drop 2).dropEnd 1).copy
    return ([text.decapitalize], ← read text)

def table (columns : List String) (keySize : Nat) (read : List String → Spec α) :
    Spec (Array α) := do
  let cells (line : String) : Spec (List String) := do
    unless line.startsWith "|" && line.endsWith "|" do failAt "expected a pipe-delimited row"
    let values := (((line.drop 1).dropEnd 1).copy.splitOn "|").map (·.trimAscii.copy)
    unless values.length == columns.length && values.all (· != "") do
      failAt s!"expected {columns.length} nonempty cells"
    return values
  unless (← cells (← peek)) == columns do failAt s!"expected columns: {", ".intercalate columns}"
  advance
  unless (← cells (← peek)).all (fun c => c.length ≥ 3 && c.all (· == '-')) do
    failAt "expected a Markdown separator under every column"
  advance
  block fun line => do
    let values ← cells line
    return (values.take keySize, ← read values)

def emit (cmd : TSyntax `command) : Spec Unit := liftM (elabCommand cmd)

def authorization (title : String) (name : Name) (facts : List (String × Name)) : Spec Ident := do
  heading title
  paragraph "Allow when all of the following hold:"
  let atom := fun text => mkIdent <$> resolve facts text
  let conditions ← bullets fun text => do
    if text.startsWith "Either " then
      let [a, b] := (text.drop 7).copy.splitOn " or " | failAt "expected 'Either A or B.'"
      return ← `($(← atom a) || $(← atom b))
    if text.startsWith "If " then
      let [a, b] := (text.drop 3).copy.splitOn ", " | failAt "expected 'If A, B.'"
      return ← `(!$(← atom a) || $(← atom b))
    return ← `($(← atom text.decapitalize))
  let body ← conditions.foldrM (fun x y => `($x && $y)) (← `(true))
  let args := facts.toArray.map (mkIdent ·.2)
  let id := mkIdent name
  emit (← `(def $id ($args:ident* : Bool) : Bool := $body))
  return id

abbrev Words := List (String × Term)

def transitions (name : Name) (type : Term) (states events actions : Words) : Spec Ident := do
  heading "State transitions"
  let rows ← table ["Current state", "Event", "Next state", "Action"] 2 fun cells => do
    let [s, e, n, a] := cells | failAt "expected a transition"
    let src ← get
    let input ← resolveIn (some "Event") events e
    let rule : Rule := ⟨s!"{src.file}:{src.pos + 1}", s, e, n, a, input⟩
    let output ← if a == "None" then `(none) else `(some $(← resolve actions a))
    let current ← resolveIn (some "Current state") states s
    let next ← resolveIn (some "Next state") states n
    return (rule, #[current, rule.input], ← `(($next, $output)))
  paragraph "All other events leave the state unchanged and perform no action."
  let (rules, branches) := rows.unzip
  modify fun s => { s with rules }
  let (pats, results) := branches.unzip
  let id := mkIdent name
  emit (← `(def $id : $type := fun state event =>
    match state, event with
    $[| $pats,* => $results]*
    | _, _ => (state, none)))
  return id

def shortest (rules : Array Rule) (start : String) (limit : Nat) : Option (List Rule) := Id.run do
  let mut queue := #[(start, limit, ([] : List Rule))]
  let mut i := 0
  while h : i < queue.size do
    let (state, remaining, path) := queue[i]
    i := i + 1
    for row in rules do
      if row.state != state then continue
      let cost := (row.action != "None").toNat
      if cost > remaining then return some (row :: path).reverse
      let next := (row.next, remaining - cost)
      unless queue.any (fun (s, n, _) => s == next.1 && n == next.2) do
        queue := queue.push (next.1, next.2, row :: path)
  return none

structure Witness where
  input : Term
  trace : String

private def refutes (statement : Term) (w : Witness) : CommandElabM Bool := liftTermElabM do
  let .forallE _ type body _ ← Term.elabTermAndSynthesize statement (some (mkSort .zero))
    | throwError "expected a universal guarantee"
  let input ← Term.elabTermAndSynthesize w.input (some type)
  let holds ← Meta.mkDecide (body.instantiate1 input)
  return !(← Meta.reduceEval (α := Bool) holds)

elab "proving " label:str " => " proof:tacticSeq : tactic => do
  try Tactic.withoutRecover (Tactic.evalTactic proof)
  catch err => throwError "{label.getString}\n{err.toMessageData}"
  let goals ← Tactic.getUnsolvedGoals
  unless goals.isEmpty do throwError "{label.getString}\n{goalsToMessageData goals}"

def guarantees (claims : List (String × Name × Term × TSyntax `tactic))
    (examples : List (Name × Option Witness) := []) : Spec Unit := do
  heading "Guarantees"
  let locations ← bullets fun text => do
    discard <| resolve claims text
    let s ← get
    return (text, s!"{s.file}:{s.pos + 1}")
  let byText := locations.toList
  for (text, name, statement, proof) in claims do
    let some loc := byText.lookup text | failAt s!"missing guarantee: {text}."
    if let some w := (examples.lookup name).join then
      if ← liftM (refutes statement w) then
        throwError "{loc}: broken guarantee: {text}.\n{w.trace}"
    let label := quote s!"{loc}: could not prove: {text}."
    emit (← `(theorem $(mkIdent name) : $statement := by proving $label => $proof:tactic))

abbrev Machine (State Event Output : Type) := State → Event → State × Option Output

def run (step : Machine S E O) (start : S) (events : List E) : S × Nat :=
  events.foldl (fun (s, n) e =>
    let (next, output) := step s e
    (next, n + output.isSome.toNat)) (start, 0)

theorem atMostOnce (step : Machine S E O) (spent : S → Bool)
    (bound : ∀ s e, (spent s).toNat + (step s e).2.isSome.toNat ≤ (spent (step s e).1).toNat)
    (start : S) (events : List E) : (run step start events).2 + (spent start).toNat ≤ 1 := by
  refine Nat.le_trans ?_ (Bool.toNat_le (spent (run step start events).1))
  unfold run
  refine List.foldlRecOn (motive := fun p : S × Nat => p.2 + (spent start).toNat ≤ (spent p.1).toNat)
    events _ (by simp) ?_
  intro p h e _
  dsimp
  rw [Nat.add_right_comm]
  exact Nat.le_trans (Nat.add_le_add_right h _) (bound p.1 e)

end ProvablyHarmless
