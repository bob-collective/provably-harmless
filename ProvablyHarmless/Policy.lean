import Lean

/-!
Proves or refutes what a policy promises about a program.

A program is a graph of places. For data, a place holds a value and `(a, b)` means the value in `a`
can end up in `b`. For control, a place is a block of code and `(a, b)` means `b` can run after `a`.
The extractor writes these graphs. Nothing here checks that they describe the program.
-/
namespace ProvablyHarmless.Policy

open Lean Elab Command

/-- Rows of 64 neighbouring places. In row `(base, edges)`, the edge `(offset, target)` leads from
`base + offset % 64` to `target`. -/
abbrev Graph := List (Nat × List (Nat × Nat))

def Edge (g : Graph) (a b : Nat) : Prop :=
  ∃ row ∈ g, ∃ e ∈ row.2, row.1 + e.1 % 64 = a ∧ e.2 = b

inductive Leads (g : Graph) : Nat → Nat → Prop
  | here (a : Nat) : Leads g a a
  | step {a b c : Nat} : Edge g a b → Leads g b c → Leads g a c

/-- Nothing in `sources` ever leads to anything in `sinks`. -/
def Never (g : Graph) (sources sinks : List Nat) : Prop :=
  ∀ a ∈ sources, ∀ b ∈ sinks, ¬ Leads g a b

/-! ### Proving that no path exists

`s` is a set of places, one bit each. If it contains the sources, no edge leaves it and it contains no sink,
then no source leads to a sink. The checks recurse with `rec` because the kernel evaluates them
on graphs with a million edges. -/

def has (s n : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight s n) 1) 1

noncomputable def inside (s base : Nat) (edges : List (Nat × Nat)) : Bool :=
  List.rec true (fun e _ rest =>
    Bool.rec rest (Bool.rec false rest (has s e.2)) (has s (Nat.add base (Nat.mod e.1 64)))) edges

noncomputable def closed (s : Nat) (g : Graph) : Bool :=
  List.rec true (fun row _ rest =>
    Bool.rec (Bool.rec false rest (inside s row.1 row.2)) rest
      (Nat.beq (Nat.mod (Nat.shiftRight s row.1) 18446744073709551616) 0)) g

theorem has_eq (s n : Nat) : has s n = s.testBit n := by
  simp only [has, Nat.testBit, bne]
  change Nat.beq ((s >>> n) &&& 1) 1 = !((1 &&& (s >>> n)) == 0)
  rw [Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (s >>> n) with h | h <;> simp [h] <;> rfl

theorem inside_sound (s base : Nat) (edges : List (Nat × Nat)) (h : inside s base edges = true) :
    ∀ e ∈ edges, s.testBit (base + e.1 % 64) = true → s.testBit e.2 = true := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    change Bool.rec (inside s base es) (Bool.rec false (inside s base es) (has s e.2))
      (has s (base + e.1 % 64)) = true at h
    rw [has_eq, has_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro hs
      rw [hs] at h
      cases ht : s.testBit x.2 with
      | true => rfl
      | false => rw [ht] at h; exact absurd h (by simp)
    · refine ih ?_ x hx
      cases h1 : s.testBit (base + e.1 % 64) with
      | false => rw [h1] at h; exact h
      | true =>
        cases h2 : s.testBit e.2 with
        | true => rw [h1, h2] at h; exact h
        | false => rw [h1, h2] at h; exact absurd h (by simp)

theorem empty_row (s base offset : Nat) (h : (s >>> base) % 18446744073709551616 = 0) :
    s.testBit (base + offset % 64) = false := by
  have low : ((s >>> base) % 2 ^ 64).testBit (offset % 64) = false := by
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl, h]; simp
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at low
  simpa [Nat.mod_lt offset (by decide : 64 > 0)] using low

theorem closed_sound (s : Nat) (g : Graph) (h : closed s g = true) {a b : Nat} (e : Edge g a b)
    (ha : s.testBit a = true) : s.testBit b = true := by
  induction g with
  | nil => obtain ⟨_, hr, _⟩ := e; simp at hr
  | cons row rows ih =>
    change Bool.rec (Bool.rec false (closed s rows) (inside s row.1 row.2)) (closed s rows)
      (Nat.beq ((s >>> row.1) % 18446744073709551616) 0) = true at h
    obtain ⟨r, hr, x, hx, rfl, rfl⟩ := e
    cases empty : Nat.beq ((s >>> row.1) % 18446744073709551616) 0 with
    | true =>
      rw [empty] at h
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [empty_row s r.1 x.1 (Nat.eq_of_beq_eq_true empty)] at ha; simp at ha
      · exact ih h ⟨r, hr, x, hx, rfl, rfl⟩
    | false =>
      rw [empty] at h
      cases row_ok : inside s row.1 row.2 with
      | false => rw [row_ok] at h; exact absurd h (by simp)
      | true =>
        rw [row_ok] at h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact inside_sound s r.1 r.2 row_ok x hx ha
        · exact ih h ⟨r, hr, x, hx, rfl, rfl⟩

/-- No edge leaves the set. -/
def Keeps (s : Nat) (g : Graph) : Prop := ∀ a b, Edge g a b → s.testBit a = true → s.testBit b = true

theorem keeps_of_closed (s : Nat) (g : Graph) (h : closed s g = true) : Keeps s g :=
  fun _ _ e => closed_sound s g h e

theorem keeps_append (s : Nat) (g h : Graph) (kg : Keeps s g) (kh : Keeps s h) : Keeps s (g ++ h) := by
  rintro a b ⟨row, hr, rest⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact kg a b ⟨row, hr, rest⟩
  · exact kh a b ⟨row, hr, rest⟩

theorem never_of_keeps (s : Nat) (g : Graph) (sources sinks : List Nat) (h : Keeps s g)
    (hs : sources.all (has s) = true) (ht : sinks.all (fun n => !has s n) = true) :
    Never g sources sinks := by
  intro a ha b hb path
  have start : s.testBit a = true := has_eq s a ▸ List.all_eq_true.mp hs a ha
  have reached : s.testBit b = true := by
    clear hb ha
    induction path with
    | here => exact start
    | step e _ ih => exact ih (h _ _ e start)
  have missed := List.all_eq_true.mp ht b hb
  rw [has_eq, reached] at missed
  simp at missed

/-! ### Checking a path -/

/-- Picks edges out of a graph in one pass: skip some rows, then take these edges of the next one. -/
def pick (g : Graph) : List (Nat × List Nat) → List (Nat × Nat)
  | [] => []
  | (skip, wanted) :: rest =>
    match g.drop skip with
    | [] => []
    | row :: rows =>
      wanted.filterMap (fun i => row.2[i]?.map fun e => (row.1 + e.1 % 64, e.2)) ++ pick rows rest

theorem pick_sound (wanted : List (Nat × List Nat)) (g : Graph) :
    ∀ e ∈ pick g wanted, Edge g e.1 e.2 := by
  induction wanted generalizing g with
  | nil => simp [pick]
  | cons w rest ih =>
    intro e he
    simp only [pick] at he
    split at he
    · simp at he
    · rename_i row rows hdrop
      have sub : ∀ r ∈ row :: rows, r ∈ g := fun r hr => List.mem_of_mem_drop (hdrop ▸ hr)
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp he
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
        exact ⟨row, sub row (.head _), x, List.mem_of_getElem? hx, rfl, rfl⟩
      · obtain ⟨r, hr, rest⟩ := ih rows e he
        exact ⟨r, sub r (.tail _ hr), rest⟩

/-- The edges of all paths of one claim, arranged for quick access. -/
inductive Tree
  | leaf
  | node (left : Tree) (edge : Nat × Nat) (right : Tree)

def Tree.toList : Tree → List (Nat × Nat)
  | leaf => []
  | node left edge right => left.toList ++ edge :: right.toList

/-- The edge at the end of some turns: `true` is right. -/
def Tree.get : Tree → List Bool → Option (Nat × Nat)
  | leaf, _ => none
  | node _ edge _, [] => some edge
  | node left _ _, false :: turns => left.get turns
  | node _ _ right, true :: turns => right.get turns

theorem Tree.mem_of_get {t : Tree} {turns : List Bool} {e : Nat × Nat} (h : t.get turns = some e) : e ∈ t.toList := by
  induction t generalizing turns with
  | leaf => simp [get] at h
  | node left edge right ihl ihr =>
    match turns with
    | [] => simp only [get, Option.some.injEq] at h; simp [toList, h]
    | false :: _ => exact List.mem_append_left _ (ihl h)
    | true :: _ => exact List.mem_append_right _ (.tail _ (ihr h))

/-- Follows edges given by their positions in a tree. -/
def follow (edges : Tree) (a : Nat) : List (List Bool) → Option Nat
  | [] => some a
  | turns :: rest =>
    match edges.get turns with
    | none => none
    | some e => if e.1 = a then follow edges e.2 rest else none

theorem follow_sound (g : Graph) (edges : Tree) (real : ∀ e ∈ edges.toList, Edge g e.1 e.2)
    (path : List (List Bool)) (a b : Nat) (h : follow edges a path = some b) : Leads g a b := by
  induction path generalizing a with
  | nil => simp only [follow, Option.some.injEq] at h; exact h ▸ .here a
  | cons i rest ih =>
    simp only [follow] at h
    split at h
    · simp at h
    · rename_i e he
      split at h
      · rename_i ha
        exact .step (ha ▸ real e (Tree.mem_of_get he)) (ih _ h)
      · simp at h

theorem not_never (g : Graph) (edges : Tree) (real : ∀ e ∈ edges.toList, Edge g e.1 e.2)
    (sources sinks : List Nat) (path : List (List Bool)) (a b : Nat)
    (ha : sources.contains a = true) (hb : sinks.contains b = true) (h : follow edges a path = some b) :
    ¬ Never g sources sinks := fun never =>
  never a (by simpa using ha) b (by simpa using hb) (follow_sound g edges real path a b h)

/-! ### Conditions

A test `(question, answer, a, b)` is an edge the program takes only when the question has that answer. -/

abbrev Tests := List (Nat × Bool × Nat × Nat)

def answering (tests : Tests) (answers : List Bool) : Graph :=
  tests.filterMap fun t => if answers.getD t.1 false = t.2.1 then some (t.2.2.1, [(0, t.2.2.2)]) else none

/-- The program once every question has an answer. -/
def given (tests : Tests) (steps : Graph) (answers : List Bool) : Graph :=
  answering tests answers ++ steps

theorem never_of_mem {tests : Tests} {steps : Graph} {a b : List Nat} {answers : List Bool} (blocked : List (List Bool))
    (h : ∀ v ∈ blocked, Never (given tests steps v) a b) (m : answers ∈ blocked) :
    Never (given tests steps answers) a b := h _ m

/-! ### Reading graphs and settling claims -/

structure Link where
  target : Nat
  cost : Nat
  row : Nat
  index : Nat

structure Loaded where
  /-- The graph is these parts, one after the other. The kernel checks each on its own, because it
  keeps everything it computes until a check ends. -/
  parts : List Name
  size : Nat
  next : Std.HashMap Nat (Array Link)

initialize loaded : IO.Ref (NameMap Loaded) ← IO.mkRef {}

/-- Sets already shown to be closed. Claims about the same data share the expensive part. -/
initialize kept : IO.Ref (Std.HashMap (Name × Nat) (Name × Name)) ← IO.mkRef {}

private def nat (n : Nat) : Expr := mkRawNatLit n
private def natType : Expr := mkConst ``Nat
private def pairType (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
private def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
private def list (type : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x rest => mkApp3 (mkConst ``List.cons [0]) type x rest) (mkApp (mkConst ``List.nil [0]) type)
private def nats (xs : Array Nat) : Expr := list natType (xs.map nat)
private def bool (b : Bool) : Expr := mkConst (if b then ``true else ``false)
private def edgeType : Expr := pairType natType natType
private def edgesType : Expr := mkApp (mkConst ``List [0]) edgeType

private def addTheorem (name : Name) (type value : Expr) : CommandElabM Unit := do
  match (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none with
  | .ok env => setEnv env
  | .error e => throwError "{name}: the kernel rejected the proof\n{e.toMessageData {}}"

/-- `#graph flows from "flows.txt"` reads a graph. Each line is a row: `base (offset target cost)*`. -/
elab "#graph " name:ident " from " path:str : command => do
  let mut rows := #[]
  let mut next : Std.HashMap Nat (Array Link) := {}
  let mut size := 0
  for line in ← IO.FS.lines path.getString do
    let numbers := (line.splitOn " ").toArray.map String.toNat!
    let base := numbers[0]!
    let mut edges := #[]
    for i in [0:(numbers.size - 1) / 3] do
      let (offset, target, cost) := (numbers[3 * i + 1]!, numbers[3 * i + 2]!, numbers[3 * i + 3]!)
      let source := base + offset % 64
      size := max size (max source target + 1)
      next := next.alter source fun links => some ((links.getD #[]).push ⟨target, cost, rows.size, i⟩)
      edges := edges.push (pair natType natType (nat offset) (nat target))
    rows := rows.push (pair natType edgesType (nat base) (list edgeType edges))
  let id := (← getCurrNamespace) ++ name.getId
  let define (n : Name) (value : Expr) (height : UInt32) : CommandElabM Unit := do
    let decl := .defnDecl
      { name := n, levelParams := [], type := mkConst ``Graph, value, hints := .regular height, safety := .safe }
    match (← getEnv).addDeclCore 0 0 decl none with
    | .ok env => setEnv env
    | .error e => throwError e.toMessageData {}
  let mut parts := []
  for i in [0:rows.size / 64 + 1] do
    let part := id ++ .mkSimple s!"part{i + 1}"
    define part (list (pairType natType edgesType) (rows.extract (64 * i) (64 * (i + 1)))) 0
    setReducibilityStatus part .irreducible
    parts := part :: parts
  let append (part : Name) (rest : Expr) : Expr :=
    mkApp3 (mkConst ``List.append [0]) (pairType natType edgesType) (mkConst part) rest
  define id (parts.tail.foldl (fun rest part => append part rest) (mkConst parts.head!)) 1
  parts := parts.reverse
  -- Only the kernel should ever look inside.
  setReducibilityStatus id .irreducible
  loaded.modify (·.insert id { parts, size, next })

private structure Search where
  /-- Reached places, as bits. -/
  reached : Nat
  /-- The cheapest path to each sink, cheapest first: its cost, the source, then each edge as
  (row, index, target). -/
  paths : List (Nat × Nat × List (Nat × Nat × Nat))

private def Search.path (s : Search) : Option (Nat × List (Nat × Nat × Nat)) := s.paths.head?.map (·.2)

private def search (size : Nat) (next : Nat → Array Link) (sources sinks : Array Nat) : Search := Id.run do
  let mut best : Array (Option (Nat × Nat × Link)) := .replicate size none
  let mut visited : ByteArray := ByteArray.mk (Array.replicate size 0)
  let mut buckets : Array (Array Nat) := #[sources]
  for source in sources do best := best.set! source (some (0, source, ⟨source, 0, 0, 0⟩))
  let mut distance := 0
  while distance < buckets.size do
    let mut i := 0
    while i < buckets[distance]!.size do
      let place := buckets[distance]![i]!
      i := i + 1
      if visited.get! place == 1 then continue
      visited := visited.set! place 1
      for link in next place do
        let total := distance + 1 + link.cost
        if (best[link.target]!).all (fun known => total < known.1) then
          best := best.set! link.target (some (total, place, link))
          while buckets.size ≤ total do buckets := buckets.push #[]
          buckets := buckets.modify total (·.push link.target)
    distance := distance + 1
  let mut reached := 0
  let mut word := 0
  -- Assemble the bits in words so that large sets stay cheap.
  for back in [0:size] do
    let place := size - 1 - back
    word := word * 2 + (visited.get! place).toNat
    if place % 4096 == 0 then
      reached := reached <<< (min 4096 (size - place)) ||| word
      word := 0
  let hit := (sinks.filterMap fun sink => best[sink]!.map fun (cost, _) => (cost, sink)).qsort (·.1 < ·.1)
  let paths := hit.toList.map fun (cost, sink) => Id.run do
    let mut place := sink
    let mut path := []
    while (best[place]!).any (fun (cost, _) => cost != 0) do
      let some (_, before, link) := best[place]! | break
      path := (link.row, link.index, place) :: path
      place := before
    return (cost, place, path)
  return { reached, paths }

private def refl (value : Expr) (type : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type value

/-- A name for the set and a proof that a graph keeps it. -/
private def keep (name : Name) (reached : Nat) : CommandElabM (Name × Name) := do
  if let some known := (← kept.get)[(name, reached)]? then return known
  let n := (← kept.get).size + 1
  let set := name ++ .mkSimple s!"set{n}"
  let proof := name ++ .mkSimple s!"keeps{n}"
  let decl := .defnDecl
    { name := set, levelParams := [], type := natType, value := nat reached, hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 0 0 decl none with
  | .ok env => setEnv env
  | .error e => throwError e.toMessageData {}
  let some known := (← loaded.get).find? name | throwError "unknown graph {name}"
  -- The parts do not depend on each other, so the kernel can check them side by side.
  let env ← getEnv
  let checks := known.parts.reverse.map fun part =>
    let n := proof ++ part.componentsRev.head!
    let type := mkApp2 (mkConst ``Keeps) (mkConst set) (mkConst part)
    let value := mkApp3 (mkConst ``keeps_of_closed) (mkConst set) (mkConst part) (refl (bool true) (mkConst ``Bool))
    let decl := Declaration.thmDecl { name := n, levelParams := [], type, value }
    (part, n, decl, Task.spawn fun _ => (env.addDeclCore 0 0 decl none).map fun _ => ())
  let mut whole : Option (Expr × Expr) := none
  for (part, n, decl, check) in checks do
    if let .error e := check.get then throwError "{n}: the kernel rejected the proof\n{e.toMessageData {}}"
    match (← getEnv).addDeclCore 0 0 decl none (doCheck := false) with
    | .ok env => setEnv env
    | .error e => throwError e.toMessageData {}
    let graph := mkConst part
    whole := some <| match whole with
      | none => (graph, mkConst n)
      | some (rest, keeps) =>
        (mkApp3 (mkConst ``List.append [0]) (pairType natType edgesType) graph rest,
          mkApp5 (mkConst ``keeps_append) (mkConst set) graph rest (mkConst n) keeps)
  let some (_, value) := whole | throwError "empty graph {name}"
  addTheorem proof (mkApp2 (mkConst ``Keeps) (mkConst set) (mkConst name)) value
  kept.modify (·.insert (name, reached) (set, proof))
  return (set, proof)

private def neverProof (set graph sources sinks keeps : Expr) : Expr :=
  mkAppN (mkConst ``never_of_keeps)
    #[set, graph, sources, sinks, keeps, refl (bool true) (mkConst ``Bool), refl (bool true) (mkConst ``Bool)]

/-- Arranges edges in a tree and notes the way to each. -/
private partial def arrange (edges : Array (Nat × Nat × Nat × Nat)) (low high : Nat) (turns : List Bool) :
    StateM (Std.HashMap (Nat × Nat) (List Bool)) Expr := do
  if low ≥ high then return mkConst ``Tree.leaf
  let middle := (low + high) / 2
  let (r, i, a, b) := edges[middle]!
  modify (·.insert (r, i) turns.reverse)
  let left ← arrange edges low middle (false :: turns)
  let right ← arrange edges (middle + 1) high (true :: turns)
  return mkApp3 (mkConst ``Tree.node) left (pair natType natType (nat a) (nat b)) right

/-- The edges of some paths, and a proof that the graph has them. -/
private structure Picked where
  tree : Name
  proof : Name
  turns : Std.HashMap (Nat × Nat) (List Bool)

private def pickEdges (name : Name) (graph : Expr) (paths : List (Nat × List (Nat × Nat × Nat))) :
    CommandElabM Picked := do
  let mut found : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for (start, path) in paths do
    let mut place := start
    for (row, index, target) in path do
      found := found.insert (row, index) (place, target)
      place := target
  let edges := (found.toArray.map fun ((r, i), (a, b)) => (r, i, a, b)).qsort fun x y =>
    x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)
  let mut wanted : Array (Nat × Array Nat) := #[]
  let mut last := none
  for (r, i, _) in edges do
    if last == some r then wanted := wanted.modify (wanted.size - 1) fun (n, is) => (n, is.push i)
    else wanted := wanted.push (match last with | none => r | some l => r - l - 1, #[i])
    last := some r
  let nats' := mkApp (mkConst ``List [0]) natType
  let positions := list (pairType natType nats') (wanted.map fun (n, is) => pair natType nats' (nat n) (nats is))
  let value := list edgeType (edges.map fun (_, _, a, b) => pair natType natType (nat a) (nat b))
  let picked := mkApp2 (mkConst ``pick) graph positions
  let edge := mkConst ``Edge
  let claim (l : Expr) := .forallE `e edgeType (.forallE `h
    (mkApp5 (mkConst ``Membership.mem [0, 0]) edgeType edgesType (mkApp (mkConst ``List.instMembership [0]) edgeType) (l.liftLooseBVars 0 1) (.bvar 0))
    (mkApp3 edge graph (mkApp3 (mkConst ``Prod.fst [0, 0]) natType natType (.bvar 1))
      (mkApp3 (mkConst ``Prod.snd [0, 0]) natType natType (.bvar 1))) .default) .default
  let (tree, turns) := arrange edges 0 edges.size [] |>.run {}
  let treeName := name ++ `tree
  let decl := .defnDecl
    { name := treeName, levelParams := [], type := mkConst ``Tree, value := tree, hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 0 0 decl none with
  | .ok env => setEnv env
  | .error e => throwError e.toMessageData {}
  let inOrder := mkApp (mkConst ``Tree.toList) (mkConst treeName)
  let motive := .lam `l edgesType (claim (.bvar 0)) .default
  -- The kernel evaluates both sides to the same list.
  let same (l : Expr) := mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) edgesType l value) (refl value edgesType)
  let listed := mkApp6 (mkConst ``Eq.subst [1]) edgesType motive picked value (same picked)
    (mkApp2 (mkConst ``pick_sound) positions graph)
  let back := mkApp4 (mkConst ``Eq.symm [1]) edgesType inOrder value (same inOrder)
  addTheorem name (claim inOrder) (mkApp6 (mkConst ``Eq.subst [1]) edgesType motive value inOrder back listed)
  return { tree := treeName, proof := name, turns }

private def brokenProof (edges : Picked) (graph sources sinks : Expr)
    (start : Nat) (path : List (Nat × Nat × Nat)) : Expr :=
  let last := (path.getLast?.map (·.2.2)).getD start
  let bools := mkApp (mkConst ``List [0]) (mkConst ``Bool)
  let steps := path.toArray.map fun (r, i, _) =>
    list (mkConst ``Bool) ((edges.turns.getD (r, i) []).toArray.map bool)
  mkAppN (mkConst ``not_never)
    #[graph, mkConst edges.tree, mkConst edges.proof, sources, sinks, list bools steps,
      nat start, nat last, refl (bool true) (mkConst ``Bool), refl (bool true) (mkConst ``Bool),
      refl (mkApp2 (mkConst ``Option.some [0]) natType (nat last)) (mkApp (mkConst ``Option [0]) natType)]

private def report (id : TSyntax `ident) (verdict : String) (more : List (String × Json) := []) : CommandElabM Unit := do
  IO.println (Json.mkObj ([("claim", toJson id.getId.toString), ("verdict", toJson verdict)] ++ more)).compress

private def places (path : Nat × List (Nat × Nat × Nat)) : Json :=
  toJson (path.1 :: path.2.map (·.2.2))

private def numbers (xs : TSyntaxArray `num) : Array Nat := xs.map (·.getNat)

/-- `#never c1 : flows from 1, 2 to 3` proves `Never flows [1, 2] [3]` or its negation. -/
elab doc:(docComment)? "#never " id:ident " : " g:ident " from " sources:num,* " to " sinks:num,* : command => do
  discard <| pure doc
  let name := (← getCurrNamespace) ++ g.getId
  let some known := (← loaded.get).find? name | throwErrorAt g "unknown graph"
  let (sources, sinks) := (numbers sources.getElems, numbers sinks.getElems)
  let found := search known.size (fun place => known.next.getD place #[]) sources sinks
  let (a, b) := (nats sources, nats sinks)
  let claim := mkApp3 (mkConst ``Never) (mkConst name) a b
  let theoremName := (← getCurrNamespace) ++ id.getId
  match found.path with
  | none =>
    let (set, proof) ← keep name found.reached
    addTheorem theoremName claim (neverProof (mkConst set) (mkConst name) a b (mkConst proof))
    report id "proved"
  | some path =>
    -- Every sink that is about as easy to reach as the first, and a few beyond.
    let cheapest := (found.paths.head?.map (·.1)).getD 0
    let shown := (found.paths.take 100).zipIdx.filterMap fun (p, i) =>
      if i < 12 || p.1 ≤ 2 * cheapest + 24 then some p else none
    let reachedSinks : List Nat := found.paths.map fun p => (p.2.2.getLast?.map (·.2.2)).getD p.2.1
    let edgesName := theoremName ++ `edges
    let edges ← pickEdges edgesName (mkConst name) (shown.map (·.2))
    addTheorem theoremName (mkNot claim) (brokenProof edges (mkConst name) a b path.1 path.2)
    for ((_, start, path), i) in shown.zipIdx do
      let some (_, _, sink) := path.getLast? | continue
      let b := nats #[sink]
      addTheorem (theoremName ++ .mkSimple s!"sink{i + 1}") (mkNot (mkApp3 (mkConst ``Never) (mkConst name) a b))
        (brokenProof edges (mkConst name) a b start path)
    report id "refuted" [("sinks", toJson reachedSinks), ("paths", toJson (shown.map fun (cost, path) =>
      Json.mkObj [("cost", toJson cost), ("places", places path)]))]

declare_syntax_cat test
syntax "(" num ", " (&"true" <|> &"false") ", " num ", " num ")" : test

/-- Settles a rule about when an action can happen.

`#rule c2 : steps from 1 to 9 with (0, true, 4, 5), ... over (age : 0, 72, 73) asking (age ≤ 72), ...
allowing (age < 72)` numbers the questions from 0. The values after each input are candidates for
counterexamples. It settles two claims: the action never happens unless the rule allows it, and the
program never refuses what the rule allows. The second can only be refuted, because the graph says
what can happen, not what must. -/
elab doc:(docComment)? "#rule " id:ident " : " g:ident " from " entry:num " to " sinks:num,* " with " tests:test,*
    " over " inputs:(("(" ident " : " num,* ")"))* " asking " asks:term,* " allowing " permitted:term : command => do
  discard <| pure doc
  let ns ← getCurrNamespace
  let name := ns ++ g.getId
  let some known := (← loaded.get).find? name | throwErrorAt g "unknown graph"
  let tests ← tests.getElems.mapM fun t => match t with
    | `(test| ($q:num, true, $a:num, $b:num)) => pure (q.getNat, true, a.getNat, b.getNat)
    | `(test| ($q:num, false, $a:num, $b:num)) => pure (q.getNat, false, a.getNat, b.getNat)
    | _ => throwUnsupportedSyntax
  let vars : Array (TSyntax `ident) := inputs.map fun s => ⟨s.raw[1]⟩
  let values : Array (List Nat) := inputs.map fun s =>
    s.raw[3].getSepArgs.toList.map fun v => (⟨v⟩ : TSyntax `num).getNat
  let asks := asks.getElems
  let vectors := asks.foldl (fun vs _ => vs.flatMap fun v => [v ++ [true], v ++ [false]]) [([] : List Bool)]
  let testName := ns ++ id.getId ++ `tests
  let testValue ← tests.mapM fun (q, answer, a, b) =>
    `(($(quote q), $(quote answer), $(quote a), $(quote b)))
  elabCommand (← `(def $(mkIdent (id.getId ++ `tests)) : Tests := [$testValue,*]))
  let sinks := numbers sinks.getElems
  let (a, b) := (nats #[entry.getNat], nats sinks)
  let graphOf (v : List Bool) : Expr := mkApp3 (mkConst ``given) (mkConst testName) (mkConst name)
    (list (mkConst ``Bool) (v.toArray.map bool))
  -- Edges added by the tests come first, one row each.
  let searchOf (v : List Bool) : Search :=
    let extra := tests.filter fun (q, answer, _) => v.getD q false == answer
    let next := fun place => (extra.zipIdx.filterMap fun ((_, _, a, b), i) =>
      if a == place then some ⟨b, 0, i, 0⟩ else none) ++
      (known.next.getD place #[]).map fun link => { link with row := link.row + extra.size }
    search (tests.foldl (fun n (_, _, a, b) => max n (max a b + 1)) (sinks.foldl (max · <| · + 1) known.size)) next
      #[entry.getNat] sinks
  let outcomes := vectors.map fun v => (v, searchOf v)
  let blocked := outcomes.filter (·.2.path.isNone)
  -- "It never happens without approval" is true but worthless if it never happens at all.
  if blocked.length == outcomes.length then
    report id "unreachable"
    return
  -- Look for a counterexample among the candidate inputs.
  let binders := vars.map fun v => (v : TSyntax `ident)
  let mut evaluate ← `((([$[(decide $asks : Bool)],*], (decide $permitted : Bool)) : List Bool × Bool))
  for (x, i) in binders.zipIdx do evaluate ← `(let $x:ident : Nat := $(mkIdent `xs).getD $(quote i) 0; $evaluate)
  let answer ← liftTermElabM do
    let nats := mkApp (mkConst ``List [0]) natType
    let answers := pairType (mkApp (mkConst ``List [0]) (mkConst ``Bool)) (mkConst ``Bool)
    unsafe Term.evalTerm (List Nat → List Bool × Bool) (.forallE `xs nats answers .default) (← `(fun $(mkIdent `xs) => $evaluate))
  let mut points : List (List Nat) := [[]]
  for vs in values do points := points.flatMap fun p => vs.map fun v => p ++ [v]
  let table := points.map answer
  let found := points.zip table
  let result (v : List Bool) := (outcomes.find? (·.1 == v)).map (·.2)
  let point (p : List Nat) := Json.mkObj ((vars.toList.zip p).map fun (v, n) => (v.getId.toString (escape := false), toJson n))
  let exist (body : Term) : CommandElabM Term :=
    binders.foldrM (fun x body => `(∃ $x:ident : Nat, $body)) body
  let witness (p : List Nat) (proof : Term) : CommandElabM Term := do
    let args := p.toArray.map fun n => (quote n : Term)
    `(⟨$args,*, by decide, $proof⟩)
  let answersTerm ← `([$[(decide $asks : Bool)],*])
  let testId := mkIdent (id.getId ++ `tests)
  let sourceTerm ← `([$entry])
  let sinkTerm ← `([$[$(sinks.map quote)],*])
  for (v, s) in blocked do
    let n := mkIdent (id.getId ++ .mkSimple s!"blocked{v.foldl (fun n b => 2 * n + b.toNat) 1}")
    let graph := graphOf v
    let (set, proof) ← keep name s.reached
    let (set, proof) := (mkConst set, mkConst proof)
    let answered := mkApp2 (mkConst ``answering) (mkConst testName) (list (mkConst ``Bool) (v.toArray.map bool))
    let keeps := mkApp5 (mkConst ``keeps_append) set answered (mkConst name)
      (mkApp3 (mkConst ``keeps_of_closed) set answered (refl (bool true) (mkConst ``Bool))) proof
    addTheorem (ns ++ n.getId) (mkApp3 (mkConst ``Never) graph a b) (neverProof set graph a b keeps)
  let distinct (points : List (List Nat × List Bool × Bool)) : List (List Nat × List Bool) :=
    points.foldl (init := []) fun known (p, v, _) => if known.any (·.2 == v) then known else known ++ [(p, v)]
  -- The action happens although the rule forbids it. One example for each way the code can answer.
  let forbidden := distinct (found.filter fun (_, v, ok) => !ok && (result v).any (·.path.isSome))
  for ((p, v), i) in forbidden.zipIdx do
    let some path := (result v).bind (·.path) | unreachable!
    let n := mkIdent (id.getId ++ .mkSimple s!"path{i + 1}")
    let graph := graphOf v
    let edges ← pickEdges (ns ++ n.getId ++ `edges) graph [path]
    addTheorem (ns ++ n.getId) (mkNot (mkApp3 (mkConst ``Never) graph a b)) (brokenProof edges graph a b path.1 path.2)
    elabCommand (← `(theorem $(mkIdent (id.getId ++ .mkSimple s!"onlyIf{i + 1}")) :
      $(← exist (← `(¬ $permitted ∧ ¬ Never (given $testId $g $answersTerm) $sourceTerm $sinkTerm))) :=
        $(← witness p n)))
  match forbidden with
  | (_, v) :: _ =>
    let path := (((result v).bind (·.path)).map places).getD .null
    report (mkIdent (id.getId ++ `onlyIf)) "refuted" [("cases", toJson (forbidden.map fun (p, _) => point p)), ("path", path)]
  | [] =>
    let blockedNames := blocked.toArray.map fun (v, _) =>
      mkIdent (id.getId ++ .mkSimple s!"blocked{v.foldl (fun n b => 2 * n + b.toNat) 1}")
    let lists := blocked.toArray.map fun (v, _) => (quote v : Term)
    let mut all : Term ← `(fun _ h => absurd h List.not_mem_nil)
    for n in blockedNames.reverse do all ← `(List.forall_mem_cons.mpr ⟨$n, $all⟩)
    let mut split ← `(tactic| (first | (simp_all; done) | (exfalso; omega) | (simp_all; omega)))
    for ask in asks.reverse do split ← `(tactic| (by_cases _h : $ask <;> $split:tactic))
    let mut statement ← `(¬ $permitted → Never (given $testId $g $answersTerm) $sourceTerm $sinkTerm)
    for x in binders.reverse do statement ← `(∀ $x:ident : Nat, $statement)
    let before ← getEnv
    let messages := (← get).messages
    modify ({ · with messages := {} })
    elabCommand (← `(theorem $(mkIdent (id.getId ++ `onlyIf)) : $statement := by
        intro $(binders)* notAllowed
        refine never_of_mem [$lists,*] $all ?_
        $split:tactic))
    if (← get).messages.hasErrors then
      let why := (← get).messages.toList.filter (·.severity matches .error)
      let why ← why.mapM fun m => m.data.toString
      setEnv before
      report (mkIdent (id.getId ++ `onlyIf)) "open" [("why", toJson why)]
    else report (mkIdent (id.getId ++ `onlyIf)) "proved"
    modify ({ · with messages })
  -- The rule allows the action, yet the program cannot get there.
  let refused := distinct (found.filter fun (_, v, ok) => ok && (result v).any (·.path.isNone))
  for ((p, v), i) in refused.zipIdx do
    let n := mkIdent (id.getId ++ .mkSimple s!"blocked{v.foldl (fun n b => 2 * n + b.toNat) 1}")
    elabCommand (← `(theorem $(mkIdent (id.getId ++ .mkSimple s!"always{i + 1}")) :
      $(← exist (← `($permitted ∧ Never (given $testId $g $answersTerm) $sourceTerm $sinkTerm))) :=
        $(← witness p n)))
  report (mkIdent (id.getId ++ `always)) (if refused.isEmpty then "open" else "refuted")
    [("cases", toJson (refused.map fun (p, _) => point p))]

/-- `#covers c3 : ["US", "CA"] in ["CA", "US", "GB"]` proves that a list has every item a policy names. -/
elab doc:(docComment)? "#covers " id:ident " : " promised:term " in " actual:term : command => do
  discard <| pure doc
  let missing ← liftTermElabM do
    unsafe Term.evalTerm (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
      (← `(List.filter (fun x => !List.contains ($actual : List String) x) ($promised : List String)))
  if missing.isEmpty then
    elabCommand (← `(theorem $id : ∀ x ∈ ($promised : List String), x ∈ ($actual : List String) := by decide))
    report id "proved"
  else
    elabCommand (← `(theorem $id : ∃ x ∈ ($promised : List String), x ∉ ($actual : List String) :=
      ⟨$(quote missing.head!), by decide, by decide⟩))
    report id "refuted" [("missing", toJson missing)]

end ProvablyHarmless.Policy
