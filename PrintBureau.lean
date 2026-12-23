import Bureau

open Bureau Lean

private def printGame [BEq S] (g : Game S M) (view : Edition → S → Json) : IO Json := do
  let mut editions := #[]
  for (text, v) in g.paper.rules do
    let mut states := #[g.start]
    let mut rows : Array Json := #[]
    let mut violated := false
    let mut solved := false
    while h : rows.size < states.size do
      let s := states[rows.size]
      let mut next := #[]
      for (_, action) in g.moves do
        let t := g.step v s action
        let index := states.idxOf t
        if index == states.size then states := states.push t
        next := next.push index
      let harm := !g.wanted v s
      let won := g.win v s
      violated := violated || harm
      solved := solved || won
      rows := rows.push <| Json.mkObj [("view", view v s), ("next", toJson next),
        ("harm", toJson harm), ("won", toJson won)]
    unless (violated == (v != .repaired)) && (v != .filed || solved) do
      throw <| IO.userError s!"{g.paper.title}: missing counterexample or unexpected violation for {text}"
    editions := editions.push <| Json.mkObj [("text", toJson text), ("rows", toJson rows)]
  return Json.mkObj [("title", toJson g.paper.title), ("promise", toJson g.paper.promise),
    ("wanted", toJson g.paper.wanted), ("moves", toJson (g.moves.map Prod.fst)), ("editions", toJson editions)]

private def games : IO (Array Json) := do
  let pizza ← printGame Pizza.game fun _ s =>
    toJson [s.out.toNat, s.cancelled.toNat, s.pizzas, s.refunds]
  let bank ← printGame Bank.game fun _ s => toJson [s.a, s.b, s.c, Bank.total s]
  let earth ← printGame Permit.game fun v s =>
    toJson [s.mon, s.tue, s.wed, s.thu, s.fri, Permit.complete s, Permit.approved v s]
  let towels ← printGame Towels.game fun _ s =>
    Json.mkObj [("names", toJson s.names.reverse), ("count", toJson s.count)]
  return #[pizza, bank, earth, towels]

def main : IO Unit := do
  let data := Json.mkObj [("lean", toJson Lean.versionString), ("games", toJson (← games)),
    ("license", toJson (← IO.FS.readFile "LICENSE"))]
  let read (name : String) := IO.FS.readFile (System.FilePath.mk "bureau" / name)
  let html := (← read "index.html").replace "{{style}}" (← read "paper.css")
    |>.replace "{{drawings}}" (← read "drawings.svg")
    |>.replace "{{script}}" (← read "play.js")
    |>.replace "{{data}}" (data.compress.replace "<" "\\u003c")
  IO.FS.createDirAll ".lake/bureau"
  IO.FS.writeFile ".lake/bureau/index.html" html
  IO.println "Open .lake/bureau/index.html"
