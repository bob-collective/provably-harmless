import Door

private def visit (who : String) (signed := true) (staff := false) (escorted := false) :
    Except String (String × Door.Event) :=
  .ok (who, Door.present (Door.mayEnter signed staff escorted))

private def move : String → Except String (String × Door.Event)
  | "escorted" => visit "Escorted visitor" (escorted := true)
  | "staff" => visit "Staff member" (staff := true)
  | "alone" => visit "Unescorted visitor"
  | "unsigned" => visit "Staff member with an unsigned pass" (staff := true) (signed := false)
  | "revoke" => .ok ("Revoke request", .revoke)
  | other => .error s!"Unknown move '{other}'."

private def label : Door.Pass → String
  | .valid => "Valid"
  | .spent => "Spent"
  | .revoked => "Revoked"

def main (args : List String) : IO UInt32 := do
  let usage := "Usage: lake exe play <escorted | staff | alone | unsigned | revoke> ..."
  if args.isEmpty then
    IO.println usage
    return 0
  match args.mapM move with
  | .error message =>
    IO.eprintln s!"{message}\n{usage}"
    return 2
  | .ok moves =>
    let mut pass := Door.Pass.valid
    for (who, event) in moves do
      let (next, action) := Door.step pass event
      let outcome := if action.isSome then "opens" else "stays closed"
      IO.println s!"{who}: door {outcome} ({label pass} → {label next})"
      pass := next
    return 0
