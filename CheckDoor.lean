import Door
import ProvablyHarmless.Postgres

def main : IO UInt32 := do
  try
    ProvablyHarmless.Postgres.check "public" "door_transitions"
      ["current_state", "event", "next_state", "action"] Door.transitionsTable
  catch err =>
    match err with
    | .userError message => IO.eprintln s!"Not checked: {message}"
    | .noFileOrDirectory .. => IO.eprintln "Not checked: install psql and put it on PATH."
    | _ => throw err
    return 2
