import Lean

namespace ProvablyHarmless.Postgres

open Lean

private structure Snapshot where
  observed : String
  standby : Bool
  replay : Option String
  rows : List (List String)
  deriving FromJson

private def ident (name : String) : String :=
  "\"" ++ name.replace "\"" "\"\"" ++ "\""

private def readSnapshot (schema table : String) (columns : List String) (count width : Nat) : IO Snapshot := do
  unless (← IO.getEnv "PGSERVICE").any (· != "") do
    throw <| IO.userError "Select a read-only PostgreSQL connection with PGSERVICE."
  if columns.isEmpty || (schema :: table :: columns).any (fun s =>
      s.isEmpty || s.utf8ByteSize > 63 || s.contains '\x00') then
    throw <| IO.userError "Expected PostgreSQL identifiers of 1 to 63 bytes."
  let fields := columns.map fun c => s!"left({ident c}, {width + 1})"
  let sql := s!"BEGIN READ ONLY;
    SET LOCAL search_path = pg_catalog;
    SET LOCAL row_security = off;
    SELECT json_build_object('observed', statement_timestamp(), 'standby', pg_is_in_recovery(),
      'replay', pg_last_xact_replay_timestamp(), 'rows', coalesce(json_agg(cells), '[]'::json))
    FROM (SELECT json_build_array({", ".intercalate fields}) AS cells
          FROM {ident schema}.{ident table} LIMIT {count + 1}) AS snapshot;
    COMMIT;"
  let output ← IO.Process.output { cmd := "psql", args := #["-XqAtw", "-v", "ON_ERROR_STOP=1", "-c", sql] }
  unless output.exitCode == 0 do
    throw <| IO.userError "PostgreSQL read failed. Check that psql is on PATH and the service can read the entire table."
  let .ok snapshot := Json.parse output.stdout >>= fromJson? (α := Snapshot)
    | throw <| IO.userError "Expected a complete PostgreSQL snapshot of non-null text cells."
  return snapshot

def check (schema table : String) (columns : List String) (expected : List (String × List String)) : IO UInt32 := do
  let width := expected.foldl (fun n (_, row) => row.foldl (fun k s => max k s.length) n) 0
  let snapshot ← readSnapshot schema table columns expected.length width
  let source := if snapshot.standby then s!"standby, last replayed transaction: {snapshot.replay.getD "unknown"}" else "primary"
  IO.println s!"Read {schema}.{table} at {snapshot.observed} ({source})."
  if snapshot.rows.length > expected.length then
    IO.eprintln s!"More than {expected.length} rows. Check for extra or duplicate rules."
    return 1
  if snapshot.rows.isPerm (expected.map Prod.snd) then
    IO.println s!"All {expected.length} rows match."
    return 0
  for (loc, row) in expected do
    unless snapshot.rows.contains row do IO.eprintln s!"{loc}: row changed or missing."
  IO.eprintln "The database does not match the written rules."
  return 1

end ProvablyHarmless.Postgres
