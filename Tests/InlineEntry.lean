import SQLean.PLpgSQL.InlineEntry

namespace Tests.InlineEntry
open SQLean SQLean.Advanced SQLean.PLpgSQL.InlineEntry

private def outcome (sql : String) : Option (Option String × Option Nat × Option String) := do
  match h : Advanced.parse sql with
  | .ok (.doBlock _) =>
    let c ← certify? h
    let r := c.call.result
    return (r.state,r.failedWrite,r.value)
  | _ => none

private def both (sql : String) (expected : Option String × Option Nat × Option String) : Bool :=
  match Advanced.parse sql with
  | .ok s => outcome sql == some expected && outcome (Advanced.renderPostgres s) == some expected
  | _ => false

private def block (decl body : String) := "DO $$ DECLARE " ++ decl ++ "; BEGIN " ++ body ++ "; END $$;"
#guard both (block "x custom_counter" "x := 8") (none,none,none)
#guard both (block "x custom_counter := 0" "x := 8") (some "23514",some 1,none)
#guard both (block "x custom_series := array[2]" "x := 0 || x") (some "23514",some 2,none)
#guard both (block "x custom_series" "x := array[4]; x := x || 0") (none,none,none)
#guard both (block "r custom_row" "SELECT 1, 2 INTO r") (none,none,none)
#guard both (block "r custom_row" "SELECT 1 INTO r; RAISE NOTICE 'later'; SELECT 1,2 INTO r")
  (some "42804",some 1,none)
#guard both (block "r custom_row" "SELECT 1,2 INTO r; RAISE NOTICE 'ok'; SELECT 3 INTO r")
  (some "42804",some 2,none)
#guard both (block "v hstore" "v['k'] := 'λ'; RAISE NOTICE '%, %', v, v['k']") (none,none,some "λ")

-- No transfer from a distinct handler, variable, read key or namespace.
#guard (outcome (block "v kv_type" "v['k'] := 'λ'; RAISE NOTICE '%, %', v, v['k']")).isNone
#guard (outcome (block "v hstore" "v['k'] := 'λ'; RAISE NOTICE '%, %', v, v['j']")).isNone
#guard (outcome (block "x my_counter" "y := 8")).isNone
#guard (outcome (block "x other.my_counter" "x := 1")).isNone
#guard (outcome (block "x int" "x := 1")).isNone
#guard (outcome (block "x _taken" "x := 1")).isNone
#guard (outcome (block "x my_counter" "x := 2147483648")).isNone
#guard (outcome (block "x is_positive" "x := 1")).isNone
#guard (outcome (block "x pg_local" "x := 1")).isNone

end Tests.InlineEntry
