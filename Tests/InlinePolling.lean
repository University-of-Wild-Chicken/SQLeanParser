import SQLean.PLpgSQL.InlinePolling

namespace Tests.InlinePolling
open SQLean SQLean.PLpgSQL.InlinePolling
open Lean (Json toJson)

private def sql (start : Nat) : String :=
  "DO $$DECLARE ticks int := " ++ toString start ++ "; BEGIN " ++
  "WHILE (SELECT count(*) FROM pg_stat_activity WHERE pid = 34567) > 0 LOOP " ++
  "ticks := ticks + 1; PERFORM pg_stat_clear_snapshot(); END LOOP; " ++
  "RAISE LOG 'checked %', ticks; END$$;"

private def trace (counts : List Nat) := empty.setObjVal! "plpgsqlBackendCounts" (toJson counts)

private def receipt (text : String) (doc : Json) : Option (Nat × Option Nat × Option String) := do
  let ⟨_,c⟩ ← check? text doc
  let clears ← (c.report.getObjValAs? Nat "clears").toOption
  return (clears,(c.report.getObjValAs? Nat "logged").toOption,c.issue.map (·.code))

#guard (check? (sql 0) empty).isSome
#guard receipt (sql 0) (trace [1,1,0]) == some (2,some 2,none)
#guard receipt (sql limit) (trace [0]) == some (0,some limit,none)
#guard receipt (sql limit) (trace [1,0]) == some (0,none,some "postgresql.22003")
#guard receipt (sql (limit-1)) (trace [1,1,0]) == some (1,none,some "postgresql.22003")
#guard receipt (sql (limit-1)) (trace [1,0]) == some (1,some limit,none)
#guard [[],[1],[0,1],[2,0],[0,0]].all (fun xs => (check? (sql 0) (trace xs)).isNone)
#guard (check? (sql (limit+1)) empty).isNone
#guard (check? ((sql 0).replace "ticks" "pid") empty).isNone
#guard (check? ((sql 0).replace "ticks + 1" "ticks + 2") empty).isNone
#guard (check? ((sql 0).replace "pg_stat_clear_snapshot()" "1") empty).isNone
#guard (check? ((sql 0).replace "pg_stat_activity" "other_activity") empty).isNone
#guard (check? ((sql 0).replace "34567" "0") empty).isNone
#guard (check? ((sql 0).replace "checked %" "checked %%") empty).isNone
#guard (check? (sql 0) (empty.setObjVal! "parameters" (.arr #[]))).isNone

end Tests.InlinePolling
