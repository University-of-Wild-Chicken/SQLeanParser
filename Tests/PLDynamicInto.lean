import SQLean.PLpgSQL.DynamicInto

namespace SQLean.Tests.PLDynamicInto
open PLpgSQL.DynamicInto

#guard decide (execute? [some (-7), some 3] "SELECT $1 / $2" = some (.rows ⟨1,some (some (-2))⟩))
#guard decide (execute? [none] "SELECT $1" = some (.rows ⟨1,some none⟩))
#guard decide (execute? [] "SELECT 7 WHERE false" = some (.rows ⟨0,some none⟩))
#guard decide (execute? [] "SELECT 7; SELECT $1" = some (.failed ⟨.parameter,"42P02"⟩))
#guard decide (execute? [] "SELECT 1/0; SELECT $1" = some (.failed ⟨.evaluation,"22012"⟩))
#guard decide (execute? [] "SELECT 1/0; SELECT (" = some (.failed ⟨.parse,"42601"⟩))
#guard decide (execute? [] "VALUES (9),(4); SELECT 1" = some (.rows ⟨1,some (some 1)⟩))
#guard decide (execute? [] "VALUES (9),(4)" = some (.rows ⟨2,none⟩))
#guard decide (execute? [] "VALUES (9),(4) ORDER BY 1 DESC LIMIT 1 OFFSET 1" =
  some (.rows ⟨1,some (some 4)⟩))
#guard decide (execute? [] "VALUES (9),(NULL::int) ORDER BY 1 DESC" = some (.rows ⟨2,some none⟩))
#guard (execute? [] "SELECT unknown_function(1)").isNone
#guard decide (execute? [] "SELECT 1/0 WHERE false" = some (.failed ⟨.planning,"22012"⟩))
#guard decide (execute? [] "SELECT 1/0 LIMIT 0" = some (.failed ⟨.planning,"22012"⟩))
#guard decide (execute? [] "SELECT n" = some (.failed ⟨.binding,"42703"⟩))
#guard (execute? [some 1] "SELECT $1/0 WHERE false").isNone
#guard (execute? [] "SELECT 2147483648").isNone
#guard decide (execute? [] "SELECT 1,2" = some (.rows ⟨1,some (some 1)⟩))
#guard decide (execute? [some (-5)] "SELECT $1::text" = some (.rows ⟨1,some (some (-5))⟩))
#guard decide (execute? [none] "SELECT $1::bigint" = some (.rows ⟨1,some none⟩))
#guard (execute? [] "SELECT 1, 1/0").isNone
#guard (execute? [] "SELECT x FROM t").isNone

private def call? (command : String) (strict : Bool := true) (action := "RETURN x;") :
    Option (Option Nat × Finish) := do
  let .ok (.routine r) := Advanced.parse ("CREATE FUNCTION f(q text) RETURNS int LANGUAGE plpgsql AS " ++
    "$$ DECLARE x int := 41; BEGIN EXECUTE q INTO " ++ (if strict then "STRICT " else "") ++
    "x USING 7; RETURN x; EXCEPTION WHEN no_data_found OR too_many_rows THEN " ++ action ++
    " WHEN others THEN RAISE; END $$") | none
  let schema := Lean.Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",Lean.toJson [command])]
  let proof ← certify? r schema.compress
  return (proof.exit.handler,proof.exit.outcome)

#guard decide (call? "SELECT $1" = some (none,.returned (some "7")))
#guard decide (call? "SELECT $1 WHERE false" = some (some 0,.returned (some "41")))
#guard decide (call? "SELECT $1 WHERE false" false = some (none,.returned none))
#guard decide (call? "VALUES (2),(1)" = some (some 0,.returned (some "41")))
#guard decide (call? "VALUES (2),(1)" true "RAISE;" = some (some 0,.rejected "P0003"))
#guard decide (call? "SELECT $2" = some (some 1,.rejected "42P02"))
#guard decide (call? "SELECT (" = some (some 1,.rejected "42601"))
#guard decide (call? "VALUES (2),(1) ORDER BY 1" false = some (none,.returned (some "1")))
#guard (call? "VALUES (2),(1)" false).isNone

private def block? (condition : String) (arm := "others") (schema := "{\"tables\":[]}") :
    Option Finish := do
  let .ok (.doBlock p) := Advanced.parse ("DO $$ DECLARE q text := 'SELECT $1'; x int; BEGIN " ++
    "EXECUTE q INTO STRICT x USING 3; ASSERT " ++ condition ++ "; EXCEPTION WHEN " ++ arm ++
    " THEN NULL; END $$") | none
  return (← inline? p schema).exit.outcome

#guard decide (block? "x = 3" = some .completed)
#guard decide (block? "x = 2" = some (.rejected "P0004"))
#guard decide (block? "x = 2" "assert_failure" = some .completed)
#guard (block? "x = 2" "others" "{\"tables\":[],\"routineInvocationArguments\":[]}").isNone

end SQLean.Tests.PLDynamicInto
