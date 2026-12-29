import SQLean.PLpgSQL.DomainRegistration

namespace SQLean.Tests.DomainRegistration
open Advanced PLpgSQL.DomainRegistration
open Lean (Json toJson)

private def snapshot (name : String) (oid : Nat) (values : List Json) (checks : List String := []) :=
  let binding := Json.mkObj [("schema","public"),("layers",toJson [name]),("baseOid",toJson oid),
    ("typmod",toJson (-1 : Int)),("notNull",toJson false),("checks",toJson checks),("default",.null)]
  Json.mkObj [("tables",.arr #[]),("plpgsqlLocalBinding",binding),("routineInvocationArguments",toJson values)]

private def register (sql : String) (schema : Json) : Option (List Nat × Nat × String) := do
  let .ok (.routine r) := Advanced.parse sql | none
  let c ← check? schema.compress sql r
  return (c.row.args,c.row.result,c.row.volatility)

private def equality := "CREATE FUNCTION pair_eq(myint,myint) RETURNS bool AS $$BEGIN IF $1 IS NULL AND $2 IS NULL THEN RETURN true; ELSE RETURN $1::int = $2::int; END IF; END;$$ LANGUAGE plpgsql IMMUTABLE"
private def hue := "CREATE FUNCTION shade(hue) RETURNS text AS $$BEGIN RETURN $1::text || '?!'; END$$ LANGUAGE plpgsql"
private def count := "CREATE FUNCTION assess(v metric) RETURNS void LANGUAGE plpgsql AS 'BEGIN GET DIAGNOSTICS v = ROW_COUNT; RETURN; END'"
private def shift := "CREATE FUNCTION shift(x weight) RETURNS weight AS $$DECLARE y weight := 4; BEGIN y := x - 5; RETURN y - 2; END$$ LANGUAGE plpgsql"

#guard register equality (snapshot "myint" 23 [.null,.null]) == some ([17000,17000],16,"i")
#guard register hue (snapshot "hue" 25 ["green"]) == some ([17000],25,"v")
#guard register count (snapshot "metric" 23 [toJson 1]) == some ([17000],2278,"v")
-- A valid call argument can still fail on assignment (23514) or return
-- conversion (22003). Neither is a reason to reject the definition.
#guard register count (snapshot "metric" 23 [toJson 1] ["VALUE > 0"]) == some ([17000],2278,"v")
#guard register shift (snapshot "weight" 21 [toJson (-32762 : Int)]) == some ([17000],17000,"v")

private def input := snapshot "myint" 23 [.null,.null]
#guard (register equality (input.setObjVal! "routineInvocationNulls" (toJson [false,true]))).isNone
#guard (register equality (input.setObjVal! "tables" (toJson ["other"]))).isNone
#guard (register equality (input.setObjVal! "extra" .null)).isNone
#guard (register equality (Json.mkObj [("tables",.arr #[])])).isNone
#guard (register equality (snapshot "myint" 23 [.null])).isNone
#guard (register hue (snapshot "hue" 25 [toJson 1])).isNone
#guard (register hue (snapshot "unrelated" 25 [.null])).isNone
#guard (register count (snapshot "metric" 23 [toJson 0] ["VALUE > 0"])).isNone
#guard (register shift (snapshot "weight" 21 [toJson 32768])).isNone

end SQLean.Tests.DomainRegistration
