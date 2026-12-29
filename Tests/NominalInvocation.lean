import SQLean.PLpgSQL.NominalInvocation

namespace SQLean.Tests.NominalInvocation
open Advanced PLpgSQL.NominalInvocation
open Lean (Json toJson)

private def domain (name : String) (base : Nat) (checks : List String := []) :=
  Json.mkObj [("schema","public"),("layers",toJson [name]),("baseOid",toJson base),
    ("typmod",toJson (-1 : Int)),("notNull",toJson false),("checks",toJson checks),("default",.null)]

private def env (binding : Json) (args : List Json) :=
  Json.mkObj [("tables",.arr #[]),("plpgsqlLocalBinding",binding),("routineInvocationArguments",toJson args)]

private def run (src : String) (doc : Json) (reason := "routine_signature") : Option Result := do
  let .ok (.routine r) := Advanced.parse src | none
  check? src r doc.compress reason

private def answer (m : Option Result) : Option Json := do
  let r ← m
  match r.outcome with
  | .returned value => return value
  | .failed stage state => return toJson (stage ++ "/" ++ state)

private def target := "CREATE FUNCTION probe(v metric) RETURNS void LANGUAGE plpgsql AS 'BEGIN GET DIAGNOSTICS v = ROW_COUNT; RETURN; END'"
private def metric (checks : List String) (n : Int) :=
  answer (run target (env (domain "metric" 23 checks) [toJson n]))

#guard metric [] 11 == some .null
#guard metric ["VALUE > 0"] 11 == some "get-diagnostics/23514"
#guard (metric ["VALUE > 0"] (-2)).isNone
#guard (run target (env (domain "unrelated" 23) [toJson 11])).isNone
#guard (run target (env (domain "metric" 23) [])).isNone
#guard (run target (env (domain "metric" 23) [toJson 11]) "plpgsql_diagnostic_target").isNone
#guard (run target (Json.mkObj [("tables",.arr #[])])).isNone

private def eqn := "CREATE FUNCTION pair_eq(myint,myint) RETURNS bool AS $$BEGIN IF $1 IS NULL AND $2 IS NULL THEN RETURN true; ELSE RETURN $1::int = $2::int; END IF; END;$$ LANGUAGE plpgsql IMMUTABLE"
private def eqCall (args : List Json) := answer (run eqn (env (domain "myint" 23) args))

#guard eqCall [.null,.null] == some (toJson true)
#guard eqCall [toJson 1,.null] == some .null
#guard eqCall [toJson 1,toJson 1] == some (toJson true)
#guard eqCall [toJson 1,toJson 2] == some (toJson false)
#guard (eqCall [toJson 2147483648,toJson 0]).isNone
#guard (eqCall [toJson 1,toJson true]).isNone
#guard (run eqn (env (domain "myint" 23) [.null,.null] |>.setObjVal! "routineInvocationNulls" (toJson [true,false]))).isNone
#guard (run eqn (env (domain "myint" 23) [.null,.null] |>.setObjVal! "plpgsqlScalarInput" Json.null)).isNone
#guard (run eqn (env (domain "myint" 23) [.null,.null] |>.setObjVal! "tables" (toJson ["t"]))).isNone

private def label := "CREATE FUNCTION paint(hue) RETURNS text AS $$BEGIN RETURN $1::text || '?!'; END$$ LANGUAGE plpgsql"
#guard answer (run label (env (domain "hue" 25) ["blue"])) == some "blue?!"
#guard answer (run label (env (domain "hue" 25) [.null])) == some .null
#guard (run label (env (domain "hue" 23) ["blue"])).isNone

private def adjust := "CREATE FUNCTION shift(x weight) RETURNS weight AS $$DECLARE y weight := 4; BEGIN y := x - 5; RETURN y - 2; END$$ LANGUAGE plpgsql"
private def decrement (x : Option Int) := answer (run adjust (env (domain "weight" 21) [toJson x]))
#guard decrement none == some .null
#guard decrement (some 10) == some (toJson 3)
#guard decrement (some (-32765)) == some "assignment/22003"
#guard decrement (some (-32762)) == some "return/22003"
#guard decrement (some (-32761)) == some (toJson (-32768 : Int))
#guard (decrement (some 32768)).isNone
#guard (run adjust (env (domain "weight" 23) [toJson 4])).isNone

private def inlineCase (n : Nat) : Option Json := do
  let src := "DO $$ DECLARE x local_t; BEGIN x := " ++ toString n ++ "; END $$"
  let .ok (.doBlock block) := Advanced.parse src | none
  let schema := Json.mkObj [("tables",.arr #[]),("plpgsqlLocalBinding",domain "local_t" 21)]
  answer (checkInline? src block schema.compress "plpgsql_local_type")

#guard inlineCase 0 == some .null
#guard inlineCase 32767 == some .null
#guard inlineCase 32768 == some "assignment/22003"

end SQLean.Tests.NominalInvocation
