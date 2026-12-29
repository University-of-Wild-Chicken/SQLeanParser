import SQLean.PLpgSQL.Checker
import SQLean.PLpgSQL.ForeachEntry

namespace SQLean.Tests.PLForeachEntry
open Advanced PLpgSQL ForeachEntry
open Lean (Json toJson)

private def code (decl : String) : String := Id.run do
  let sql := "DO $$ " ++ decl ++
    " BEGIN FOREACH r IN ARRAY ARRAY[1] LOOP RAISE NOTICE '%',r; END LOOP; END; $$"
  let .ok (.doBlock p) := Advanced.parse sql | return "parse"
  match PLpgSQL.check .basicV37 1024 p with
  | .error (.unsupported d) => return "open/" ++ d.code
  | .error (.invalid d) => return "invalid/" ++ d.code
  | _ => return "other"

#guard code "DECLARE r record;" == "open/plpgsql_foreach_record"
#guard code "" == "invalid/plpgsql_foreach_target"

private def shape (rank : List Nat) (lower : List Int) (cells : List (Option Int)) : Json :=
  Json.mkObj [("dimensions",toJson rank),("lowerBounds",toJson lower),("cells",toJson cells)]

private def matrix := shape [2,2] [0,3] [some 1,none,some 3,some 4]

private def outcome (p : Plan) (input : Json) : String × List String := Id.run do
  let some v := decode? .integer input | return ("open",[])
  let t := run p .integer v
  return (t.error.getD "00000",t.notices)

#guard outcome ⟨.integer,1⟩ .null == ("22004",[])
#guard outcome ⟨.integer,1⟩ (shape [] [] []) == ("2202E",[])
#guard outcome ⟨.integer,1⟩ matrix == ("42804",[])
#guard outcome ⟨.ints,1⟩ matrix == ("00000",["[3:4]={1,NULL}","[3:4]={3,4}"])
#guard outcome ⟨.ints,2⟩ matrix == ("00000",["[0:1][3:4]={{1,NULL},{3,4}}"])
#guard outcome ⟨.record,0⟩ (shape [3] [1] [none,some 4,none]) == ("42804",["<NULL>"])
#guard outcome ⟨.pair,0⟩ (shape [] [] []) == ("00000",[])
#guard outcome ⟨.integer,0⟩ (shape [1] [1] [some 2147483648]) == ("open",[])
#guard outcome ⟨.integer,0⟩ (shape [1] [2147483647] [none]) == ("open",[])
#guard outcome ⟨.integer,0⟩ (shape [2] [1] [none]) == ("open",[])

private def refusal (decl dest : String) (slice : Nat) (handler := "") : List String := Id.run do
  let sql := "CREATE FUNCTION fx(anyarray) RETURNS void AS $$ DECLARE " ++ decl ++
    "; BEGIN FOREACH " ++ dest ++ " SLICE " ++ toString slice ++
    " IN ARRAY $1 LOOP NULL; END LOOP; " ++ handler ++ " END; $$ LANGUAGE plpgsql"
  let .ok (.routine r) := Advanced.parse sql | return ["parse"]
  let some cert := certify r >>= Witness.rejection? | return []
  return cert.witness.plan.possibleErrors

#guard refusal "n int" "n" 1 == ["22004","2202E","42804"]
#guard refusal "n int" "n" 0 == []
#guard refusal "n int[]" "n" 0 == ["22004","42804"]
#guard refusal "n int[]" "n" 6 == []
#guard refusal "n int[]" "n" 7 == ["22004","2202E"]
#guard refusal "x record" "x" 2 == ["22004","2202E","42804"]
#guard refusal "v int; w int" "v,w" 2 == ["22004","2202E","42804"]
#guard refusal "x int" "x" 1 "EXCEPTION WHEN OTHERS THEN RETURN;" == []
#guard refusal "x int := 3" "x" 1 == []
#guard outcome ⟨.ints,0⟩ (shape [] [] []) == ("42804",[])
#guard outcome ⟨.ints,7⟩ matrix == ("2202E",[])
#guard outcome ⟨.record,2⟩ matrix == ("42804",[])

private def pairDescriptor : ArrayInvocation :=
  ⟨16385,16386,16386,16385,"c","public","xy_tuple",16384,
    [⟨16384,1,"x",23,-1,0⟩,⟨16384,2,"y",23,-1,0⟩]⟩

private def compiledRecord (caller : Caller) : String := Id.run do
  let sql := "CREATE FUNCTION foreach_test(anyarray) RETURNS void AS $$ " ++
    "DECLARE r record; BEGIN FOREACH r IN ARRAY $1 LOOP RAISE NOTICE '%', r; END LOOP; END; $$ LANGUAGE plpgsql"
  let .ok (.routine r) := Advanced.parse sql | return "parse"
  let .ok selected := RoutineContract.invocationRoutine r caller.routineInvocationTypes
    (RoutineContract.arrayPolymorphic r) | return "resolution"
  let some ctx := RoutineContract.plContext? selected [] caller | return "unbound"
  let .plpgsql p := selected.body | return "body"
  match PLpgSQL.checkCompiled .basicV37 ctx 1024 ctx.entryLocals p with
  | .error (.unsupported d) => return d.code
  | _ => return "other"

#guard composite pairDescriptor
#guard !(composite {pairDescriptor with elementOid := 23})
#guard compiledRecord {} == "unbound"
#guard compiledRecord {routineInvocationTypes := some [.array .int32]} == "plpgsql_foreach_record"
#guard compiledRecord {arrayInvocation := some pairDescriptor} == "plpgsql_foreach_record"

end SQLean.Tests.PLForeachEntry
