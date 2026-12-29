import SQLean.AdvancedParser
import SQLean.AlterObjectContract.Prerequisites

namespace SQLean.Tests.AlterObjectPrerequisites
open Advanced AlterObjectContract Prerequisites

private def base : State :=
  ⟨"postgres","actor",true,["actor"],["public","dest"],["public","dest"],["public","dest"],
    ["public","dest"],["plpgsql"],[],[]⟩

private def f : Object := ⟨.function,20001,"public","f","actor",none,[]⟩
private def p : Object := ⟨.procedure,20002,"public","f","actor",none,["integer"]⟩
private def other : Object := {f with oid := 20003,schema := "dest"}
private def t : Object := ⟨.table,20004,"public","t","actor",none,[]⟩
private def row : Object := ⟨.rowType,20005,"public","t","actor",some 20004,[]⟩
private def arr : Object := ⟨.arrayType,20006,"public","_t","actor",some 20004,[]⟩
private def idx : Object := ⟨.index,20007,"public","i","actor",some 20004,[]⟩
private def trig : Object := ⟨.trigger,20008,"public","log","actor",some 20004,[]⟩
private def mixed : State := {base with objects := [f,p]}
private def full : State := {base with objects := [t,row,arr,idx,trig]}

private def result (s : State) (sql : String) : String := Id.run do
  let .ok (.alterObject cmd) := Advanced.parse sql | return "parse"
  match check (some s) cmd 1024 with
  | .ok r =>
    if r.after.objects.any (·.schema == "dest") then return "moved"
    if !r.after.dependencies.isEmpty then return "edge"
    return "unchanged"
  | .error (.invalid d) => return d.code
  | _ => return "outside"

#guard legal mixed
#guard legal full
#guard result base "ALTER TABLE IF EXISTS t SET SCHEMA missing" == "unchanged"
#guard result base "ALTER TABLE t SET SCHEMA dest" == "postgresql.42P01"
#guard result mixed "ALTER FUNCTION f SET SCHEMA dest" == "moved"
#guard result mixed "ALTER PROCEDURE f SET SCHEMA dest" == "moved"
#guard result mixed "ALTER ROUTINE f SET SCHEMA dest" == "postgresql.42725"
#guard result mixed "ALTER ROUTINE f() SET SCHEMA dest" == "moved"
#guard result mixed "ALTER PROCEDURE f() SET SCHEMA dest" == "postgresql.42809"
#guard result mixed "ALTER FUNCTION f(integer) SET SCHEMA dest" == "postgresql.42809"
#guard result {base with objects := [p]} "ALTER FUNCTION f SET SCHEMA dest" == "postgresql.42883"
#guard result {base with objects := [f,other]} "ALTER FUNCTION f SET SCHEMA dest" == "postgresql.42723"
#guard result mixed "ALTER FUNCTION f DEPENDS ON EXTENSION plpgsql" == "edge"
#guard result mixed "ALTER PROCEDURE f DEPENDS ON EXTENSION missing" == "postgresql.42704"
#guard result base "ALTER TRIGGER log ON t DEPENDS ON EXTENSION plpgsql" == "postgresql.42P01"
#guard result full "ALTER TRIGGER missing ON t DEPENDS ON EXTENSION plpgsql" == "postgresql.42704"
#guard result full "ALTER TRIGGER log ON t DEPENDS ON EXTENSION plpgsql" == "edge"
#guard result full "ALTER TRIGGER log ON i DEPENDS ON EXTENSION plpgsql" == "postgresql.42809"
#guard result full "ALTER TRIGGER log ON t NO DEPENDS ON EXTENSION plpgsql" == "unchanged"
#guard result full "ALTER TABLE i SET SCHEMA dest" == "postgresql.42809"
#guard result full "ALTER TABLE t SET SCHEMA dest" == "moved"
#guard result full "ALTER INDEX i DEPENDS ON EXTENSION plpgsql" == "edge"
#guard compact "{\"tables\":[]}"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"alterObjectState\":{}}"

end SQLean.Tests.AlterObjectPrerequisites
