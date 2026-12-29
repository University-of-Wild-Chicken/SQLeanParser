import SQLean.RoutineContract.PolymorphicViewCalls

namespace SQLean.Tests.PolymorphicViewCalls
open Advanced SelectContract RoutineContract PolymorphicViewCalls
open Lean (Json toJson)

private def definition :=
  "CREATE FUNCTION public.choose(a anyelement, b anyelement DEFAULT NULL, flag bool DEFAULT true) " ++
  "RETURNS anyelement LANGUAGE SQL AS $$ SELECT CASE WHEN $3 THEN $1 ELSE $2 END $$"

private def run (sql : String) : Option String := do
  let .ok (.routine r) := Advanced.parse definition | none
  let table : CatalogTable := {name := "t",schema := some "public",columns := [
    {name := "i",type := ScalarType.int32.dataType,nullable := some false},
    {name := "j",type := ScalarType.int32.dataType},
    {name := "str",type := ScalarType.text.dataType}]}
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson [definition])]
  let doc := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry),("routineNamedCall",toJson sql)]
  let c ← PolymorphicViewCalls.check? .basicV37 [table] r doc sql
  if let some code := c.decision.issue then return code
  let .created cols _ _ _ _ := c.decision | none
  let output := ViewContract.viewColumns c.view.aliases cols
  guard (output.all (·.type.nullable))
  return String.intercalate "," (output.map fun col => col.name ++ "/" ++ UnknownArguments.label col.type.base)

private def query (targets : String) := "CREATE VIEW v AS SELECT " ++ targets ++ " FROM t"

#guard run (query "i,choose(i,j,flag := i>j) AS c3,choose(i,flag:=i<j,b:=j) AS c4") ==
  some "i/integer,c3/integer,c4/integer"
#guard run (query "choose(a=>str),choose(i) as other") == some "choose/text,other/integer"
#guard run (query "choose(j, flag=>false)") == some "choose/integer"
#guard run (query "choose(i, b:=j)") == some "choose/integer"
#guard run (query "choose(i,j), choose(str)") == some "42701"
#guard run (query "choose(i,b=>str)") == some "42883"
#guard run (query "choose(i,flag=>i)") == some "42883"
#guard run (query "choose(i, a=>i)") == some "42883"
#guard run (query "choose(flag=>false, b=>j)") == some "42883"
#guard run (query "choose(a=>i, j)") == some "42601"
#guard run (query "choose(a=>i, a=>i)") == some "42601"
#guard run (query "choose(i,str),choose(a=>i, a=>i)") == some "42883"
#guard run (query "choose(a=>i, a=>i),choose(i,str)") == some "42601"
#guard run (query "choose(i)" ++ " ORDER BY 2") == some "42P10"
#guard run "CREATE VIEW v(a,b) AS SELECT choose(i) FROM t" == some "42601"
#guard run "CREATE VIEW v(a,b) AS SELECT choose(i),choose(j) FROM t" == some "a/integer,b/integer"
#guard run "CREATE VIEW v(a,a) AS SELECT i,choose(j) FROM t" == some "42701"
#guard run "CREATE VIEW v(a) AS SELECT choose(i) AS b FROM t ORDER BY b" == some "a/integer"
#guard run "CREATE VIEW t AS SELECT choose(i) FROM t" == none
#guard run "CREATE TEMP VIEW v AS SELECT choose(i) FROM t" == none
#guard run (query "choose(missing)") == none
#guard run (query "another(i)") == none
#guard run (query "choose(i)" ++ " WHERE false") == none

end SQLean.Tests.PolymorphicViewCalls
