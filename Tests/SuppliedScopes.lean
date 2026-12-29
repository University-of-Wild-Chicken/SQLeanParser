import SQLean.SuppliedScopes
import SQLean.AdvancedParser

namespace SQLean.Tests.SuppliedScopes
open Advanced SQLean.SuppliedScopes

private def typed (schema sql : String) : Option (List (Name × SelectContract.ScalarType × Bool)) := do
  let q ← (parseQuery sql).toOption
  let cert ← check? schema (.query q)
  let .projected columns := cert.result | none
  return columns.map fun col => (col.name,col.type.base,col.type.nullable)

private def empty := "{\"tables\":[]}"
private def supplied := "{\"tables\":[{\"name\":\"ss\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"
private def nested := "SELECT q.x FROM (VALUES(1)) a(b), LATERAL (SELECT x FROM ss WHERE ss.x=a.b) q"

#guard typed empty nested == none
#guard typed supplied nested == some [("x",.int32,false)]
#guard typed supplied "SELECT q.n FROM ss v, LATERAL (SELECT (SELECT v.x) n) q" ==
  some [("n",.int32,true)]
#guard typed supplied "SELECT q.y FROM ss v LEFT JOIN LATERAL (SELECT v.x+1 y) q ON TRUE" ==
  some [("y",.int32,true)]
#guard typed empty "WITH x(c) AS (SELECT ROW(1,TRUE)) SELECT (c).f2 FROM x" ==
  some [("f2",.bool,false)]
#guard typed empty "SELECT (r).* FROM (SELECT ROW(1,TRUE) r) q" ==
  some [("f1",.int32,false),("f2",.bool,false)]
#guard typed "{\"tables\":[],\"routineRegistry\":{}}" "SELECT (ROW(1,2)).*" == none
#guard lexical .forbidden && !lexical .missingTable && !lexical .missingFunction && !lexical .missingField
#guard typed empty ("SELECT (ROW(1)).to_json AS " ++ String.ofList (List.replicate 68 'a')) ==
  some [(String.ofList (List.replicate 63 'a'),.json,true)]
#guard typed empty ("SELECT ROW('x') ~~ ROW('y') AS \"" ++ String.ofList (List.replicate 33 'é') ++ "\"") ==
  some [(String.ofList (List.replicate 31 'é'),.bool,false)]

private def commonAlias := String.ofList (List.replicate 63 'a')
#guard typed empty ("SELECT (q).* FROM (SELECT 1 FROM (VALUES(1)) " ++ commonAlias ++
  "x, (VALUES(2)) " ++ commonAlias ++ "y) q") == none

end SQLean.Tests.SuppliedScopes
