import SQLean.RoutineContract.SQLRowCatalog
import SQLean.SchemaJson

namespace SQLean.Tests.SQLRowConstructor
open Advanced RoutineContract.SQLRowConstructor

example {mode i xs ys} (h : failure mode i xs ys = none) : xs.length = ys.length :=
  (failure_none_iff.mp h).width

#guard failure .assignment 1 [.int32,.text] [.int64,.text] == none
#guard failure .assignment 1 [.int32,.text] [.int64,.date] == some (2,.field)
#guard failure .explicit 1 [.int32,.text] [.int64,.date] == none
#guard failure .explicit 1 [.bool,.int64] [.int32,.bool] == some (2,.field)
#guard failure .assignment 1 [.bool] [.int32,.int64] == some (1,.field)
#guard failure .explicit 1 [.bool] [.int32,.int64] == some (2,.tooFew)
#guard failure .assignment 1 [.int64,.text] [.int32] == some (2,.tooMany)

private def inspect (body : String) : Option (Option (Nat × Problem)) := do
  let sql := "CREATE FUNCTION m(x int,y text) RETURNS pair LANGUAGE SQL AS 'SELECT " ++ body ++ "'"
  let .ok (.routine r) := Advanced.parse sql | none
  let .ok catalog := Advanced.decodeCatalogJson
    "{\"tables\":[{\"schema\":\"public\",\"name\":\"pair\",\"exposeUnqualified\":true,\"columns\":[{\"name\":\"a\",\"type\":\"int\"},{\"name\":\"b\",\"type\":\"text\"}]}]}" | none
  return (← check? catalog r).issue

#guard inspect "row(x,y)" == some none
#guard inspect "row($2,$1)" == some (some (1,.field))
#guard inspect "row(y,x)::pair" == some none
#guard inspect "row(1)::pair" == some (some (2,.tooFew))
#guard inspect "row(1,true,1)" == some (some (3,.tooMany))
#guard inspect "row(x,y)::other_pair" == none
#guard inspect "row($1,$3)" == none
#guard inspect "row(x,y) from t" == none

private def registryResult (path : String) : Bool := Id.run do
  let sql := "CREATE FUNCTION mki4(integer) RETURNS int4_tbl LANGUAGE sql AS 'SELECT ROW($1)::int4_tbl'"
  let schema := r#"{"tables":[{"name":"int4_tbl","columns":[{"name":"f1","type":"int"}]}],"routineRegistry":{"searchPath":[""# ++
    path ++ r#""],"definitions":[]}}"#
  let .ok (.routine r) := Advanced.parse sql | return false
  let .ok catalog := Advanced.decodeCatalogJson schema | return false
  return (RoutineContract.SQLRowCatalog.check? schema catalog r).isSome

#guard registryResult "public"
#guard !registryResult "other"

end SQLean.Tests.SQLRowConstructor
