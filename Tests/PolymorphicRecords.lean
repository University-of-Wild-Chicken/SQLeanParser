import SQLean.RoutineContract.RecordCall

namespace SQLean.Tests.PolymorphicRecords
open SQLean SQLean.RoutineContract SQLean.RoutineContract.NamedArguments

private def resolve (clause : String) : Option (String × List String × List String) := do
  let src := "CREATE FUNCTION pairs(a anyarray) RETURNS SETOF record LANGUAGE sql AS 'SELECT 1,$1[1]'"
  let .ok (.routine r) := Advanced.parse src | none
  let c ← read? r ("SELECT * FROM " ++ clause)
  let d ← NamedArguments.decide? c
  if let some issue := d.issue then return (issue.code,[],[])
  let cert ← RecordCall.certify? d
  match cert.result with
  | .accepted t => return ("bound",t.record.output.map (·.name), t.visible.output.map (·.name))
  | .refused _ code .. => return (code,[],[])

#guard resolve "public.pairs(ARRAY[1]) AS (a int, b int)" == some ("bound",["a","b"],["a","b"])
#guard resolve "public.pairs(a=>ARRAY[1]) AS p(k int,v varchar(3))" == some ("bound",["k","v"],["k","v"])
#guard resolve "LATERAL ROWS FROM (public.pairs(a:=ARRAY[1]) AS (k int,v int)) WITH ORDINALITY AS r(x,y,z)"
  == some ("bound",["k","v"],["x","y","z"])
#guard resolve "ROWS FROM (public.pairs(a=>ARRAY[2]) AS (k int,v text)) WITH ORDINALITY AS q(a,b,n)"
  == some ("bound",["k","v"],["a","b","n"])
#guard resolve "ROWS FROM (public.pairs(ARRAY[1])) AS r(a int,b int)" == some ("bound",["a","b"],["a","b"])
#guard resolve "public.pairs(a=>NULL::int[])" == some ("42601",[],[])
#guard resolve "public.pairs(a=>NULL)" == some ("postgresql.42804",[],[])
#guard resolve "public.pairs(a=>true) AS (a int,a int)" == some ("postgresql.42883",[],[])
#guard resolve "public.pairs(a=>ARRAY[1]) AS (a int,a int)" == some ("42701",[],[])
#guard resolve "public.pairs(a=>ARRAY[1]) WITH ORDINALITY AS (a int,b int)" == some ("42601",[],[])
#guard resolve "ROWS FROM (public.pairs(ARRAY[1]) AS (i int)) AS q(a,b)" == some ("42P10",[],[])
#guard resolve "public.pairs(a=>ARRAY[1]) AS (a SETOF int)" == some ("42P16",[],[])
#guard resolve "other.pairs(ARRAY[1]) AS (a int,b int)" == none
#guard resolve "public.pairs(ARRAY[1]) AS (a int,b local_type)" == none
#guard resolve "public.pairs(ARRAY[1]) AS (a int,b int) WHERE false" == some ("bound",["a","b"],["a","b"])
#guard resolve "public.pairs(ARRAY[1]) AS (a int,b int) WHERE false LIMIT 0" == some ("bound",["a","b"],["a","b"])

example (d : RecordCall.Descriptor n spec) (h : RecordCall.scope n spec = .error e) : False :=
  RecordCall.refused_excludes d h

example (a b : RecordCall.Descriptor n spec) : a.record = b.record ∧ a.visible = b.visible :=
  a.rowUnique b

private def inferFields (sql : String) : Option (List String) := do
  let src := "CREATE FUNCTION pairs(a anyarray) RETURNS SETOF record LANGUAGE sql STRICT AS 'SELECT 1,$1[1]'"
  let .ok (.routine r) := Advanced.parse src | none
  let c ← read? r sql
  let d ← NamedArguments.decide? c
  let t ← RecordCall.infer? d
  return t.columns.map (fun col => UnknownArguments.label col.type.base)

#guard inferFields "SELECT public.pairs(ARRAY[1::bigint])" == some ["integer","bigint"]
#guard inferFields "SELECT public.pairs(a=>ARRAY['b'])" == some ["integer","text"]
#guard inferFields "SELECT public.pairs(a=>NULL::integer[])" == none
#guard inferFields "SELECT * FROM public.pairs(ARRAY[1])" == none
#guard inferFields "SELECT * FROM public.pairs(ARRAY[1]) AS (i int,s text)" == none

example (d : RecordCall.Descriptor n spec)
    (ok : rowAssignment? d.record.output (some projected) = some true)
    (ordinal : spec.ordinality = true) : d.visible.output.length = projected.length + 1 := by
  simpa [ordinal] using d.visibleWidth ok

example (a b : RecordCall.Inferred d) : a.columns = b.columns := a.unique b

end SQLean.Tests.PolymorphicRecords
