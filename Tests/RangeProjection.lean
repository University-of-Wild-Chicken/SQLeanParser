import SQLean.RoutineContract.RangeProjection

namespace SQLean.Tests.RangeProjection
open SQLean.RoutineContract
open SQLean.RoutineContract.NamedArguments
open SQLean.SelectContract

private def fn := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"

private def check (items source : String) :
    Option (String × Nat × List (Name × ScalarType × Bool)) := do
  let .ok (.routine r) := Advanced.parse fn | none
  let call ← read? r ("SELECT " ++ items ++ " FROM " ++ source)
  let d ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? d
  let p ← RoutineContract.RangeProjection.project? call.tree (RoutineContract.RangeProjection.visible? range.2)
  match p.result with
  | .bound cols _ => return ("ok",cols.length,cols.map fun c => (c.name,c.type.base,c.type.nullable))
  | .failed i code _ => return (code,i,[])

private def q := "public.f(1) WITH ORDINALITY AS t(a,k)"

#guard check "t.k AS n, t.*, a" q == some ("ok",4,
  [("n",.int64,false),("a",.int32,true),("k",.int64,false),("a",.int32,true)])
#guard check "a AS t, t" q == some ("ok",2,[("t",.int32,true),("t",.catalogAtom .anonymousRecord,false)])
#guard check "t" "public.f(1) AS t(a)" == some ("ok",1,[("t",.int32,true)])
#guard check "t" "public.f(1) WITH ORDINALITY AS t(t,k)" == some ("ok",1,[("t",.int32,true)])
#guard check "t.*, missing, o.*" q == some ("42703",1,[])
#guard check "o.*, missing" q == some ("42P01",0,[])
#guard check "a, t.*, o.x" q == some ("42P01",2,[])
#guard check "x" "public.f(1) WITH ORDINALITY AS t(x,x)" == some ("42702",0,[])
#guard check "t.x" "public.f(1) WITH ORDINALITY AS t(x,x)" == some ("42702",0,[])
#guard check "t.length" "public.f('value'::text) AS t(a)" == none
#guard check "k+1" q == none
#guard check "t.k" (q ++ " ORDER BY k") == some ("ok",1,[("k",.int64,false)])
#guard check "t.k" (q ++ " ORDER BY k LIMIT 1") == some ("ok",1,[("k",.int64,false)])

private def one (items : String) : Option (List ScalarType) := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS record LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let call ← read? r ("SELECT " ++ items ++ " FROM public.f(1) AS t(i integer)")
  let d ← NamedArguments.decide? call
  let recCall ← RecordCall.certify? d
  let p ← RoutineContract.RangeProjection.project? call.tree (RoutineContract.RangeProjection.recordVisible? recCall)
  let .bound cols _ := p.result | none
  return cols.map (·.type.base)

#guard one "t, t.*, t.i" == some [.catalogAtom .anonymousRecord,.int32,.int32]
#guard one "i, absent" == none

end SQLean.Tests.RangeProjection
