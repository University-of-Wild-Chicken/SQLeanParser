import SQLean.RoutineContract.DeclaredRange

namespace SQLean.Tests.DeclaredRange
open SQLean SQLean.RoutineContract SQLean.RoutineContract.NamedArguments
open SQLean.RoutineContract.DeclaredRange

private def inspect (decl query : String) : Option (String × List String) := do
  let .ok (.routine r) := Advanced.parse decl | none
  let c ← read? r ("SELECT * FROM " ++ query)
  let d ← NamedArguments.decide? c
  if let some e := d.issue then return (e.code,[])
  let ⟨_,o⟩ ← DeclaredRange.certify? d
  if let some e := o.issue then return (e.code,[])
  let .matched _ _ desc _ := o | none
  return ("ok",desc.visible.output.map fun x => x.name ++ " " ++ UnknownArguments.label x.type.base)

private def scalar := "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
private def named := "CREATE FUNCTION f(x anyelement, OUT y anyelement) LANGUAGE sql AS 'SELECT $1'"
private def table := "CREATE FUNCTION f(x anyrange) RETURNS TABLE(l anyelement,u anyelement) LANGUAGE sql AS 'SELECT lower(x),upper(x)'"
private def pair := "CREATE FUNCTION f(x anycompatible, y anycompatiblearray, OUT i anycompatible, OUT j anycompatiblearray) LANGUAGE sql AS 'SELECT $1,$2'"
private def multi := "CREATE FUNCTION f(i anyelement, r anymultirange) RETURNS TABLE(i anyelement,r anymultirange) LANGUAGE sql AS 'SELECT $1,$2'"
private def wide := "CREATE FUNCTION f(a anyelement, b anyarray, c anycompatible, d anycompatible, OUT x anyarray, OUT y anycompatiblearray) LANGUAGE sql AS 'SELECT a || b, ARRAY[c,d]'"

#guard inspect scalar "public.f(1) AS r" == some ("ok",["r integer"])
#guard inspect scalar "public.f(ARRAY[ARRAY[1,NULL],ARRAY[3,4]])" == some ("ok",["f integer[]"])
#guard inspect scalar "public.f(ARRAY[ARRAY[1],ARRAY[2,3]])" == none
#guard inspect scalar "public.f(ARRAY[ARRAY[1],NULL::integer[]])" == none
#guard inspect scalar "public.f(ARRAY[ARRAY[1]::integer[],ARRAY[3]::integer[]])" == some ("ok",["f integer[]"])
#guard inspect named "public.f(1) AS r" == some ("ok",["y integer"])
#guard inspect named "public.f(1) AS r(z)" == some ("ok",["z integer"])
#guard inspect named "public.f(NULL) AS r(z int)" == some ("postgresql.42804",[])
#guard inspect named "public.f(x=>1) AS r(z int)" == some ("postgresql.42601",[])
#guard inspect named "public.f(y=>1) AS r(z int)" == some ("postgresql.42883",[])
#guard inspect named "public.f(1) AS r(z,w)" == some ("postgresql.42P10",[])
#guard inspect table "public.f(int4range(-1,4))" == some ("ok",["l integer","u integer"])
#guard inspect table "public.f(int4range(5,4))" == none
#guard inspect table "public.f(int4range(1::bigint,4))" == none
#guard inspect table "public.f(other.int4range(1,4))" == none
#guard inspect table "LATERAL ROWS FROM (public.f(x=>pg_catalog.int8range(-2,3))) WITH ORDINALITY AS r(lo)" ==
  some ("ok",["lo bigint","u bigint","ordinality bigint"])
#guard inspect pair "public.f(1, ARRAY[2::bigint])" == some ("ok",["i bigint","j bigint[]"])
#guard inspect pair "public.f(y=>ARRAY[1],x=>2)" == some ("postgresql.42804",[])
#guard inspect pair "public.f(y=>ARRAY[1],x=>2) AS t(k int)" == some ("postgresql.42601",[])
#guard inspect multi "public.f(1,int4multirange(int4range(1,2),int4range(4,7)))" ==
  some ("ok",["i integer","r int4multirange"])
#guard inspect multi "public.f(1,int4multirange(int8range(1,2)))" == none
#guard inspect wide "public.f(d=>4,c=>3,b=>ARRAY[2],a=>1)" == some ("postgresql.42704",[])

example (d : Descriptor r ts spec fields) :
    d.visible.output.length = fields.length + (if spec.ordinality then 1 else 0) := d.width

example (d : Descriptor r ts spec fields) (bad : scope r ts spec fields = .error e) :
    False := d.excludes bad

end SQLean.Tests.DeclaredRange
