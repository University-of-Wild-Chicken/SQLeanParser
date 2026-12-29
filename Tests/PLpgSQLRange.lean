import SQLean.RoutineContract.DeclaredRange

namespace SQLean.Tests.PLpgSQLRange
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

private def simple := "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE plpgsql AS 'BEGIN RETURN x; END'"
private def pair := "CREATE FUNCTION f(i anyelement, OUT j anyelement, OUT k anyarray) LANGUAGE plpgsql AS 'BEGIN j := i; k := ARRAY[j,j]; RETURN; END'"
private def wide := "CREATE FUNCTION f(a anyelement, b anyarray, c anycompatible, d anycompatible, OUT x anyarray, OUT y anycompatiblearray) LANGUAGE plpgsql AS 'BEGIN x := a || b; y := ARRAY[c,d]; END'"

#guard inspect simple "public.f(x=>1) AS s" == some ("ok",["s integer"])
#guard inspect simple "public.f(NULL)" == some ("postgresql.42804",[])
#guard inspect simple "public.f(1) AS s(x integer)" == some ("postgresql.42601",[])
#guard inspect simple "public.f(x=>NULL::boolean) WITH ORDINALITY" ==
  some ("ok",["f boolean","ordinality bigint"])
#guard inspect pair "public.f(i=>NULL::bigint)" == some ("ok",["j bigint","k bigint[]"])
#guard inspect pair "LATERAL ROWS FROM (public.f(3)) WITH ORDINALITY AS t(x)" ==
  some ("ok",["x integer","k integer[]","ordinality bigint"])
#guard inspect pair "public.f(j=>3)" == some ("postgresql.42883",[])
#guard inspect pair "public.f(3) AS t(x,y,z)" == some ("postgresql.42P10",[])
#guard inspect wide "public.f(1,ARRAY[2],d=>4::bigint,c=>3)" == some ("ok",["x integer[]","y bigint[]"])
#guard inspect wide "public.f(b=>ARRAY[2],a=>1,c=>3,d=>4)" == some ("postgresql.42804",[])
#guard inspect wide "public.f(b=>ARRAY[2],a=>1,c=>3,d=>4) AS t(a int)" == some ("postgresql.42601",[])
#guard inspect wide "public.f(d=>4,c=>3,b=>ARRAY[2],a=>1)" == some ("postgresql.42704",[])
-- Filtering every row still exposes the range descriptor.
#guard inspect simple "public.f(1) WHERE false" == some ("ok",["f integer"])
#guard inspect simple "public.f(1) WHERE false LIMIT 1" == some ("ok",["f integer"])
#guard inspect simple "other.f(1)" == none
#guard inspect simple "public.f(NULL::user_type)" == none

example {call : Call r source} {decision : Decision call} {q : Request decision}
    (m : Mismatch q cols) (d : Descriptor r q.types q.spec cols) :
    d.visible.output.map SelectContract.OutputColumn.type ≠ projected q.spec q.columns :=
  m.excludes d

private def scalarPlus := "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE plpgsql AS 'BEGIN RETURN x+1; END'"
private def pairPlus := "CREATE FUNCTION f(x anyelement) RETURNS anyarray LANGUAGE plpgsql AS 'BEGIN RETURN ARRAY[x+1,x+2]; END'"

#guard inspect scalarPlus "public.f(x=>2147483647)" == some ("postgresql.22003",[])
#guard inspect scalarPlus "public.f(x=>2147483647::bigint)" == some ("ok",["f bigint"])
#guard inspect pairPlus "public.f(x=>9223372036854775806)" == some ("postgresql.22003",[])
#guard inspect pairPlus "public.f(x=>2147483646) as r(a,b)" == some ("postgresql.42P10",[])
#guard inspect wide "public.f(b=>ARRAY[ARRAY[2]],a=>1,c=>3,d=>4)" == some ("postgresql.22000",[])

example (o : Outcome q) (accepted : o.issue = none) :
    execution? q = some .clear := o.ready accepted

end SQLean.Tests.PLpgSQLRange
