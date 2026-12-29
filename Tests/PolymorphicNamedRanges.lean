import SQLean.RoutineContract.NamedRangeCalls

namespace SQLean.Tests.PolymorphicNamedRanges
open Advanced RoutineContract NamedRangeCalls
open Lean (Json toJson)

private def typeDDL := "CREATE TYPE textrange AS RANGE (subtype = text, collation = \"C\")"
private def intDDL := "CREATE TYPE countspan AS RANGE (subtype = int4)"
private def original := "CREATE FUNCTION public.dup(f1 anycompatiblerange, OUT f2 anycompatible,
  OUT f3 anycompatiblearray, OUT f4 anycompatiblerange) LANGUAGE sql AS
  'SELECT lower($1), ARRAY[lower($1), upper($1)], $1'"
private def single := "CREATE FUNCTION public.f(x anyrange) RETURNS anyelement LANGUAGE sql AS 'SELECT lower(x)'"
private def group := "CREATE FUNCTION public.m(x anymultirange) RETURNS anyrange LANGUAGE sql AS 'SELECT range_merge(x)'"
private def bad := "CREATE FUNCTION public.bad(anyrange) RETURNS anyrange LANGUAGE sql AS 'SELECT lower($1)'"

private def run (sql : String) (fn := original) (ddl := typeDDL) : Option String := do
  let .ok (.routine r) := Advanced.parse fn | none
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson [fn])]
  let ctx := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry),
    ("routineRangeType",toJson ddl),("routineNamedCall",toJson sql)]
  let x ← NamedRangeCalls.check? r ctx sql
  if let some failure := x.decision.issue then return failure.code
  return String.intercalate "," (x.body.results.map (Role.label x.family))

#guard run "SELECT dup(textrange('aaa', 'bbb'))" == some "text,text[],textrange"
#guard run "SELECT * FROM public.dup(public.textrange('x', 'x','[]'))" == some "text,text[],textrange"
#guard run "SELECT dup(textrange('b','a'))" == some "22000"
#guard run "SELECT dup(textrange('b','a','invalid'))" == some "42601"
#guard run "SELECT dup(textrange('a','a',true))" == some "42883"
#guard run "SELECT f(textrange(NULL,NULL))" single == some "text"
#guard run "SELECT f(countspan(-2147483648,2147483647))" single intDDL == some "integer"
#guard run "SELECT f(countspan(2147483648,0))" single intDDL == none
#guard run "SELECT m(multirange(textrange('x','x')))" group == some "textrange"
#guard run "SELECT m(public.textmultirange(textrange('a','b')))" group == some "textrange"
#guard run "SELECT m(textrange('a','b'))" group == none
#guard run "SELECT bad(textrange('a','b'))" bad == some "42P13"
#guard run "SELECT bad(textrange('b','a'))" bad == some "22000"
#guard run "SELECT dup(textrange('x','y')) WHERE true" == none
#guard run "SELECT dup(textrange('x','y'))" original intDDL == none
#guard run "SELECT dup(textrange('x','y'))" original (typeDDL ++ "; DROP TYPE textrange") == none
#guard run "SELECT dup(textrange('x','y'))" original "CREATE TYPE textrange AS RANGE (subtype=text)" == none

end SQLean.Tests.PolymorphicNamedRanges
