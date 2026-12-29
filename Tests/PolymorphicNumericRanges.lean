import SQLean.RoutineContract.NumericRangeCalls

namespace SQLean.Tests.PolymorphicNumericRanges
open Advanced RoutineContract NumericRangeCalls
open Lean (Json toJson)

private def ddl := "CREATE TYPE float8range AS RANGE (subtype = float8, subtype_diff = float8mi);"
private def bounds := "CREATE FUNCTION public.polyf(x anycompatiblerange, y anycompatible, z anycompatible)
  RETURNS anycompatiblearray AS $$ SELECT ARRAY[lower(x), upper(x), y, z] $$ LANGUAGE sql;"
private def grouped := "CREATE FUNCTION public.f(x anycompatiblemultirange, a anycompatiblearray)
  RETURNS anycompatiblemultirange AS $$ SELECT x $$ LANGUAGE sql;"
private def total := "CREATE FUNCTION public.g(a anyarray, x anyrange)
  RETURNS anyelement AS $$ SELECT a[1] + lower(x) $$ LANGUAGE sql;"
private def sumBounds := "CREATE FUNCTION public.h(x anymultirange)
  RETURNS anyelement AS $$ SELECT lower($1) + upper($1) $$ LANGUAGE sql;"

private def run (sql : String) (fn := bounds) (setup := ddl) : Option String := do
  let .ok (.routine r) := Advanced.parse fn | none
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson [fn])]
  let ctx := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry),
    ("routineRangeType",toJson setup),("routineNamedCall",toJson sql)]
  let x ← NumericRangeCalls.check? r ctx sql
  if let some failure := x.decision.issue then return failure.code
  return String.intercalate "," (x.slots.map (fun s => s.call.range.family.label x.body.result))

#guard run "SELECT polyf(int4range(42,49),11,2::smallint),polyf(float8range(4.5,7.8),7.8,11::real)"
  == some "integer[],double precision[]"
#guard run "SELECT polyf(int4range(42,49),11,2.5)" == some "42883"
#guard run "SELECT polyf(int8range(42,49),11,2::smallint)" == some "bigint[]"
#guard run "SELECT polyf(numrange(42,49),11,2.5)" == some "numeric[]"
#guard run "SELECT polyf(float8range(7.8,4.5),11,2.5)" == some "22000"
#guard run "SELECT polyf(float8range(0.121,0.12),11,2.5)" == some "22000"
#guard run "SELECT polyf(float8range(-2.1,-1.5),11,2.5)" == some "double precision[]"
#guard run "SELECT polyf(float8range(7.8,4.5,'x'),11,2.5)" == some "42601"
#guard run "SELECT polyf(float8range(7.8,4.5,'x'),11,2.5),polyf(int4range(1,2),true,11)" == some "42883"
#guard run "SELECT f(multirange(float8range(1,2)), ARRAY[3])" grouped == some "float8multirange"
#guard run "SELECT f(multirange(int4range(1,2)), ARRAY[3.5])" grouped == some "42883"
#guard run "SELECT g(ARRAY[3], float8range(1,2))" total == some "42883"
#guard run "SELECT g(ARRAY[3::double precision], float8range(1,2))" total == some "double precision"
#guard run "SELECT h(multirange(float8range(1,2)))" sumBounds == some "double precision"
#guard run "SELECT h(multirange(float8range(1,2)))" sumBounds
  "CREATE TYPE float8range AS RANGE (subtype=float8, subtype_diff=float4mi)" == none
#guard run "SELECT h(multirange(other.float8range(1,2)))" sumBounds == none
#guard run "SELECT h(multirange(float8range(0.00000001,2)))" sumBounds == none
#guard run "SELECT h(multirange(float8range(1,2))) WHERE false" sumBounds == none

#guard run "SELECT polyf(float8range(1,2),11,2.5)" == some "double precision[]"
#guard run "SELECT polyf(float8range(1,2),11,2.5)" (bounds.replace "x"
  "verylongargumentnameverylongargumentnameverylongargumentnameverylongargumentname") == none
#guard run "SELECT polyf(int4range(1,2),2,3),polyf(float8range(4.5,7.8),2,3)"
  == some "integer[],double precision[]"
#guard run "SELECT polyf(int4range(3,2),2,3),polyf(float8range(4.5,7.8,'bad'),2,3)" == none

end SQLean.Tests.PolymorphicNumericRanges
