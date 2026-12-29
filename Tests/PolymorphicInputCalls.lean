import SQLean.RoutineContract.InputCalls

namespace SQLean.Tests.PolymorphicInputCalls
open Advanced RoutineContract RoutineContract.NamedArguments RoutineContract.InputCalls
open Lean (Json toJson)

private def context (sql definition : String) : Json :=
  Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson sql),
    ("routineRegistry", Json.mkObj [("searchPath",toJson ["public"]),
                                   ("definitions",toJson [definition])])]

private def stage (args result body actual : String) : Option String := do
  let src := "CREATE FUNCTION public.f(" ++ args ++ ") RETURNS " ++ result ++
    " LANGUAGE SQL AS 'SELECT " ++ body ++ "'"
  let .ok (.routine r) := Advanced.parse src | none
  let sql := "SELECT f(" ++ actual ++ ")"
  let q ← SearchPath.select? r (context sql src) sql
  if let some _ := missing? q then return "nested-lookup"
  let .ok c ← q.request.uniform? | none
  let e ← evaluate? q c
  if let some code := e.error? then return code
  if let some diag := e.decision.issue then return diag.code
  let (types,_) ← e.decision.inputs
  return String.intercalate "," (types.map UnknownArguments.label)

private def variadic := stage "VARIADIC anycompatiblearray" "anycompatiblearray" "$1"
private def pair := stage "a anycompatible,b anycompatiblearray" "anycompatiblearray" "$2"
private def identity := stage "x anyelement" "anyelement" "$1"

#guard variadic "11,'0x10','-10'" == some "integer[]"
#guard variadic "1::smallint,'32768'" == some "22003"
#guard variadic "1::bigint,'2147483648'" == some "bigint[]"
#guard variadic "1,'2147483648','bad'" == some "22003"
#guard variadic "1,'bad','2147483648'" == some "22P02"
#guard variadic "1,'12.2'" == some "22P02"
#guard variadic "true,'off'" == some "boolean[]"
#guard variadic "1.5,'4.5'" == some "numeric[]"
#guard variadic "1.5,'not_a_number'" == some "22P02"
#guard variadic "1.5,'NaN'" == some "numeric[]"
#guard variadic "1.5,'1_000'" == some "numeric[]"
#guard variadic "1.5,'0x10'" == some "numeric[]"
#guard variadic "1.5,'1__0'" == some "22P02"
#guard variadic "1.5,'1e1_2'" == some "numeric[]"
#guard variadic "1.5,'1e-16_384'" == some "22003"
#guard pair "12.3,'{13,14.4}'" == some "numeric,numeric[]"
#guard pair "b=>'{1,2}',a=>11" == some "integer,integer[]"
#guard pair "b=>'{1,bad}',a=>11" == some "22P02"
#guard pair "11,ARRAY[point(2,3)]" == some "postgresql.42883"
#guard identity "'unknown'" == some "postgresql.42804"
#guard identity "point(-2,1.5)" == some "point"
#guard identity "missing_constructor(1,2)" == some "nested-lookup"
#guard identity "missing_constructor(1)" == none
#guard identity "other.missing_constructor(1,2)" == none
#guard identity "f(1,2)" == none
#guard identity "to_date('20000229','YYYYMMDD')" == some "date"
#guard identity "to_date('19000229','YYYYMMDD')" == none
#guard identity "to_date('20240229','DDMMYYYY')" == none
#guard pointInput "(3.125, -4)"
#guard !pointInput "(1e999,2)"
#guard !pointInput "(0,1,2)"

private def mismatch (descriptor : String) : Option Nat := do
  let src := "CREATE FUNCTION public.f(anyarray) RETURNS SETOF record LANGUAGE sql " ++
    "AS 'SELECT i,$1[i] FROM generate_subscripts($1,1) i'"
  let .ok (.routine r) := Advanced.parse src | none
  let sql := "SELECT * FROM f(ARRAY[123]) t(" ++ descriptor ++ ")"
  let q ← SearchPath.select? r (context sql src) sql
  let .ok c ← q.request.uniform? | none
  let d ← decide? c
  let record ← RecordCall.certify? d
  let err ← mismatch? d record
  return err.index

#guard mismatch "i point,v integer" == some 0
#guard mismatch "i numeric,v point" == some 1
#guard mismatch "i numeric,v integer" == none

example (x : Conversion d) (y : Conversion d) (h : x.index = y.index) :
    x.issue = y.issue := by
  obtain ⟨text,ty⟩ := x.unique y h
  simp [Conversion.issue,text,ty]

end SQLean.Tests.PolymorphicInputCalls
