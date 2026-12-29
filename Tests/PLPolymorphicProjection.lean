import SQLean.PLpgSQL.PolymorphicProjection

namespace SQLean.Tests.PLPolymorphicProjection
open Advanced PLpgSQL.PolymorphicProjection

private def routine (head body : String) : Option Routine := do
  let .ok (.routine r) := Advanced.parse
    ("CREATE FUNCTION f(" ++ head ++ " LANGUAGE plpgsql AS $$ " ++ body ++ " $$") | none
  return r

private def accepted (head body : String) : Bool :=
  (routine head body).any (fun r => (certify r).isSome)

private def array (e : String) : Bool :=
  accepted "a anyarray, b anyarray) RETURNS anyarray" ("BEGIN RETURN " ++ e ++ "; END")

#guard array "array_fill(a[1], ARRAY[4])"
#guard array "pg_catalog.array_fill($2[0],ARRAY[1])"
#guard array "ARRAY[b[3],a[2147483647],a[2]]"
#guard !array "array_fill(a[2147483648], ARRAY[1])"
#guard !array "ARRAY[a[1],b[1]+1]"
#guard !array "array_fill(a[1],ARRAY[0])"
#guard !array "array_fill(a[1],ARRAY[3], ARRAY[0])"
#guard !array "public.array_fill(a[1],ARRAY[3])"
#guard !array "ARRAY[a[1:2]]"
#guard !array "a || b"
#guard accepted "v anyarray) RETURNS anyarray STRICT"
  "DECLARE x v%TYPE; BEGIN x := array_fill(v[0],ARRAY[4]); RETURN x; END"
#guard !accepted "v anyarray) RETURNS anyarray STRICT"
  "DECLARE x v%TYPE; BEGIN x := array_fill(v[0],ARRAY[4]); RETURN v; END"
#guard accepted "v anyelement) RETURNS boolean"
  "BEGIN RAISE NOTICE 'prefix % end', v; RETURN false; END"
#guard !accepted "v anyelement) RETURNS boolean"
  "BEGIN RAISE WARNING 'prefix % end', v; RETURN false; END"
#guard !accepted "v anyelement) RETURNS boolean"
  "BEGIN RAISE NOTICE 'prefix %% end', v; RETURN false; END"

private def vector (schema : String) : Option Bool := do
  let r ← routine "v anyarray) RETURNS anyarray STRICT" "BEGIN RETURN ARRAY[v[1]]; END"
  return (← vector? r schema).skipped

#guard vector "{\"tables\":[],\"routineInvocationTypes\":[\"oidvector\"]}" == none
#guard vector "{\"tables\":[],\"routineInvocationTypes\":[\"oidvector\"],\"routineInvocationNulls\":[true]}" == some true
#guard vector "{\"tables\":[],\"routineInvocationTypes\":[\"int2vector\"],\"routineInvocationNulls\":[false]}" == some false
#guard vector "{\"tables\":[],\"routineInvocationTypes\":[\"int2vector\"],\"routineInvocationNulls\":[]}" == none
#guard vector "{\"tables\":[],\"routineInvocationTypes\":[\"integer[]\"],\"routineInvocationNulls\":[false]}" == none

private def matrix : PLpgSQL.PolymorphicReturn.ArrayValue Int :=
  ⟨[(-1,1),(0,2)],[some 4,none],by decide,by decide⟩
private def shifted : PLpgSQL.PolymorphicReturn.ArrayValue Int :=
  ⟨[(-1,2)],[none,some 3],by decide,by decide⟩

#guard (scalarView matrix).index 0 == none
#guard (scalarView shifted).index 0 == some 3
#guard (scalarView shifted).index 1 == none
#guard (scalarView shifted).index (-1) == none
#guard !VectorType.small.firstPossible '{' && !VectorType.oid.firstPossible '{'
#guard VectorType.small.firstPossible '+'
#guard VectorType.oid.firstPossible '0'

end SQLean.Tests.PLPolymorphicProjection
