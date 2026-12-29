import SQLean.PLpgSQL.TargetCall

namespace SQLean.Tests.PLpgSQLTarget
open SQLean Advanced SelectContract RoutineContract NamedArguments
open SQLean.PLpgSQL.TargetCall

private def inspect (decl query : String) : Option (String × String × String) := do
  let .ok (.routine r) := Advanced.parse decl | none
  let c ← read? r ("SELECT " ++ query)
  let d ← NamedArguments.decide? c
  if let some late := late? d then
    return (late.name,"record",if late.action == .enterBody then "42704" else "bypass")
  if let some e := d.issue then return ("",e.code,d.stage)
  let p ← RoutineContract.TargetCall.certify? d
  let evaluation ← assess? p
  let phase := match evaluation with
    | .bypass .. => "bypass"
    | .enter _ _ none => "entered"
    | .enter _ _ (some w) => w.state
  let ty := if p.columns.length > 1 then "record" else UnknownArguments.label p.column.type.base
  return (p.column.name,ty,phase)

private def scalar := "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE plpgsql AS 'BEGIN RETURN x+1; END'"
private def pair := "CREATE FUNCTION f(x anyelement) RETURNS anyarray LANGUAGE plpgsql AS 'BEGIN RETURN ARRAY[x+1,x+2]; END'"
private def duplicate := "CREATE FUNCTION f(i anyelement, OUT j anyelement, OUT k anyarray) LANGUAGE plpgsql AS 'BEGIN j:=i; k:=ARRAY[j,j]; END'"
private def strictPair := duplicate ++ " STRICT"
private def push := "CREATE FUNCTION f(a anyelement, b anyarray, c anycompatible, d anycompatible, OUT x anyarray, OUT y anycompatiblearray) LANGUAGE plpgsql AS 'BEGIN x:=a || b; y:=ARRAY[c,d]; END'"
private def enumText := "CREATE FUNCTION f(anyenum) RETURNS text LANGUAGE plpgsql AS $$ BEGIN RETURN $1::text || 'ok'; END $$"

#guard inspect scalar "public.f(3) AS chosen" == some ("chosen","integer","entered")
#guard inspect scalar "public.f(NULL)" == some ("","postgresql.42804","argument-resolution")
#guard inspect scalar "public.f(NULL::integer)" == some ("f","integer","entered")
#guard inspect scalar "public.f(2147483647)" == some ("f","integer","22003")
#guard inspect scalar "public.f(2147483647::bigint)" == some ("f","bigint","entered")
#guard inspect scalar "public.f(32767::smallint)" == some ("f","smallint","22003")
#guard inspect scalar "public.f(1.25)" == some ("f","numeric","entered")
#guard inspect pair "public.f(32765::smallint)" == some ("f","smallint[]","entered")
#guard inspect pair "public.f(32766::smallint)" == some ("f","smallint[]","22003")
#guard inspect pair "public.f(9223372036854775806)" == some ("f","bigint[]","22003")
#guard inspect pair "public.f(ARRAY[1])" == some ("","postgresql.42704","argument-resolution")
#guard inspect enumText "public.f(NULL)" == some ("","postgresql.42883","candidate-lookup")
#guard inspect duplicate "public.f(NULL::integer) AS item" == some ("item","record","entered")
#guard inspect duplicate "public.f(1,NULL,NULL)" == some ("","postgresql.42883","name-lookup")
private def setPair := "CREATE FUNCTION f(i anyelement, OUT j anyelement, OUT k anyarray) RETURNS SETOF record LANGUAGE plpgsql AS 'BEGIN j:=i; k:=ARRAY[j,j]; END'"
#guard inspect setPair "public.f(NULL::integer[])" == none
#guard inspect strictPair "public.f(NULL::integer[])" == some ("f","record","bypass")
#guard inspect strictPair "public.f(ARRAY[1])" == some ("f","record","42704")
#guard inspect duplicate "public.f(NULL::integer[])" == some ("f","record","42704")
#guard inspect strictPair "public.f(NULL::text)" == some ("f","record","bypass")
#guard inspect push "public.f(1,ARRAY[ARRAY[2]],3,4) AS r" == some ("r","record","22000")
#guard inspect push "public.f(1,ARRAY[ARRAY[2]],3,TRUE)" == some ("","postgresql.42883","candidate-lookup")
#guard inspect scalar "public.f(1) FROM t" == none
#guard inspect scalar "public.f(1), 1" == none
#guard inspect scalar "public.f(x)" == none
#guard inspect scalar "public.f(NULL::user_type)" == none
#guard inspect scalar "other.f(1)" == none

example : PLpgSQL.valueAssignable (.array []) (some ⟨.array .int32,true⟩) (.array .smallInt) :=
  PLpgSQL.numericArrayAssignment rfl rfl

example : PLpgSQL.valueAssignable (.array []) (some ⟨.array .doublePrecision,true⟩) (.array .real) :=
  PLpgSQL.numericArrayAssignment rfl rfl

example : PLpgSQL.valueAssignable (.array []) (some ⟨.array .bool,true⟩) (.array .int32) = false := by
  decide

example {p : RoutineContract.TargetCall.Projection d} (w : Failure p) (s : Site p) :
    (s.entry.behavior.strict && p.flags.contains true) = false := w.noSkip s

example {r : Routine} {call : Call r source} {d : Decision call}
    {p : RoutineContract.TargetCall.Projection d} (s : Site p) (many : 1 < (outputArgs r).length) :
    p.column.type.base = .catalogAtom .anonymousRecord := (s.record many).2

end SQLean.Tests.PLpgSQLTarget
