import SQLean.RoutineContract.TargetList
import SQLean.RoutineContract.RegistryTargets

namespace SQLean.Tests.VisibleInvocation
open Advanced RoutineContract
open Lean (Json toJson)

private def declaration (body : String) :=
  "CREATE FUNCTION public.echoing(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT " ++ body ++ "'"

private def helper (name : String) :=
  "CREATE FUNCTION " ++ name ++ "(a integer) RETURNS integer LANGUAGE SQL AS 'SELECT $1'"

private def other := helper "public.unrelated"
private def installed := [other,declaration "x",helper "public.another"]
private def caller (sql : String) (defs := installed) := Json.mkObj [
  ("tables",.arr #[]),("routineNamedCall",toJson sql),("routineRegistry",Json.mkObj [
    ("searchPath",toJson ["pg_catalog","public"]),("definitions",toJson defs)])]

private def present (sql : String) (defs := installed) (body := "x") : Bool := Id.run do
  let .ok (.routine r) := Advanced.parse (declaration body) | return false
  return (ConcreteInvocation.installation? r (caller sql defs) sql).isSome

private def select (sql : String) (defs := installed) : Option (List String) := do
  let .ok (.routine r) := Advanced.parse (declaration "x") | none
  let sel ← ConcreteInvocation.select? r (caller sql defs) sql
  let .ok call ← sel.base.request.uniform? | none
  let checked ← InputCalls.evaluate? sel.base call
  let (types,_) ← checked.decision.inputs
  return types.map UnknownArguments.label

private def inspect (src sql : String) (defs : List String) : Option (String × List (Name × String)) := do
  let .ok (.routine r) := Advanced.parse src | none
  let b ← TargetList.check? r (caller sql defs) sql
  if let some issue := b.issue then return (issue.code,[])
  let names ← b.slots.mapM fun s => do
    let col ← match s.binding with
      | .ready _ _ _ p .. => some p.column
      | .scalar _ _ _ p .. => some p.column
      | _ => none
    return (col.name,UnknownArguments.label col.type.base)
  return ("ok",names)

private def batch (sql : String) (defs := installed) := inspect (declaration "x") sql defs

private def query := "SELECT echoing(1)"
#guard present query
#guard select query == some ["integer"]
#guard select "SELECT public.echoing(x => true)" installed.reverse == some ["boolean"]
#guard select query (helper "public.echoing" :: installed) == none
#guard select query (helper "other.echoing" :: installed) == none
#guard select query (helper "public.abs" :: installed) == none
#guard select query (other :: installed) == none
#guard select query [other] == none
#guard !present "SELECT echoing(unrelated(1))"
#guard !present query [other,declaration "unrelated(x)"] "unrelated(x)"
#guard !present query [other,declaration "\"unrelated\"(x)"] "\"unrelated\"(x)"

private def repeated := "SELECT echoing(7) a, public.echoing(true) b"
#guard batch repeated == some ("ok",[("a","integer"),("b","boolean")])
#guard batch repeated [declaration "x"] == some ("ok",[("a","integer"),("b","boolean")])
#guard batch "SELECT echoing(),echoing(NULL)" == some ("postgresql.42883",[])
#guard batch "SELECT echoing(NULL),echoing()" == some ("postgresql.42804",[])
#guard batch "SELECT echoing(1),echoing(unrelated(2))" == none
#guard batch "SELECT echoing(1),unrelated(2)" == none
#guard batch "SELECT echoing(1),echoing(2) LIMIT 0" == none

#guard batch "SELECT echoing(x => 7),echoing(true)" ==
  some ("ok",[("echoing","integer"),("echoing","boolean")])
#guard batch "SELECT echoing(no_arg => 7),echoing(NULL)" == some ("postgresql.42883",[])
#guard batch "SELECT echoing(NULL),echoing(no_arg => 7)" == some ("postgresql.42804",[])

private def packed := "CREATE FUNCTION public.arrays(VARIADIC anyarray) RETURNS anyarray " ++
  "LANGUAGE SQL STRICT AS 'SELECT $1'"
private def packedList := "SELECT arrays(VARIADIC ARRAY[1]), public.arrays(VARIADIC ARRAY[true])"
#guard inspect packed packedList [packed,other] ==
  some ("ok",[("arrays","integer[]"),("arrays","boolean[]")])
#guard inspect packed "SELECT arrays(VARIADIC ARRAY[1]), arrays(1)" [packed] == none
#guard inspect packed packedList [packed,helper "public.arrays"] == none
#guard inspect packed (packedList ++ " ORDER BY 1") [packed] == none

private def absent := "CREATE FUNCTION public.absent_table(anyelement) RETURNS anyelement " ++
  "LANGUAGE SQL AS 'SELECT y FROM missing_table'"
#guard inspect absent "SELECT absent_table(1), absent_table(1)" [absent] ==
  some ("relation_binding",[])
#guard inspect absent "SELECT absent_table(1), absent_table(2)" [absent] == none
#guard inspect absent "SELECT absent_table(1), absent_table(NULL)" [absent] ==
  some ("postgresql.42804",[])

private def result := "CREATE FUNCTION public.notify_input(x anyelement) RETURNS boolean " ++
  "LANGUAGE plpgsql STRICT AS $$ BEGIN RAISE NOTICE 'value %',x; RETURN true; END $$"
#guard inspect result "SELECT notify_input(NULL::integer), notify_input(3)" [result] ==
  some ("ok",[("notify_input","boolean"),("notify_input","boolean")])
private def arithmetic := "CREATE FUNCTION public.arith(x anyelement) RETURNS anyelement " ++
  "LANGUAGE plpgsql AS $$ BEGIN RETURN x+1; END $$"
#guard inspect arithmetic "SELECT arith(1),arith(2)" [arithmetic] == none

example (i : ConcreteInvocation.Installation r doc source) (many : i.registry.definitions.length ≠ 1)
    (h : x ∈ i.registry.definitions) (distinct : x.name ≠ r.name) :
    ∃ names, ConcreteInvocation.reserved? r source = some names ∧ x.name ∉ names :=
  i.unreferenced many h distinct

private def register (src : String) (doc : Json) : Option (Nat × List Nat × Nat × String) := do
  let ⟨_,c⟩ ← RegistryTargets.check? doc.compress src
  return (c.invocation.commands.length,c.actual.row.args,c.actual.row.result,c.actual.row.source)

private def mixed := "SELECT notify_input(NULL::integer), public.notify_input(TRUE)"
private def repeatedDoc := caller mixed [other,result]
private def submitted := result.replace "public." ""
private def expected (n : Nat) :=
  some (n,[2283],16," BEGIN RAISE NOTICE 'value %',x; RETURN true; END ")

#guard register submitted repeatedDoc == expected 2
#guard register submitted (caller mixed [result]) == expected 2
#guard register submitted (caller "SELECT notify_input(1)" [result,other]) == expected 1
#guard register submitted (caller "SELECT notify_input(NULL), notify_input()" [result]) == expected 2
#guard register submitted (caller mixed [result.replace "RETURN true" "RETURN false"]) == none
#guard register submitted (caller mixed [result.replace " STRICT " " "]) == none
#guard register submitted (caller mixed [other,result,result]) == none
#guard register submitted (caller mixed [result,helper "public.notify_input"]) == none
#guard register submitted (caller mixed [result,helper "other.helper"]) == none
#guard register submitted (caller (mixed ++ " LIMIT 1") [result]) == none
#guard register submitted (repeatedDoc.setObjVal! "rawModeVariables" (toJson ["v"])) == none
#guard register submitted (caller "SELECT notify_input(1)" [result]) == none

example (c : RegistryTargets.Certificate src r doc) (h : cmd ∈ c.invocation.commands) :
    CallContract.visibleNamed c.lookup.registry cmd = [c.lookup.installed] ∧
    c.actual.row.toIdentity = c.registry.row.toIdentity :=
  ⟨c.visible h,c.identity.1⟩

end SQLean.Tests.VisibleInvocation
