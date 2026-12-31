import SQLean.RoutineContract.TargetList
import SQLean.RoutineContract.RegisteredTargets
import SQLean.RoutineContract.RegisteredRange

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
    let col ← s.binding.column?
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

private def sqlOffset := declaration "x + 1"
#guard inspect sqlOffset "SELECT echoing(2147483647),echoing(TRUE)" [sqlOffset] == none
#guard inspect sqlOffset "SELECT echoing(TRUE),echoing(2147483647)" [sqlOffset] == none
#guard inspect sqlOffset "SELECT echoing(32767::smallint),echoing(TRUE)" [sqlOffset] == none
#guard inspect sqlOffset "SELECT echoing(2147483646),echoing(TRUE)" [sqlOffset] == some ("postgresql.42883",[])
#guard inspect sqlOffset "SELECT echoing(2147483647),echoing(NULL)" [sqlOffset] == some ("postgresql.42804",[])
#guard inspect sqlOffset "SELECT echoing(2147483647),echoing(2)" [sqlOffset] ==
  some ("ok",[("echoing","integer"),("echoing","integer")])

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
#guard inspect arithmetic "SELECT arith(1),arith(2)" [arithmetic] ==
  some ("ok",[("arith","integer"),("arith","integer")])
#guard inspect arithmetic "SELECT arith(1),arith(2.5)" [arithmetic] ==
  some ("ok",[("arith","integer"),("arith","numeric")])
#guard inspect arithmetic "SELECT arith(TRUE),arith(2)" [arithmetic] == some ("postgresql.42883",[])
#guard inspect arithmetic "SELECT arith(TRUE),arith(NULL)" [arithmetic] == some ("postgresql.42804",[])

private def direct (sql : String) (defs : List String) : Option (List (Name × String)) := do
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson defs)]
  let schema := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry)]
  let .ok (.query q) := Advanced.parse sql | none
  let ⟨_,d⟩ ← RegisteredTargets.check? schema.compress sql q
  if ok : d.projection.issue = none then
    return (d.columns ok).map fun c => (c.name, UnknownArguments.label c.type.base)
  none

private def paired := "CREATE FUNCTION public.f1(x anyelement) RETURNS anyarray " ++
  "LANGUAGE plpgsql AS $$ BEGIN RETURN ARRAY[x+1,x+2]; END $$"
#guard direct "SELECT f1(42) AS v, f1(4.5) AS v" [paired] ==
  some [("v","integer[]"),("v","numeric[]")]
#guard direct "SELECT public.f1(42)" [paired] == some [("f1","integer[]")]
#guard direct "SELECT f1(42)" [paired,paired] == none
#guard direct "SELECT f1(42), other.f1(42)" [paired] == none
#guard direct "SELECT f1(42)" [paired.replace "public." ""] == none
#guard direct "SELECT f1(42) LIMIT 0" [paired] == none

private def homonym := (declaration "x").replace "echoing" "unnest"
#guard direct "SELECT public.unnest(3)" [homonym] == some [("unnest","integer")]
#guard direct "SELECT unnest(3)" [homonym] == none
#guard direct "SELECT public.unnest(3), unnest(3)" [homonym] == none
#guard direct "SELECT public.unnest(3)" [homonym, homonym] == none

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

/-- Standalone queries supply their own typed clauses. The installation
is the only source of the candidate and the body. -/
private def fromQuery (sql : String) (defs : List String := installed) :
    Option (String × List (Name × String)) := do
  let registry := Json.mkObj [("searchPath",toJson ["pg_catalog","public"]),("definitions",toJson defs)]
  let schema := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry)]
  let .ok (.query q) := Advanced.parse sql | none
  let ⟨_,_,d⟩ ← RegisteredRange.check? schema.compress sql q
  if let some issue := d.issue then return (issue.code,[])
  return ("ok",d.columns.map fun c => (c.name, UnknownArguments.label c.type.base))

#guard fromQuery "SELECT x FROM echoing(2) WITH ORDINALITY AS t(x,k) WHERE x IS NOT NULL ORDER BY k" ==
  some ("ok",[("x","integer")])
#guard fromQuery "SELECT x, count(*) n FROM echoing(1) AS t(x) GROUP BY x" ==
  some ("ok",[("x","integer"),("n","bigint")])
#guard fromQuery "SELECT x, count(*) FROM echoing(1) AS t(x)" == some ("postgresql.42803",[])
#guard fromQuery "SELECT * FROM public.unnest(3) AS t(x) ORDER BY x FETCH FIRST 1 ROW WITH TIES" [homonym] ==
  some ("ok",[("x","integer")])
#guard fromQuery "SELECT * FROM unnest(3) AS t(x) ORDER BY x" [homonym] == none
#guard fromQuery "SELECT * FROM echoing(3) AS t(x) ORDER BY x" [declaration "x",declaration "x"] == none
#guard fromQuery "SELECT * FROM echoing(3) AS t(x) ORDER BY x" [other] == none
#guard fromQuery "SELECT * FROM missing.echoing(3) AS t(x) ORDER BY x" == none
#guard fromQuery "SELECT * FROM echoing(3) AS t(x) CROSS JOIN echoing(4) AS u(y)" == none
#guard fromQuery "SELECT * FROM echoing(3) AS t(x) UNION SELECT 1" == none
#guard fromQuery "SELECT x FROM arith(2147483647) AS t(x) WHERE false" [arithmetic] ==
  some ("ok",[("x","integer")])
#guard fromQuery "SELECT x FROM arith(2147483647) AS t(x) LIMIT 0" [arithmetic] ==
  some ("ok",[("x","integer")])
#guard fromQuery "SELECT x FROM arith(2147483647) AS t(x) ORDER BY x" [arithmetic] ==
  some ("postgresql.22003",[])
#guard fromQuery "SELECT x FROM arith(2147483647) AS t(x) WHERE absent" [arithmetic] ==
  some ("postgresql.42703",[])
#guard fromQuery "SELECT * FROM arith(true)" [arithmetic] == some ("postgresql.42883",[])

example (v : RegisteredRange.Valid q b cols)
    (needed : v.clauses.skips q.installed.routine = false)
    (entered : nullInputAction? q.installed.routine v.flags = some .enterBody) :
    Certificate .basicV37 [] q.installed.routine (b.caller v.types) :=
  v.entered needed entered

private def outRecord :=
  "CREATE FUNCTION public.dup_strict(i anyelement, OUT j anyelement, OUT k anyarray) " ++
  "LANGUAGE plpgsql STRICT AS $$BEGIN j:=i; k:=ARRAY[j,j]; END$$"

private def targetVerdict (definition sql : String) : Option String := do
  let registry := Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson [definition])]
  let schema := Json.mkObj [("tables",.arr #[]),("routineRegistry",registry)]
  let .ok (.query q) := Advanced.parse sql | none
  let ⟨_,d⟩ ← RegisteredTargets.check? schema.compress sql q
  return (d.projection.issue.map (·.code)).getD "ok"

#guard direct "SELECT public.arrays(1,2)" [packed] == some [("arrays","integer[]")]
#guard targetVerdict packed "SELECT public.arrays()" == some "postgresql.42883"
#guard targetVerdict packed "SELECT arrays(1), arrays(VARIADIC ARRAY[1])" == none
#guard direct "SELECT arith(x => 1)" [arithmetic] == some [("arith","integer")]
#guard targetVerdict arithmetic "SELECT arith(x => true)" == some "postgresql.42883"
#guard targetVerdict arithmetic "SELECT arith(missing => 1)" == some "postgresql.42883"
#guard targetVerdict arithmetic "SELECT arith(x => 1), arith(2)" == none
#guard direct "SELECT public.dup_strict(1) AS pair" [outRecord] == some [("pair","record")]
#guard direct "SELECT public.dup_strict(i => 1)" [outRecord] == some [("dup_strict","record")]
#guard direct "SELECT public.dup_strict(NULL::integer[]) AS skipped" [outRecord] == some [("skipped","record")]
#guard targetVerdict outRecord "SELECT public.dup_strict(ARRAY[1])" == some "postgresql.42704"
#guard direct "SELECT public.dup_strict(i => NULL::integer[])" [outRecord] == some [("dup_strict","record")]
#guard targetVerdict outRecord "SELECT public.dup_strict(i => ARRAY[1])" == some "postgresql.42704"
#guard targetVerdict outRecord "SELECT dup_strict(1), dup_strict(2)" == none

end SQLean.Tests.VisibleInvocation
