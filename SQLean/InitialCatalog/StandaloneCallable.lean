import Lean.Data.Json
import SQLean.InitialCatalog.Callable

/-! A public self-commutator over two dates, and ordinary text
aggregates with a catalog sort operator. Close only the signatures used
below. The projected rows are not a reusable pg_proc or pg_operator. -/
namespace SQLean.InitialCatalog.StandaloneCallable
open Advanced CallableDefinitionContract
open Lean (Json toJson)

private def dateType : Ty :=
  ⟨1082,"pg_catalog","date","b",true,true,true,true,some 1182,false,4,true,"i"⟩
private def difference : Proc :=
  ⟨1140,"pg_catalog","date_mi",[1082,1082],23,"f",false,"i",true,true,true⟩
private def smaller : Proc :=
  ⟨459,"pg_catalog","text_smaller",[25,25],25,"f",false,"i",true,true,true⟩

private def inventory (target : Name) (op : Bool) : State :=
  let s := Callable.initial
  let c := s.objects.catalog
  let f := if op then difference else smaller
  let catalog := {c with
    types := if op then dateType :: c.types else c.types
    closedTypes := if op then "date" :: c.closedTypes else c.closedTypes
    functions := f :: c.functions
    closedFunctions := (f.name :: target :: c.closedFunctions).eraseDups}
  {s with objects := {s.objects with catalog, closedOperators := if op then [target] else []}
          strictFunctions := f.oid :: s.strictFunctions}

inductive Row where
  | distance (entry : Op)
  | sorted (name : Name) (entry : AggregateRow) (sort : Nat)
  deriving BEq

private def op? (path : List Name) (opts : List DefinitionOption) : Option Row := do
  let s := inventory "<->" true
  let .ok obj := names s path | none
  guard (legal s && obj.name == "<->" && obj.schema.all (· == "public") &&
    (opts.map (·.name)).Nodup && opts.length == 4)
  -- No pg_catalog operator <-> has date operands on both sides.
  for o in opts do
    let .ok ref := refOption s o | none
    match o.name with
    | "leftarg" | "rightarg" => guard (ref.name == "date" && ref.schema.all (· == "pg_catalog"))
    | "procedure" | "function" => guard (ref.name == "date_mi" && ref.schema.all (· == "pg_catalog"))
    | "commutator" => guard (ref.name == obj.name && ref.schema.all (· == "public"))
    | _ => none
  let .ok after := operator s obj opts | none
  guard (legal after)
  let [row] := after.objects.operators | none
  guard (row.left == 1082 && row.right == 1082 && row.result == 23 && row.commutator == row.oid)
  return .distance row

/-- Resolve SORTOP separately after the ordinary transition and
combination functions. The binary text comparison returns bool. -/
private def sorted? (path : List Name) (decl : AggregateDeclaration) (opts : List DefinitionOption) :
    Option Row := do
  let .ok obj := names Callable.initial path | none
  guard (ConversionContract.nameOk obj.name && obj.schema.all (· == "public") &&
    (opts.map (·.name)).Nodup && (decl matches .arguments [_] none))
  let s := inventory obj.name false
  guard (legal s)
  for o in opts do
    match o.name with
    | "sfunc" | "combinefunc" =>
      let .ok f := refOption s o | none
      guard (f.name == "text_smaller" && f.schema.all (· == "pg_catalog"))
    | "stype" | "parallel" | "sortop" => pure ()
    | _ => none
  let sort ← get opts "sortop"
  let .ok after := aggregate s false obj decl (opts.filter (·.name != "sortop")) | none
  let [row] := after.aggregateRows | none
  guard (legal after && row.trans == 459 && row.stateType == 25 &&
    after.objects.catalog.functions.any (fun f => f.oid == row.oid && f.args == [25] && f.result == 25))
  let .ok key := refOption s sort | none
  guard (key.name == "<" && key.schema.all (· == "pg_catalog"))
  return .sorted obj.name row 664

def resolve : CallableDefinition → Option Row
  | .operator path opts => op? path opts
  | .aggregate false path decl opts => sorted? path decl opts
  | _ => none

structure Certificate (cmd : CallableDefinition) where
  row : Row
  selected : resolve cmd = some row

def check? (reason : String) (cmd : CallableDefinition) : Option (Certificate cmd) := do
  guard (reason == "callable_definition.coverage")
  match h : resolve cmd with
  | some row => return ⟨row,h⟩
  | none => none

theorem Certificate.unique {cmd} (a b : Certificate cmd) : a.row = b.row :=
  Option.some.inj (a.selected.symm.trans b.selected)

def Certificate.rule (c : Certificate cmd) : String := match c.row with
  | .distance _ => "date-difference"
  | .sorted .. => "text-sort"

def Certificate.report (c : Certificate cmd) : Json :=
  let fields := match c.row with
    | .distance row => [("name",toJson row.name), ("operands",toJson [row.left,row.right]),
        ("result",toJson row.result), ("procedure",toJson difference.oid),
        ("selfCommutator",toJson (row.commutator == row.oid))]
    | .sorted n a sort => [("name",toJson n), ("input",toJson (25 : Nat)), ("stateType",toJson a.stateType),
        ("transition",toJson a.trans), ("combine",toJson a.combine), ("parallel",toJson a.parallel),
        ("sortOperator",toJson sort)]
  Json.mkObj (("rule",toJson c.rule) :: ("schema",toJson "public") :: fields)

def conditions := Callable.conditions ++
  ["The stock catalog has the exact immutable scalar support signatures date_mi(date,date) and text_smaller(text,text). The text less-than operator is OID 664 and no stock <-> matches two dates. No existing public definitions, concurrent DDL, hooks or event triggers. The result projects only the new registration."]

end SQLean.InitialCatalog.StandaloneCallable
