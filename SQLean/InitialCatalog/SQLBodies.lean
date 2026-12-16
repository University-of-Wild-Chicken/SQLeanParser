import SQLean.InitialCatalog.ExtensionSQL
import SQLean.InitialCatalog.FunctionInventory
import SQLean.InitialCatalog.SystemRelations
import SQLean.RoutineContract.Checker

/-! Definition-time SQL analysis with a closed initial search path.
A projected RECORD shape witnesses the body without assigning a descriptor
to every caller. A dependency on a missing SQL function is diagnosed
before any return conversion or evaluation of the new function. -/
namespace SQLean.InitialCatalog.SQLBodies
open Advanced SelectContract RoutineContract
open Lean (Json toJson)

structure Signature where
  inputs : List Nat
  result : Nat
  many : Bool

def signature? (r : Routine) : Option Signature := do
  guard (r.schema.all (· == "public") && !r.replace && TableNamespace.idOK r.name &&
    !routineNames.contains r.name && !catalogNames.contains r.name &&
    r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments.length ≤ 100 && signatureNamesValid r && r.arguments.all (fun a =>
      a.mode == .input && a.name.all TableNamespace.idOK && a.type.modifiers.isEmpty))
  let state ← initialRoutineState []
  let (inputs,result,many) ← (LanguageRoutineContract.signature state (PostgresScript.inlineHeader r)).toOption
  return ⟨inputs,result,many⟩

private def absent? (r : Routine) (s : Signature) : Option Name := do
  guard (r.properties.isEmpty && s.inputs == [23] && s.result == 23 && !s.many)
  let .directReturn (.call [target] [.parameter (.numbered 1)]) := r.body | none
  -- A single argument may also invoke a type conversion. A recursive
  -- identity must not be rejected by consulting just the old catalog.
  guard (TableNamespace.idOK target && target != r.name &&
    !routineNames.contains target && !catalogNames.contains target)
  return target

private def simpleInput (inputs : List Nat) : Advanced.Expr → Option Nat
  | .parameter (.numbered i) => do
    guard (i > 0)
    inputs[i-1]?
  | .literal (.int n) => if 0 ≤ n && n ≤ 2147483647 then some 23 else none
  | .literal (.bool _) => some 16
  | .cast (.literal (.text _)) ⟨.text,[]⟩ => some 25
  | _ => none

/-- Obtain a descriptor from the final SELECT. Its expression types
and coercions are checked again by the general SQL routine judgment. -/
def shape? (r : Routine) (s : Signature) : Option (List OutputColumn) := do
  guard (anonymousSqlRecord r && s.result == 2249 &&
    r.properties.all (fun p => p matches .strict _ | .volatility _ | .parallelSafety _))
  let .quoted [.query ⟨.select ⟨items,none,predicate,[],none,false,[]⟩,[],false,[],none,none,[],false⟩] := r.body | none
  guard (predicate.all (fun p => p matches .literal (.bool _)) && !items.isEmpty && items.length ≤ 1600)
  items.zipIdx.mapM fun (item,i) => do
    let .expression e _ := item | none
    let ty ← FunctionInventory.scalar (← simpleInput s.inputs e)
    return ⟨"field" ++ toString (i+1),⟨ty,true⟩,ty.defaultCollation⟩

def witness (fields : List OutputColumn) : PLpgSQL.Caller := {expectedRecord := some fields}

/-- In the stock search path, a pg_catalog qualification resolves the
same ordinary text type. Retain every other argument and body field. -/
def normalize? (r : Routine) (s : Signature) : Option Routine := do
  guard (s.inputs == [25] && s.result == 23 && !s.many && r.properties.isEmpty)
  let [⟨n,⟨.named (some "pg_catalog") "text",[]⟩,.input⟩] := r.arguments | none
  let .directReturn (.literal (.int i)) := r.body | none
  guard (0 ≤ i && i ≤ 2147483647)
  return {r with arguments := [⟨n,⟨.text,[]⟩,.input⟩]}

private def ref (name : Name) := Advanced.Expr.column none name none

/-- A sole text-array parameter supplies a stock table function. Both
array members of jsonb_build_array and the sort key must be bound text
columns. Explicit C collation gives an ordering, and the aggregate and
empty-array fallback have exactly the same type. -/
def options? (r : Routine) (s : Signature) : Option (List (Name × Nat)) := do
  guard (s.inputs == [1009] && s.result == 3802 && !s.many && (functionBehavior r).isOk &&
    r.properties.all (fun p => p matches .volatility _ | .strict _ | .parallelSafety _))
  let [⟨some arg,_,_⟩] := r.arguments | none
  let .quoted [.query q] := r.body | none
  let .select sel := q.body | none
  let [.expression (.coalesce [.pgScalar (.orderedCall ["jsonb_agg"] [none] [sort])
        [.call ["jsonb_build_array"] [.column none a none,.column none b none],
         .collate (.column none key none) ["C"]],fallback]) label] := sel.items | none
  let [f] := FunctionInventory.signatures.filter (·.name == "pg_options_to_table") | none
  guard (f.oid == 2289 && f.inputs == s.inputs && f.returnsSet && f.result == 2249 &&
    [a,b,key].all (fun n => f.outputs.lookup n == some 25) && sort == {} &&
    fallback == .cast (.literal (.text "[]")) ⟨.jsonb,[]⟩)
  let src := Advanced.From.rangeFunction (.call [f.name] [ref arg]) none [] false false
  guard (q == {body := .select {items := sel.items, source := some src}} && label.all TableNamespace.idOK)
  return f.outputs

/-- Validate an inline scalar query with one positional OID argument.
The input descriptor suffices to check the null test. No catalog row
values, privileges of a future caller or result cardinality are read. -/
def catalogPredicate? (r : Routine) (s : Signature) : Option (Name × Name) := do
  guard (s.inputs == [26] && s.result == 16 && !s.many &&
    r.arguments.all (·.name.isNone) && r.properties ==
      [.volatility "stable", .security true, .config (.set "search_path" "pg_catalog")])
  let .directReturn (.scalarQuery q) := r.body | none
  let .select sel := q.body | none
  let some (.table table none [] ns) := sel.source | none
  let [.expression (.isNull (.column none field none) _) none] := sel.items | none
  let [rel] := SystemRelations.descriptors.filter (·.name == table) | none
  guard (ns.all (· == "pg_catalog") && rel.kind == "r" &&
    rel.fields.any (fun f => f.name == field && f.oid == 25) &&
    rel.fields.any (fun f => f.name == "oid" && f.oid == 26))
  let test := Advanced.Expr.binary .eq (ref "oid") (.parameter (.numbered 1))
  guard (q == {body := .select {items := sel.items, source := sel.source, whereClause := some test}})
  return (table,field)

inductive Rule (r : Routine) (s : Signature) where
  | missing (name : Name) (lookup : absent? r s = some name)
  | record (fields : List OutputColumn) (shape : shape? r s = some fields)
      (body : RoutineContract.Certificate .basicV37 [] r (witness fields))
  | normalized (equiv : Routine) (normalized : normalize? r s = some equiv)
      (body : RoutineContract.Certificate .basicV37 [] equiv {})
  | aggregate (columns : List (Name × Nat)) (checked : options? r s = some columns)
  | predicate (table field : Name) (checked : catalogPredicate? r s = some (table,field))

structure Certificate (r : Routine) where
  signature : Signature
  declared : signature? r = some signature
  rule : Rule r signature

def check? (r : Routine) : Option (Certificate r) := do
  match typed : signature? r with
  | none => none
  | some s =>
    match h : absent? r s with
    | none => pure ()
    | some n =>
      return ⟨s,typed,.missing n h⟩
    match h : shape? r s with
    | none => pure ()
    | some cs =>
      let proof ← (RoutineContract.check .basicV37 [] r 1024 (witness cs)).toOption
      return ⟨s,typed,.record cs h proof.down⟩
    match h : normalize? r s with
    | none => pure ()
    | some reduced =>
      let proof ← (RoutineContract.check .basicV37 [] reduced 1024).toOption
      return ⟨s,typed,.normalized reduced h proof.down⟩
    match h : options? r s with
    | none => pure ()
    | some columns =>
      return ⟨s,typed,.aggregate columns h⟩
    match h : catalogPredicate? r s with
    | none => pure ()
    | some (table,field) =>
      return ⟨s,typed,.predicate table field h⟩
    none

def Certificate.failure? {r : Routine} (c : Certificate r) : Option Name :=
  match c.rule with
  | .missing n _ => some n
  | _ => none

def Certificate.info {r : Routine} (c : Certificate r) : Json :=
  let more := match c.rule with
    | .missing n _ => [("unresolved",toJson n)]
    | .record fields .. => [("recordArity",toJson fields.length)]
    | .normalized .. => [("inputNamespace",toJson "pg_catalog")]
    | .aggregate columns _ => [("rangeColumns",toJson (columns.map Prod.fst))]
    | .predicate table field _ => [("relation",toJson table),("field",toJson field)]
  Json.mkObj ([("arguments",toJson c.signature.inputs),("result",toJson c.signature.result),
    ("returnsSet",toJson c.signature.many)] ++ more)

end SQLean.InitialCatalog.SQLBodies
