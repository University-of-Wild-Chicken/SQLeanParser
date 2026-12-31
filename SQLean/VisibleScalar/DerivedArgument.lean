import SQLean.VisibleScalar.JoinPlan
import SQLean.InitialCatalog.Types

/-! Ordinary fields, anonymous records and results of field-notation
calls can occupy the same position as physical system attributes.
The name alone cannot determine the argument's type or the overload. -/
namespace SQLean.VisibleScalar.Join
open Advanced SelectContract Composition

namespace Argument

inductive Kind where
  | column (name : Name) | record | result
  deriving BEq, DecidableEq

structure Input where
  alias : Name
  depth : Nat
  kind : Kind
  oid : Nat
  collation : Option CollationId := none

structure Fact where
  schema : Name
  stock : Option Nat
  input : Nat
  result : Nat
  aggregate : Bool := false
  deriving BEq, DecidableEq

/-- Resolve stock calls supported on fields of independent subqueries.
For integer ABS use the exact declaration. For the polymorphic routines
consult the unary stock inventory and check the effective pseudo-type.
An unrecognized stock overload is left open. -/
def stock? (name : Name) (oid : Nat) : Option (Option Fact) := do
  if name == "abs" then
    if oid == 2249 then
      guard (RowStock.lookup name).isNone
      return none
    -- A derived SELECT fixes an unadorned string or NULL to text.
    -- Neither text nor bool has an implicit cast to an ABS input.
    if oid == 25 || oid == 16 then return none
    let t ← SystemCall.scalarResult oid
    let [f] := (identityRows name).filter (·.inputs == [t]) | none
    return some ⟨"pg_catalog",some f.oid,oid,← systemScalarOid? f.output,false⟩
  if name == "quote_literal" && oid == 25 then
    let [f] := (exactBuiltinCatalog name).filter (·.inputs == [.text]) | none
    return some ⟨"pg_catalog",some f.oid,25,← systemScalarOid? f.output,false⟩
  if ["count","pg_typeof","quote_literal"].contains name then
    -- The comparison with the text overload is closed here for
    -- boolean, integer, numeric and anonymous record arguments.
    if name == "quote_literal" then guard ([16,20,21,23,1700,2249].contains oid)
    let f ← RowStock.lookup name
    guard (f.input == 2276 || f.input == 2283)
    guard (!f.variadic && (f.kind == .scalar || f.kind == .aggregate))
    return some ⟨"pg_catalog",some f.oid,f.input,f.output,f.kind == .aggregate⟩
  guard (!InitialCatalog.routineNames.contains name)
  return none

/-- An application with a unary ANYELEMENT parameter can consume
RECORD as well as a scalar value. Require a concrete scalar result, a
closed overload set, and no implicit function-style type conversion. -/
def select? (s : Snapshot) (ref : SystemCall.Access) (oid : Nat) : Option (Option Fact) := do
  guard (TableNamespace.idOK ref.name && ref.available s)
  let path := ref.path s
  guard (!s.tables.any (fun t => t.name == ref.name && t.schema.any path.contains))
  guard (!s.declaredRows.any (fun r => r.name == ref.name && path.contains r.schema && r.unary))
  let stock ← if path.contains "pg_catalog" then do
      guard (!InitialCatalog.catalogNames.contains ref.name)
      stock? ref.name oid
    else some none
  let entries ← SystemCall.declarations s ref
  match entries with
  | [] => return stock
  | [entry] =>
    guard (entry.kind == .function && entry.variadic.isNone && entry.inputs == [2283] &&
      entry.defaults == 0 && (SystemCall.scalarResult entry.output).isSome)
    if let some f := stock then
      -- A concrete exact stock match outranks the polymorphic alternative.
      guard (f.input == oid)
      return some f
    return some ⟨entry.schema,none,2283,entry.output,false⟩
  | _ => none

structure Binding (s : Snapshot) where
  ref : SystemCall.Access
  arg : Input
  selected : Option Fact
  checked : select? s ref arg.oid = some selected

theorem Binding.unique {s : Snapshot} (a b : Binding s)
    (same : a.ref = b.ref) (input : a.arg.oid = b.arg.oid) : a.selected = b.selected := by
  have h := a.checked
  rw [same,input,b.checked] at h
  exact (Option.some.inj h).symm

def bind? (s : Snapshot) (ref : SystemCall.Access) (arg : Input) : Option (Binding s) :=
  match checked : select? s ref arg.oid with
  | some _ => some ⟨ref,arg,_,checked⟩
  | none => none

def Binding.outcome {s} (b : Binding s) (inFilter : Bool) : Option (Answer OutputColumn) := do
  let some f := b.selected | return .error "42883"
  if f.aggregate && inFilter then return .error "42803"
  let t ← SystemCall.scalarResult f.result
  let inherited := if t.collatable then b.arg.collation.orElse (fun _ => t.defaultCollation) else none
  let target := if b.ref.toText then ScalarType.text else t
  return .ok {RowField.column target with
    collation := inherited.orElse (fun _ => target.defaultCollation)}

end Argument

inductive CallSite (s : Snapshot) where
  | system (scope : SelectContract.Scope) (binding : SystemCall.Binding s scope)
      (correlationDepth : Option Nat)
  | argument (binding : Argument.Binding s)

def CallSite.name {s} : CallSite s → Name
  | .system _ b _ => b.ref.name
  | .argument b => b.ref.name

def CallSite.aggregate {s} : CallSite s → Bool
  | .system _ b _ => b.aggregate
  | .argument b => b.selected.any (·.aggregate)

abbrev Calls (s : Snapshot) := List (CallSite s)

end SQLean.VisibleScalar.Join
