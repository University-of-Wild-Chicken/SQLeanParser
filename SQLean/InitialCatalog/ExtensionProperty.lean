import SQLean.InitialCatalog.ObjectAlterations
import SQLean.InitialCatalog.RoutineLookup

/-! PARALLEL changes in a stock PostgreSQL 16.15 database. An extension
upgrade script normally runs after installation. Looking up its functions
one command at a time in an empty public schema is a different contract.
Keep the missing-type and missing-routine failures separate. -/
namespace SQLean.InitialCatalog.ExtensionProperty
open Advanced
open ConversionContract (Lookup)
open ObjectAlterations (Stock Change)
open RoutinePropertyContract (Attributes Properties)
open Lean (Json toJson)

/-- Complete overloads by name, with a separate cross-check of each input
and result OID against the generated positional inventory. -/
def stock : List Stock :=
  ⟨"gen_random_uuid",3432,[],2950,"volatile","safe"⟩ :: ObjectAlterations.stock

/-- Unlike the other seven pinned functions the UUID generator is leakproof. -/
def initial (r : Stock) : Attributes :=
  {r.attributes with leakproof := r.oid == 3432}

def addresses : AlterObjectContract.State :=
  {ObjectAlterations.addresses with objects := stock.map Stock.address}

def attributes : RoutinePropertyContract.State := ⟨stock.map initial,[],[]⟩

private def arguments (f : ConversionFunction) : Option (List RoutineTargetArg) :=
  f.arguments.map fun ts => ts.map fun t => ⟨none,.unspecified,.named ⟨t,false,false,[]⟩⟩

/-- A negative name check uses the whole stock inventory. Absence from
the positive projection alone is never a reason to reject. The signature
lookup uses stored OIDs and does not insert expression casts. -/
def resolve (kind : DroppedRoutineKind) (f : ConversionFunction) : Lookup Stock := do
  unless kind == .function || kind == .routine do throw .outside
  let args := arguments f
  if let some code := RoutineLookup.failure ⟨f.schema.toList ++ [f.name],args,[]⟩ then
    throw (.sql code)
  unless f.schema.all (· == "pg_catalog") do throw .outside
  let [r] := stock.filter (·.name == f.name) | throw .outside
  unless r.confirmed do throw .outside
  if let some ts := args then
    let oids ← ts.mapM RoutineLookup.inputOid
    if oids != r.args then throw (.sql "42883")
  let ref := AlterIdentity.routine kind f
  unless AlterObjectContract.signatureOK ref && AlterObjectContract.locationOK addresses ref &&
      AlterObjectContract.visibleCandidates addresses ref == [r.address] &&
      AlterObjectContract.rightKind ref r.address && AlterObjectContract.owns addresses r.address &&
      attributes.attributes.find? (·.oid == r.oid) == some (initial r) do throw .outside
  return r

def change (r : Stock) (level : Name) : Change :=
  ⟨r.name,r.args,r.result,initial r,{initial r with parallelSafety := level}⟩

/-- The ordinary application catalog requires non-pinned OIDs. Use the
same declarative property rule with the resolved stock row instead. -/
inductive Edit : AlterRoutineProperties → Change → Prop where
  | parallel {kind f level r}
      (found : resolve kind f = .ok r)
      (applied : Properties addresses attributes (initial r) [.parallelSafety level]
        (change r level).after) :
      Edit ⟨kind,f,[.parallelSafety level]⟩ (change r level)

theorem Edit.unique (a : Edit cmd x) (b : Edit cmd y) : x = y := by
  cases a
  cases b
  simp_all

theorem Edit.preserves (h : Edit cmd x) :
    {x.after with parallelSafety := x.before.parallelSafety} = x.before := by
  cases h
  rfl

inductive Certificate (cmd : AlterRoutineProperties) where
  | accept (row : Change) (valid : Edit cmd row)
  | reject (code : String) (failed : resolve cmd.kind cmd.identity = .error (.sql code))
      (excluded : ∀ x, ¬ Edit cmd x)

def check? : (cmd : AlterRoutineProperties) → Option (Certificate cmd)
  | ⟨kind,f,[.parallelSafety level]⟩ => do
    if ok : level ∈ ["safe","restricted","unsafe"] then
      match h : resolve kind f with
      | .ok r => return .accept _ (.parallel h (.cons (.parallelSafety ok) .nil))
      | .error (.sql state) => return .reject state h (by intro x hx; cases hx; simp_all)
      | .error .outside => none
    else none
  | _ => none

def Certificate.issue : Certificate cmd → Option String
  | .accept .. => none
  | .reject code .. => some code

def Certificate.unchanged : Certificate cmd → Bool
  | .accept row _ => row.before == row.after
  | .reject .. => false

def Certificate.json (c : Certificate cmd) : Json :=
  let row := match c with | .accept edit _ => toJson edit | .reject .. => Json.null
  Json.mkObj [("name",toJson cmd.identity.name),("schema",toJson cmd.identity.schema),
    ("signatureWritten",toJson cmd.identity.arguments.isSome),("change",row)]

def Certificate.conditions (_ : Certificate cmd) := ObjectAlterations.conditions ++ [
  "Independent PARALLEL edit with an empty public schema, pg_catalog first, stock types and no temporary objects or installed add-ons.",
  "The output compares projected pg_proc attributes only. Physical tuple writes and subsequent extension changes are outside this comparison."]

end SQLean.InitialCatalog.ExtensionProperty
