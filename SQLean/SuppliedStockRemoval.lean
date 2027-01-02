import SQLean.SuppliedTargets
import SQLean.InitialCatalog.RoutineLookup
import SQLean.PostgresGrammar.TypedModes.SystemTypes
import SQLean.RoutineContract.Polymorphic

/-! DROP FUNCTION and DROP PROCEDURE bind the exact pg_proc input identity. Polymorphic
pseudo-types are themselves input OIDs here. There is no call-site type
inference, default insertion or expansion of variadic arguments. -/
namespace SQLean.SuppliedStockRemoval
open Advanced RoutineDropContract.Prerequisites
open Lean (Json toJson)

def conditions := [
  "The caller has USAGE on pg_catalog and public. Stock PostgreSQL 16.15 pg_catalog precedes public, with no temporary type shadowing these inputs or additional pg_catalog overloads of the selected name.",
  "The supplied empty registry accounts for all public pg_proc entries for the selected name, including aggregates and extension members. Concurrent changes, hooks and event triggers are external."]

def emptyRegistry : CallContract.Registry := ⟨["public"],[],none⟩

/-- Require the exact empty registry, even with zero supplied tables.
For nonempty tables retain the existing supplied-target checks, including
environment validity and public visibility. -/
def inventory (source : String) : Bool := Id.run do
  let .ok doc := Json.parse source | return false
  let .ok rows := doc.getObjVal? "tables" | return false
  let reg := CallContract.registryJson emptyRegistry emptyRegistry []
  unless doc == Json.mkObj [("tables",rows),("routineRegistry",reg)] do return false
  return rows == Json.arr #[] || (SuppliedTargets.context? source).isSome

structure Signature where
  name : Name
  types : List DataType
  inputOids : List Nat

def Signature.json (s : Signature) : Json :=
  Json.mkObj [("name",toJson s.name),("inputOids",toJson s.inputOids)]

private def input? (a : RoutineTargetArg) (last : Bool) : Option (DataType × Nat) := do
  guard (a.name.all RoutineContract.exactIdentifier)
  let .named t := a.type | none
  guard (!t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty)
  let (schema,n) ← ConversionContract.typeName t.base.name
  guard (schema.all (· == "pg_catalog"))
  guard ((RoutineContract.polyType? t.base).isSome ||
    ["record","internal","cstring","oid","regclass","bool","text","int4","int8","float8"].contains n)
  guard (a.mode == .input || a.mode == .unspecified ||
    (last && a.mode == .variadic && ["anyarray","anycompatiblearray"].contains n))
  let oid ← PostgresGrammar.TypedModes.SystemTypes.oid? ⟨"pg_catalog",n⟩
  return (t.base,oid)

/-- Leave purely scalar signatures with the existing registry rules.
Named catalog aliases such as int4 can also occur in written IN forms. -/
private def namedStock (t : DataType) : Bool :=
  match t.name with
  | .named _ n => n != "bool" && n != "text"
  | _ => false

/-- OUT-only arguments are not part of the stored input vector. Check
their syntax here, then drop them before assigning OIDs. INOUT contributes
one input, and VARIADIC integer[] contributes the array OID exactly once. -/
private def explicitModes (args : List RoutineTargetArg) : Bool :=
  args.any (fun a => a.mode == .inout || a.mode == .output || a.mode == .variadic) &&
  args.any (·.mode != .output) &&
  args.zipIdx.all fun (a,i) => Id.run do
    let .named t := a.type | return false
    unless a.name.all RoutineContract.exactIdentifier && !t.setOf &&
        !t.arrayKeyword && t.base.modifiers.isEmpty do return false
    if a.mode == .variadic then
      return i + 1 == args.length && t.base.name == .int && t.bounds == [none]
    return t.bounds.isEmpty && (t.base.name == .int || (a.mode == .output && t.base.name == .text))

private def modeInput? (a : RoutineTargetArg) : Option (DataType × Nat) := do
  let .named t := a.type | none
  let n := if a.mode == .variadic then "_int4" else "int4"
  let oid ← PostgresGrammar.TypedModes.SystemTypes.oid? ⟨"pg_catalog",n⟩
  return (t.lookupType,oid)

def inputs (cmd : RoutineRemoval) : List RoutineTargetArg :=
  (cmd.first.arguments.getD []).filter (·.mode != .output)

def signature? (cmd : RoutineRemoval) : Option Signature := do
  guard (cmd.rest.isEmpty && cmd.first.indirection.isEmpty)
  let n ← match cmd.first.path with
    | [n] | ["public",n] => some n
    | _ => none
  guard (RoutineContract.exactIdentifier n)
  let args ← cmd.first.arguments
  guard (args.length ≤ 100)
  if explicitModes args then
    guard (cmd.kind == .function || cmd.kind == .procedure)
    let bound ← (inputs cmd).mapM modeInput?
    return ⟨n,bound.map Prod.fst,bound.map Prod.snd⟩
  guard (cmd.kind == .function)
  let bound ← args.zipIdx.mapM fun (a,i) => input? a (i + 1 == args.length)
  let types := bound.map Prod.fst
  guard (types.any namedStock)
  return ⟨n,types,bound.map Prod.snd⟩

/-- Check the same OIDs independently with the initial catalog's DROP
resolver. The only admitted built-in homonym is concat, whose single
VARIADIC "any" entry has the stored input vector [2276]. -/
structure Resolution (source : String) (cmd : RoutineRemoval) where
  compact : inventory source = true
  registry : CallContract.decodeState source = .ok (some (emptyRegistry,[]))
  identity : Signature
  bound : signature? cmd = some identity
  exactInputs : (inputs cmd).mapM InitialCatalog.RoutineLookup.inputOid =
    .ok identity.inputOids
  disjoint : identity.name ∉ InitialCatalog.routineNames ∨
    (identity.name = "concat" ∧ identity.inputOids ≠ [2276])
  stock : InitialCatalog.RoutineLookup.missing cmd.first = .ok ()

def resolve? (source : String) (cmd : RoutineRemoval) : Option (Resolution source cmd) := do
  let ⟨s,bound⟩ ← (signature? cmd).attach
  if ok : inventory source then
    match reg : CallContract.decodeState source with
    | .ok (some (⟨["public"],[],none⟩,[])) =>
      match ids : (inputs cmd).mapM InitialCatalog.RoutineLookup.inputOid with
      | .ok os =>
        if exactIds : os = s.inputOids then
          if absent : s.name ∉ InitialCatalog.routineNames ∨
              (s.name = "concat" ∧ s.inputOids ≠ [2276]) then
            match stock : InitialCatalog.RoutineLookup.missing cmd.first with
            | .ok () => return ⟨ok,reg,s,bound,by rw [ids,exactIds],absent,stock⟩
            | _ => none
      | _ => none
    | _ => none
  none

/-- Empty means even a public homonym is impossible. In particular no
approximation of polymorphic type equality in scalar lookup is needed. -/
theorem Resolution.noPublic (r : Resolution source cmd) {reg sql}
    (decoded : CallContract.decodeState source = .ok (some (reg,sql))) :
    ¬ ∃ f ∈ reg.definitions, f.name = r.identity.name := by
  rw [r.registry] at decoded
  cases decoded
  simp [emptyRegistry]

def search (r : Resolution source cmd) : Option Result :=
  lookup emptyRegistry cmd [⟨r.identity.name,some r.identity.types⟩]

structure Transition (r : Resolution source cmd) (hits : List Routine)
    (out : CallContract.Registry) : Prop where
  selected : search r = some (.matched hits)
  deletion : out = after emptyRegistry hits

theorem blocked {r : Resolution source cmd} (miss : search r = some (.reject "42883")) :
    ∀ hits out, ¬ Transition r hits out := by
  intro hits out ok
  have selected := ok.selected
  rw [miss] at selected
  cases selected

inductive Decision (source : String) (cmd : RoutineRemoval) where
  | missing (r : Resolution source cmd) (unguarded : cmd.ifExists = false)
      (miss : search r = some (.reject "42883"))
      (impossible : ∀ hits out, ¬ Transition r hits out)
  | skipped (r : Resolution source cmd) (guarded : cmd.ifExists = true)
      (unchanged : Transition r [] emptyRegistry)

def check? (source : String) (cmd : RoutineRemoval) : Option (Decision source cmd) := do
  let r ← resolve? source cmd
  match h : cmd.ifExists, hit : search r with
  | true, some (.matched []) => return .skipped r h ⟨hit,(unchanged _).symm⟩
  | false, some (.reject "42883") => return .missing r h hit (blocked hit)
  | _, _ => none

def target? : Advanced.Statement → Option RoutineRemoval
  | .dropRoutine cmd => some cmd.asRemoval
  | .routineRemoval cmd => some cmd
  | _ => none

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  cmd : RoutineRemoval
  projected : target? statement = some cmd
  evidence : Decision schema cmd

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok stmt =>
      let ⟨cmd,h⟩ ← (target? stmt).attach
      return ⟨grammar,actions,stmt,parsed,cmd,h,← check? schema cmd⟩
    | .error _ => none
  else none

end SQLean.SuppliedStockRemoval
