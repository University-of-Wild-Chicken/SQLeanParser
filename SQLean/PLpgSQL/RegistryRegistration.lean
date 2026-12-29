import SQLean.RoutineContract.ConcreteInvocation
import SQLean.PLpgSQL.DynamicEntry
import SQLean.PLpgSQL.PolymorphicEntry

/-! A complete singleton registry describes the installed declaration, not
a conflicting pre-existing pg_proc row. Reconstruct the preceding empty
namespace under an explicit installation premise. Validate both the input
declaration and the registry spelling independently against that same
snapshot. The caller has its own path and its own outcome. -/
namespace SQLean.PLpgSQL.RegistryRegistration
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open RoutineContract.ConcreteInvocation
open Lean (Json toJson)

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- Parsing a registry entry alone cannot show that its PL/pgSQL literal
compiles. Both spellings must pass the PostgreSQL grammar, reduction checks,
typed parser, validator and signature checks. -/
structure Compilation (src : String) (r : Routine) (s : State) where
  syntaxTree : PostgresGrammar.Parsed src
  raw : PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree = none
  outer : Advanced.parse src = .ok (.routine r)
  registered : RegisteredPL src r (some s)
  accepted : registerPL src r (some s) [] 1024 outer = .ok registered
  enabled : registered.registration.before.checkFunctionBodies = true

def Compilation.row (c : Compilation src r s) := c.registered.registration.certificate.row

theorem Compilation.compiled (c : Compilation src r s) :
    Nonempty (StoredPLDefinition src r c.registered.definition (some s) c.row.source) :=
  c.registered.compiled c.enabled

theorem Compilation.signature (c : Compilation src r s) :
    LanguageRoutineContract.signature s c.registered.definition =
      .ok (c.row.args,c.row.result,c.row.setResult) := by
  have types := c.registered.registration.certificate.types
  exact (congrArg (fun state => LanguageRoutineContract.signature state c.registered.definition)
    (Option.some.inj c.registered.registration.supplied)).trans types

private def compile? (s : State) (parsed : Advanced.parse src = .ok (.routine r)) :
    Option (Compilation src r s) := do
  let tree ← (PostgresGrammar.parse src).toOption
  if raw : PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree = none then
    match accepted : registerPL src r (some s) [] 1024 parsed with
    | .ok reg =>
      if enabled : reg.registration.before.checkFunctionBodies = true then
        return ⟨tree,raw,parsed,reg,accepted,enabled⟩
      none
    | _ => none
  none

/-- ConcreteInvocation certifies the entire singleton registry and its
typed lookup. Read that same entry again as source, without substituting
the current CREATE or dropping its qualification. -/
private def definition? (doc : Json) : Option String := do
  let registry ← (doc.getObjVal? "routineRegistry").toOption
  let [src] ← (registry.getObjValAs? (List String) "definitions").toOption | none
  return src

structure Certificate (src : String) (r : Routine) (doc : Json) where
  entry : PolymorphicEntry.Witness r
  caller : String
  selection : Selection r doc caller
  lookup : Witness doc caller selection.base.request
  selected : selection.witness = some lookup
  site : DynamicEntry.Installation
  state : State
  actual : Compilation src r state
  initial : DynamicEntry.environment? actual.registered.definition = some (site,state)
  vacant : state.existing = []
  named : actual.row.name = r.name
  destination : actual.row.schema = namespaceOf r
  stored : String
  supplied : definition? doc = some stored
  declared : Routine
  matching : (declared == lookup.installed) = true
  registry : Compilation stored declared state
  sameProgram : (actual.registered.block == registry.registered.block) = true
  sameRow : actual.row = {registry.row with source := actual.row.source}

def Certificate.installed (c : Certificate src r doc) := c.actual.registered

/-- The descriptor and program are bound to one candidate even when its
argument list or deferred SQL fails at the independent invocation stage. -/
theorem Certificate.identity (c : Certificate src r doc) :
    c.actual.row.toIdentity = c.registry.row.toIdentity ∧
    CallContract.visibleNamed c.lookup.registry c.selection.base.request.cmd =
      [c.lookup.installed] := by
  have same := congrArg ProcRow.toIdentity c.sameRow
  exact ⟨same,c.lookup.visible.2⟩

theorem Certificate.literals (c : Certificate src r doc) :
    PostgresGrammar.quotedRoutineLiteral? src = some c.actual.row.source ∧
    PostgresGrammar.quotedRoutineLiteral? c.stored = some c.registry.row.source :=
  ⟨c.actual.registered.extracted,c.registry.registered.extracted⟩

/-- The catalog key cannot be occupied before this creation. -/
theorem Certificate.fresh (c : Certificate src r doc) :
    c.actual.row.toIdentity ∉ c.state.existing := by
  simp [c.vacant]

private def checkDefinition? (src : String) (doc : Json) :
    Option ((r : Routine) × Certificate src r doc) := do
  let caller ← (doc.getObjValAs? String "routineNamedCall").toOption
  match parsed : Advanced.parse src, header : Advanced.quotedRoutineHeader? src with
  | .ok (.routine r), some d =>
    let entry ← PolymorphicEntry.certify r
    let selection ← select? r doc caller
    let ⟨lookup,selected⟩ ← selection.witness.attach
    let ⟨(site,s),environment⟩ ← (DynamicEntry.environment? d).attach
    guard (namespaceOf r != s.actor && s.temporarySchema.isNone)
    let actual ← compile? s parsed
    let ⟨vacant⟩ ← requireProof (s.existing = [])
    let ⟨named⟩ ← requireProof (actual.row.name = r.name)
    let ⟨dest⟩ ← requireProof (actual.row.schema = namespaceOf r)
    let ⟨stored,supplied⟩ ← (definition? doc).attach
    match second : Advanced.parse stored with
    | .ok (.routine declared) =>
      let ⟨same⟩ ← requireProof ((declared == lookup.installed) = true)
      let registry ← compile? s second
      let ⟨program⟩ ← requireProof ((actual.registered.block == registry.registered.block) = true)
      let ⟨row⟩ ← requireProof (actual.row = {registry.row with source := actual.row.source})
      have aligned := Option.some.inj (actual.registered.header.symm.trans header)
      return ⟨r,entry,caller,selection,lookup,selected,site,s,actual,by rw [aligned]; exact environment,
        vacant,named,dest,stored,supplied,declared,same,registry,program,row⟩
    | _ => none
  | _,_ => none

def check? (schema source : String) :
    Option ((r : Routine) × Certificate source r ((Json.parse schema).toOption.getD .null)) :=
  checkDefinition? source ((Json.parse schema).toOption.getD .null)

def Certificate.json (c : Certificate src r doc) : Json :=
  Json.mkObj [("site",toJson c.site.label),("schema",toJson c.actual.row.schema),
    ("name",toJson c.actual.row.name),("compiled",toJson true),("registryCompiled",toJson true),
    ("validatorOid",toJson c.installed.registration.certificate.lang.validator),
    ("creationPath",toJson c.state.searchPath),("callerPath",toJson c.lookup.registry.searchPath),
    ("candidateCount",toJson c.lookup.registry.definitions.length)]

def Certificate.conditions (c : Certificate src r doc) : List String :=
  ["PostgreSQL 16.15 bootstrap role sqlean_test, stock catalog, trusted PL/pgSQL and its validator, check_function_bodies on and default search path at creation. No conflicting objects, event triggers or concurrent changes.",
   "The supplied routineRegistry is the complete user routine inventory after installation. The registry spelling and the input compile independently to the same program and catalog attributes. Each stores its own AS literal. The caller is checked separately.",
   "The destination schema " ++ c.actual.row.schema ++ " exists, is initially empty and permits creation. The caller path applies after creation."]

end SQLean.PLpgSQL.RegistryRegistration
