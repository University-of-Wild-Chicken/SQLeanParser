import SQLean.RoutineContract.TargetList
import SQLean.PLpgSQL.RegistryRegistration

/-! Registration for an installed PL/pgSQL function selected at multiple
target positions or among disjoint user routines. The initial CREATE and
the invocation have different catalogs. The other entries are supplied
at call time. They are neither created nor validated by this CREATE. -/
namespace SQLean.RoutineContract.RegistryTargets
open Advanced ConcreteInvocation LanguageRoutineContract
open PLpgSQL PLpgSQL.RegistryRegistration PostgresScript.PLDefinition
open Lean (Json toJson)

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- Keep the entire submitted registry and caller. A target list must
have concrete resolution witnesses at all positions. In particular no
representative application is synthesized from the declaration. -/
inductive Invocation (r : Routine) (doc : Json) (source : String) where
  | single (s : ConcreteInvocation.Selection r doc source) (seen : s.witness.isSome = true)
  | targets (b : TargetList.Batch r doc source)
      (seen : ∀ x ∈ b.slots, x.selection.witness.isSome = true)

variable {r : Routine} {doc : Json} {caller src : String}

def Invocation.commands : Invocation r doc caller → List ProcedureCall
  | .single s _ => [s.base.request.cmd]
  | .targets b _ => b.slots.map fun x => x.selection.base.request.cmd

private def invocation? (i : ConcreteInvocation.Installation r doc caller) :
    Option (Invocation r doc caller) := do
  if let some s := ConcreteInvocation.select? r doc caller then
    -- Leave singleton callers to the existing registration proof.
    guard (1 < i.registry.definitions.length)
    if seen : s.witness.isSome = true then return .single s seen
    none
  else
    let b ← TargetList.check? r doc caller
    if seen : ∀ x ∈ b.slots, x.selection.witness.isSome = true then return .targets b seen
    none

/-- The registry decoder returns the typed declarations and original
source texts in parallel. Retain the unique text at the selected name,
not a fresh rendering, so that prosrc and compilation remain testable. -/
def matchingSources (r : Routine) (reg : CallContract.Registry) (texts : List String) :=
  ((reg.definitions.zip texts).filter fun p => p.1.name == r.name).map Prod.snd

structure Stored (i : ConcreteInvocation.Installation r doc caller) where
  texts : List String
  decoded : CallContract.decodeState doc.compress = .ok (some (i.registry,texts))
  width : i.registry.definitions.length = texts.length
  source : String
  selected : matchingSources r i.registry texts = [source]

private def stored? (i : ConcreteInvocation.Installation r doc caller) : Option (Stored i) := do
  match decoded : CallContract.decodeState doc.compress with
  | .ok (some (reg,texts)) =>
    have same : reg = i.registry := by
      have h := i.decoded
      simp [CallContract.decodeRegistry,decoded] at h
      exact Option.some.inj (Except.ok.inj h)
    let ⟨width⟩ ← requireProof (i.registry.definitions.length = texts.length)
    match picked : matchingSources r i.registry texts with
    | [source] => return ⟨texts,by rw [← same]; exact decoded,width,source,picked⟩
    | _ => none
  | _ => none

private def compile? (s : State) (parsed : Advanced.parse src = .ok (.routine r)) :
    Option (Compilation src r s) := do
  let tree ← (PostgresGrammar.parse src).toOption
  let ⟨raw⟩ ← requireProof
    (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree = none)
  match accepted : registerPL src r (some s) [] 1024 parsed with
  | .ok reg =>
    let ⟨enabled⟩ ← requireProof (reg.registration.before.checkFunctionBodies = true)
    return ⟨tree,raw,parsed,reg,accepted,enabled⟩
  | _ => none

structure Certificate (src : String) (r : Routine) (doc : Json) where
  entry : PolymorphicEntry.Witness r
  caller : String
  lookup : ConcreteInvocation.Installation r doc caller
  invocation : Invocation r doc caller
  nonempty : invocation.commands ≠ []
  targets : ∀ cmd ∈ invocation.commands, cmd.name = r.name ∧ cmd.schema = some (namespaceOf r)
  site : DynamicEntry.Installation
  state : State
  actual : Compilation src r state
  initial : DynamicEntry.environment? actual.registered.definition = some (site,state)
  vacant : state.existing = []
  named : actual.row.name = r.name
  destination : actual.row.schema = namespaceOf r
  stored : Stored lookup
  declared : Routine
  matching : (declared == lookup.installed) = true
  registry : Compilation stored.source declared state
  sameProgram : (actual.registered.block == registry.registered.block) = true
  sameRow : actual.row = {registry.row with source := actual.row.source}

def Certificate.installed (c : Certificate src r doc) := c.actual.registered

theorem Certificate.identity (c : Certificate src r doc) :
    c.actual.row.toIdentity = c.registry.row.toIdentity ∧
    c.actual.row.toIdentity ∉ c.state.existing := by
  have same := congrArg ProcRow.toIdentity c.sameRow
  exact ⟨same,by simp [c.vacant]⟩

theorem Certificate.literals (c : Certificate src r doc) :
    PostgresGrammar.quotedRoutineLiteral? src = some c.actual.row.source ∧
    PostgresGrammar.quotedRoutineLiteral? c.stored.source = some c.registry.row.source :=
  ⟨c.actual.registered.extracted,c.registry.registered.extracted⟩

/-- The candidate at each call site in the full caller inventory is the
entry whose original text compiled to the submitted program and identity. -/
theorem Certificate.visible (c : Certificate src r doc) (h : cmd ∈ c.invocation.commands) :
    CallContract.visibleNamed c.lookup.registry cmd = [c.lookup.installed] := by
  obtain ⟨name,ns⟩ := c.targets cmd h
  have restrict : CallContract.visibleNamed c.lookup.registry cmd =
      (ConcreteInvocation.matching r c.lookup.registry).filter
        (fun x => x.schema.any [namespaceOf r].contains) := by
    simp [CallContract.visibleNamed,ConcreteInvocation.matching,name,ns,
      List.singleton,List.filter_filter,Bool.and_comm]
  simp [restrict,c.lookup.only,c.lookup.schema]

private def checkDefinition? (src : String) (doc : Json) :
    Option ((r : Routine) × Certificate src r doc) := do
  let caller ← (doc.getObjValAs? String "routineNamedCall").toOption
  match parsed : Advanced.parse src, header : Advanced.quotedRoutineHeader? src with
  | .ok (.routine r), some d =>
    let entry ← PolymorphicEntry.certify r
    let lookup ← ConcreteInvocation.installation? r doc caller
    guard (lookup.registry.definitions.all (·.schema == some (namespaceOf r)))
    let inv ← invocation? lookup
    let ⟨nonempty⟩ ← requireProof (inv.commands ≠ [])
    let ⟨targets⟩ ← requireProof
      (∀ cmd ∈ inv.commands, cmd.name = r.name ∧ cmd.schema = some (namespaceOf r))
    let ⟨(site,s),environment⟩ ← (DynamicEntry.environment? d).attach
    guard (namespaceOf r != s.actor && s.temporarySchema.isNone)
    let actual ← compile? s parsed
    let ⟨vacant⟩ ← requireProof (s.existing = [])
    let ⟨named⟩ ← requireProof (actual.row.name = r.name)
    let ⟨dest⟩ ← requireProof (actual.row.schema = namespaceOf r)
    let stored ← stored? lookup
    match second : Advanced.parse stored.source with
    | .ok (.routine declared) =>
      let ⟨same⟩ ← requireProof ((declared == lookup.installed) = true)
      let registry ← compile? s second
      let ⟨program⟩ ← requireProof ((actual.registered.block == registry.registered.block) = true)
      let ⟨row⟩ ← requireProof (actual.row = {registry.row with source := actual.row.source})
      have aligned := Option.some.inj (actual.registered.header.symm.trans header)
      return ⟨r,entry,caller,lookup,inv,nonempty,targets,site,s,actual,by rw [aligned]; exact environment,
        vacant,named,dest,stored,declared,same,registry,program,row⟩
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
    ("candidateCount",toJson (ConcreteInvocation.matching r c.lookup.registry).length),
    ("targetCount",toJson c.invocation.commands.length),
    ("otherRoutineNames",toJson ((c.lookup.registry.definitions.filter (·.name != r.name)).map (·.name)))]

def Certificate.conditions (c : Certificate src r doc) : List String :=
  ["PostgreSQL 16.15 bootstrap role sqlean_test, stock catalog, trusted PL/pgSQL and its validator, check_function_bodies on and default search path at creation. No conflicting objects, event triggers or concurrent changes.",
   "The destination schema " ++ c.actual.row.schema ++ " exists, is initially empty and permits creation. The submitted and stored spellings compile independently to the same program and catalog attributes. Each stores its own AS literal.",
   "After creation, supply the other disjoint routines in the same schema as installed. Their validation is external. The complete routineRegistry and caller search path apply at invocation. The caller is checked separately."]

end SQLean.RoutineContract.RegistryTargets
