import SQLean.RoutineContract.RegistryTargets

/-! A standalone SELECT has no CREATE text to use as the candidate.
Take the original definition from the supplied registry, check its
literal, and resolve every application in the submitted query. -/
namespace SQLean.RoutineContract.RegisteredTargets
open Advanced SelectContract ConcreteInvocation
open PLpgSQL.RegistryRegistration
open Lean (Json toJson)

variable {r : Routine} {doc : Json} {src query : String}

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- SQL bodies have a deferred parse judgment. PL/pgSQL also needs
the compiled block from the stored literal. The installation premises
of the standalone query are independent of the caller's argument types. -/
inductive Program (src : String) (r : Routine) where
  | sql (parsed : Advanced.parse src = .ok (.routine r))
      (syntaxTree : PostgresGrammar.Parsed src)
      (raw : PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree = none)
      (verified : (NamedArguments.sqlSource? src r).isSome = true)
  | pl (entry : PLpgSQL.PolymorphicEntry.Witness r)
      (site : PLpgSQL.DynamicEntry.Installation) (s : LanguageRoutineContract.State)
      (compiled : Compilation src r s)
      (env : PLpgSQL.DynamicEntry.environment? compiled.registered.definition = some (site,s))

private def program? (parsed : Advanced.parse src = .ok (.routine r)) : Option (Program src r) := do
  if sql : (NamedArguments.sqlSource? src r).isSome = true then
    let tree ← (PostgresGrammar.parse src).toOption
    let ⟨clean⟩ ← requireProof
      (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree = none)
    return .sql parsed tree clean sql
  let entry ← PLpgSQL.PolymorphicEntry.certify r
  match header : Advanced.quotedRoutineHeader? src with
  | none => none
  | some h =>
    let ⟨(site,s),env⟩ ← (PLpgSQL.DynamicEntry.environment? h).attach
    let compiled ← RegistryTargets.compile? s parsed
    have same := Option.some.inj (compiled.registered.header.symm.trans header)
    return .pl entry site s compiled (by rw [same]; exact env)

/-- Keep the original registry entry and source text paired, even
with extra disjoint names. Require the same candidate at each target. -/
structure Installed (doc : Json) (query : String) where
  routine : Routine
  lookup : Installation routine doc query
  stored : RegistryTargets.Stored lookup
  exactSource : (lookup.installed == routine) = true
  program : Program stored.source routine

structure Decision (doc : Json) (query : String) extends Installed doc query where
  projection : TargetList.Projection 1 routine doc query
  picked : ∀ x ∈ projection.slots, x.selection.base.request.cmd.name = routine.name ∧
    x.selection.base.request.cmd.schema = some (namespaceOf routine)

theorem Decision.visible (d : Decision doc query) {x : TargetList.Slot d.routine doc} (h : x ∈ d.projection.slots) :
    CallContract.visibleNamed d.lookup.registry x.selection.base.request.cmd = [d.lookup.installed] := by
  obtain ⟨name,ns⟩ := d.picked x h
  have restrict : CallContract.visibleNamed d.lookup.registry x.selection.base.request.cmd =
      (ConcreteInvocation.matching d.routine d.lookup.registry).filter
        (fun x => x.schema.any [namespaceOf d.routine].contains) := by
    simp [CallContract.visibleNamed,name,ns,ConcreteInvocation.matching,
      List.singleton,List.filter_filter,Bool.and_comm]
  simp [restrict,d.lookup.only,d.lookup.schema]

/-- Extract exactly one column per successful binding. The proof
eliminates the missing-column case, including for repeated aliases. -/
def Decision.columns (d : Decision doc query) (ok : d.projection.issue = none) : List OutputColumn :=
  d.projection.slots.attach.map fun x =>
    x.val.binding.column?.get (x.val.binding.hasColumn (d.projection.valid ok x.val x.property))

theorem Decision.ordered (d : Decision doc query) (ok : d.projection.issue = none) :
    (d.columns ok).map some = d.projection.slots.map (fun x => x.binding.column?) := by
  apply List.ext_getElem
  · simp [columns]
  · intro i hi hj
    simp [columns]

theorem Decision.atPosition (d : Decision doc query) (ok : d.projection.issue = none)
    {i : Nat} (found : d.projection.items[i]? = some item) :
    ∃ x : TargetList.Slot d.routine doc, d.projection.slots[i]? = some x ∧ x.item = item ∧
      x.binding.Valid ∧ (d.columns ok)[i]? = x.binding.column? ∧
      CallContract.visibleNamed d.lookup.registry x.selection.base.request.cmd = [d.lookup.installed] := by
  obtain ⟨x,h,e,v⟩ := d.projection.atPosition ok found
  refine ⟨x,h,e,v,?_,d.visible (List.mem_of_getElem? h)⟩
  have same := congrArg (fun xs => xs[i]?) (d.ordered ok)
  simp only [List.getElem?_map,h,Option.map_some] at same
  cases hx : (d.columns ok)[i]? <;> simp [hx] at same
  exact same

private def firstName? (q : Advanced.Query) : Option Name := do
  let .select s := q.body | none
  let .expression expr _ :: _ := s.items | none
  match expr with
  | .call p _ | .namedCall p _ | .pgScalar (.quantifiedCall .variadic p _ []) _ => p.getLast?
  | _ => none

def resolveProgram? (doc : Json) (query : String) (name : Name) : Option (Installed doc query) := do
  let some (registry,texts) ← (CallContract.decodeState doc.compress).toOption | none
  let [(_,text)] := (registry.definitions.zip texts).filter (fun p => p.1.name == name) | none
  match parsed : Advanced.parse text with
  | .ok (.routine actual) =>
    let installation ← installation? actual doc query
    let literal ← RegistryTargets.stored? installation
    let ⟨same⟩ ← requireProof ((installation.installed == actual) = true)
    let ⟨spelling⟩ ← requireProof (literal.source = text)
    let program ← program? (src := literal.source) (r := actual) (by rw [spelling]; exact parsed)
    return ⟨actual,installation,literal,same,program⟩
  | _ => none

private def resolve? (doc : Json) (query : String) (name : Name) : Option (Decision doc query) := do
  let entry ← resolveProgram? doc query name
  let p ← TargetList.checkFrom? 1 entry.routine doc query
  let ⟨picked⟩ ← requireProof (∀ x ∈ p.slots, x.selection.base.request.cmd.name = entry.routine.name ∧
    x.selection.base.request.cmd.schema = some (namespaceOf entry.routine))
  return ⟨entry,p,picked⟩

def caller (registry : Json) (query : String) : Json :=
  Json.mkObj [("tables",.arr #[]),("routineRegistry",registry),("routineNamedCall",toJson query)]

def check? (schema query : String) (q : Advanced.Query) :
    Option ((reg : Json) × Decision (caller reg query) query) := do
  let name ← firstName? q
  let doc ← (Json.parse schema).toOption
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg)])
  guard ((Advanced.parse query).toOption == some (.query q))
  return ⟨reg,← resolve? (caller reg query) query name⟩

open LanguageRoutineContract
variable {state : State}

private def registered (s : State) (text : String) :=
  PostgresScript.registeredRow? text {languageRoutines := some s} 1024

/-- SQL registration already checks every stock signature OID. PL/pgSQL
identities are supplied, so compare their types to the independent
bootstrap compilation as well. Language and owner OIDs are site-specific. -/
private def Program.agrees (p : Program src r) (row : ProcRow) : Prop :=
  match p with
  | .sql .. => row.language = 14
  | .pl _ _ _ compiled _ => row.toIdentity = compiled.row.toIdentity ∧
      row.result = compiled.row.result ∧ row.parameterLayout = compiled.row.parameterLayout ∧
      row.setResult = compiled.row.setResult

private instance (p : Program src r) (row : ProcRow) : Decidable (p.agrees row) := by
  unfold Program.agrees
  cases p <;> exact inferInstance

/-- Both CREATE texts must register successfully in the *same* supplied
pre-creation state. They may spell the literal differently, but all
catalog attributes and the typed program must agree. -/
structure Registration (src : String) (r : Routine) (state : State) where
  parsed : Advanced.parse src = .ok (.routine r)
  registry : Json
  sql : String
  decision : Decision (caller registry sql) sql
  matchesDefinition : (decision.routine == {r with schema := some (namespaceOf r)}) = true
  enabled : state.checkFunctionBodies = true
  actual : ProcRow
  accepted : registered state src = some (.ok actual)
  stored : ProcRow
  installed : registered state decision.stored.source = some (.ok stored)
  sameRow : actual = {stored with source := actual.source}
  signature : decision.program.agrees stored
  schema : actual.schema = namespaceOf r
  name : actual.name = r.name

theorem Registration.identity (c : Registration src r state) :
    c.actual.toIdentity = c.stored.toIdentity ∧ c.actual.result = c.stored.result ∧
      c.actual.strict = c.stored.strict := by
  have same := c.sameRow
  have id := congrArg ProcRow.toIdentity same
  have result := congrArg ProcRow.result same
  have strict := congrArg (fun x : ProcRow => x.strict) same
  exact ⟨id,result,strict⟩

def registration? (schema source : String) (state : State) :
    Option ((r : Routine) × Registration source r state) := do
  let original ← (Json.parse schema).toOption
  let reg ← (original.getObjVal? "routineRegistry").toOption
  let sql ← (original.getObjValAs? String "routineNamedCall").toOption
  let snapshot ← (original.getObjVal? "languageRoutineState").toOption
  let doc := caller reg sql
  guard (original == doc.setObjVal! "languageRoutineState" snapshot)
  let ⟨enabled⟩ ← requireProof (state.checkFunctionBodies = true)
  match parsed : Advanced.parse source with
  | .ok (.routine r) =>
    let d ← resolve? doc sql r.name
    let ⟨same⟩ ← requireProof ((d.routine == {r with schema := some (namespaceOf r)}) = true)
    let visible := fun ns => ns == "pg_catalog" || ns == namespaceOf r
    guard (!state.existing.any (fun x => x.name == r.name && visible x.schema) &&
      !state.types.any (fun x => x.name == r.name && visible x.schema))
    match checked : registered state source, stored : registered state d.stored.source with
    | some (.ok a), some (.ok b) =>
      let ⟨row⟩ ← requireProof (a = {b with source := a.source})
      let ⟨signature⟩ ← requireProof (d.program.agrees b)
      let ⟨ns⟩ ← requireProof (a.schema = namespaceOf r)
      let ⟨name⟩ ← requireProof (a.name = r.name)
      return ⟨r,parsed,reg,sql,d,same,enabled,a,checked,b,stored,row,signature,ns,name⟩
    | _,_ => none
  | _ => none

end SQLean.RoutineContract.RegisteredTargets
