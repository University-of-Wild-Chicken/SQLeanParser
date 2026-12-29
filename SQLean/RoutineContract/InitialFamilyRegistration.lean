import SQLean.InitialCatalog.Creation
import SQLean.RoutineContract.PolymorphicObligation

/-! Installation of a quoted polymorphic SQL routine in the initial catalog.
The public row, its stored AS text and the conditional body program all
belong to one definition. A caller must still select that row, in particular
when pg_catalog has a routine with the same name. -/
namespace SQLean.RoutineContract.InitialFamilyRegistration
open Advanced PostgresScript

def context (state : LanguageRoutineContract.State) : StatementContract.Context :=
  {profile := .basicV37, catalog := [], languageRoutines := some state}

/-- Registration omits defaults from the pg_proc identity. Compare them
along with the rest of the header before using the body derivation. -/
def agrees (r : Routine) (d : RoutineDeclaration) : Bool :=
  r.schema == d.schema && r.arguments == d.arguments && r.result == d.result &&
  r.replace == d.replace && r.properties == d.properties && r.defaults == d.defaults &&
  r.typeColumns == d.typeColumns && r.writtenTypes == d.writtenTypes

variable {source : String} {stmt : Advanced.Statement}

structure Certificate (binding : PolymorphicObligation.Certificate source stmt) where
  state : LanguageRoutineContract.State
  registered : RegisteredSQL source binding.routine (context state)
  initial : InitialCatalog.polymorphicCreation? registered.definition = some state
  applies : sqlRegistrationApplies (context state).languageRoutines binding.routine = true
  checked : registerSQL source binding.routine (context state) 1024 binding.raw.outer = .ok registered
  named : registered.definition.name = binding.routine.name
  aligned : agrees binding.routine registered.definition = true
  publicSchema : registered.registration.certificate.row.schema = "public"

variable {binding : PolymorphicObligation.Certificate source stmt}

def Certificate.row (c : Certificate binding) : LanguageRoutineContract.ProcRow :=
  c.registered.registration.certificate.row

theorem Certificate.stored (c : Certificate binding) : c.row.source = binding.raw.text :=
  Option.some.inj (c.registered.extracted.symm.trans binding.raw.extracted)

/-- The public script registration path selects this exact pg_proc row. -/
theorem Certificate.selected (c : Certificate binding) :
    registeredRow? source (context c.state) 1024 = some (.ok c.row) := by
  have quoted : sqlInlineApplies (context c.state).languageRoutines binding.routine = false := by
    have poly := binding.raw.polymorphic
    cases h : binding.routine.body <;> simp [rawPolymorphicBody,h] at poly <;>
      simp [sqlInlineApplies,inlineHeader,RoutineDeclaration.hasInlineBody,h]
  unfold registeredRow?
  split
  · next _ parsed => simp [binding.raw.outer] at parsed
  · next _ _ parsed => simp [binding.raw.outer] at parsed
  · next r parsed =>
      have same := Advanced.Statement.routine.inj (Except.ok.inj (parsed.symm.trans binding.raw.outer))
      subst r
      simp [quoted,c.applies,c.checked,Certificate.row,Except.map]
  · simp_all [binding.raw.outer]

/-- The fresh identity includes the namespace and ordered input OIDs.
It does not require every visible overload of this name to be absent. -/
theorem Certificate.identity (c : Certificate binding) :
    c.row.schema = "public" ∧ c.row.name = binding.routine.name ∧
    c.state.existing.contains c.row.toIdentity = false := by
  refine ⟨c.publicSchema, c.registered.registration.certificate.name.trans c.named, ?_⟩
  have same : c.state = c.registered.registration.before :=
    Option.some.inj c.registered.registration.supplied
  rw [same]
  exact c.registered.registration.certificate.fresh

/-- Specialization preserves the validator's exact source and the
resolved argument slots. The caller supplies the overload selection,
operation premises and any required anonymous record descriptor. -/
theorem Certificate.specialized (c : Certificate binding) {types : List SelectContract.ScalarType}
    (call : PolymorphicObligation.Bound binding.program types) :
    Nonempty (StoredSQLDefinition source binding.routine (context c.state) binding.raw.text) ∧
    (inputArgs call.concrete).mapM (fun a => routineType a.type) =
      some (binding.formal.map call.actual.binding.resolve) ∧
    PolymorphicObligation.Specialized call.actual.binding binding.program
      (binding.program.outcome call.actual.binding) := by
  refine ⟨?_, ?_, call.specialized.2⟩
  · rw [← c.stored]
    exact c.registered.checked
  · have slots := Option.some.inj (binding.inputs.symm.trans call.actual.inputs)
    rw [slots]
    exact call.specialized.1

def certify? (binding : PolymorphicObligation.Certificate source stmt) :
    Option (Certificate binding) := do
  match header : Advanced.quotedRoutineHeader? source with
  | none => none
  | some d =>
    match initial : InitialCatalog.polymorphicCreation? d with
    | none => none
    | some state =>
      match checked : registerSQL source binding.routine (context state) 1024 binding.raw.outer with
      | .error _ => none
      | .ok registered =>
        have same := Option.some.inj (registered.header.symm.trans header)
        if h : sqlRegistrationApplies (context state).languageRoutines binding.routine = true ∧
            registered.definition.name = binding.routine.name ∧
            agrees binding.routine registered.definition = true ∧
            registered.registration.certificate.row.schema = "public" then
          return ⟨state,registered,by rw [same]; exact initial,h.1,checked,h.2.1,h.2.2.1,h.2.2.2⟩
        else none

end SQLean.RoutineContract.InitialFamilyRegistration
