import SQLean.RoutineContract.InitialFamilyRegistration

/-! A qualified polymorphic SQL declaration can fail in the initial
database before the validator is reached. Check the same source again
under the single additional premise that its empty destination schema
exists and permits creation by the bootstrap role. -/
namespace SQLean.RoutineContract.SuppliedFamilyRegistration
open Advanced PostgresScript
open InitialFamilyRegistration (context agrees)

variable {source : String} {stmt : Advanced.Statement}

/-- A schema named after the session user would activate the "$user"
entry of the default search path. Keep the effective path unchanged. -/
def ordinary (s : LanguageRoutineContract.State) (ns : Name) : Bool :=
  TableNamespace.idOK ns && InitialCatalog.unknownSchema ns &&
  !ns.startsWith "pg_" && ns != s.actor

def supply (s : LanguageRoutineContract.State) (ns : Name) : LanguageRoutineContract.State :=
  {s with schemas := ns :: s.schemas, createSchemas := ns :: s.createSchemas}

structure Missing (binding : PolymorphicObligation.Certificate source stmt) where
  header : RoutineDeclaration
  read : Advanced.quotedRoutineHeader? source = some header
  before : LanguageRoutineContract.State
  initial : InitialCatalog.polymorphicCreation? header = some before
  schema : Name
  qualified : binding.routine.schema = some schema
  target : LanguageRoutineContract.creationNamespace before header.schema = .ok schema
  eligible : ordinary before schema = true
  absent : schema ∉ before.schemas
  denied : schema ∉ before.createSchemas
  named : header.name = binding.routine.name
  aligned : agrees binding.routine header = true
  applies : sqlRegistrationApplies (context before).languageRoutines binding.routine = true
  issue : SelectContract.Diagnostic
  refused : registerSQL source binding.routine (context before) 1024 binding.raw.outer = .error (.invalid issue)
  code : issue.code = "postgresql.3F000"

structure Certificate (binding : PolymorphicObligation.Certificate source stmt) extends Missing binding where
  registered : RegisteredSQL source binding.routine (context (supply before schema))
  checked : registerSQL source binding.routine (context (supply before schema)) 1024 binding.raw.outer =
    .ok registered
  destination : registered.registration.certificate.row.schema = schema

variable {binding : PolymorphicObligation.Certificate source stmt}

def Certificate.state (c : Certificate binding) := supply c.before c.schema

def Certificate.row (c : Certificate binding) : LanguageRoutineContract.ProcRow :=
  c.registered.registration.certificate.row

theorem Certificate.stored (c : Certificate binding) : c.row.source = binding.raw.text :=
  Option.some.inj (c.registered.extracted.symm.trans binding.raw.extracted)

theorem Certificate.sameHeader (c : Certificate binding) : c.registered.definition = c.header :=
  Option.some.inj (c.registered.header.symm.trans c.read)

/-- The first catalog cannot produce a registration certificate for this
source. Its destination has no CREATE grant even for the bootstrap actor. -/
theorem Missing.noRegistration (m : Missing binding) :
    ¬ Nonempty (RegisteredSQL source binding.routine (context m.before)) := by
  rintro ⟨reg⟩
  have same := Option.some.inj (reg.header.symm.trans m.read)
  have supplied : m.before = reg.registration.before := Option.some.inj reg.registration.supplied
  have target : LanguageRoutineContract.creationNamespace reg.registration.before reg.definition.schema =
      .ok reg.registration.certificate.row.schema := reg.registration.certificate.targetSchema
  have permitted := reg.registration.certificate.create
  generalize reg.registration.certificate.row.schema = ns at target permitted
  rw [← supplied,same,m.target] at target
  rw [← supplied,← Except.ok.inj target] at permitted
  exact m.denied permitted

/-- Both judgments use the quoted SQL registration branch of the public
script checker, with identical source, arguments and checking bound. -/
private theorem dispatch (b : PolymorphicObligation.Certificate source stmt)
    (s : LanguageRoutineContract.State)
    (active : sqlRegistrationApplies (context s).languageRoutines b.routine = true) :
    registeredRow? source (context s) 1024 =
      some ((registerSQL source b.routine (context s) 1024 b.raw.outer).map (·.registration.certificate.row)) := by
  have quoted : sqlInlineApplies (context s).languageRoutines b.routine = false := by
    have poly := b.raw.polymorphic
    cases h : b.routine.body <;> simp [rawPolymorphicBody,h] at poly <;>
      simp [sqlInlineApplies,inlineHeader,RoutineDeclaration.hasInlineBody,h]
  unfold registeredRow?
  split
  · next _ parsed => simp [b.raw.outer] at parsed
  · next _ _ parsed => simp [b.raw.outer] at parsed
  · next r parsed =>
      have same := Advanced.Statement.routine.inj (Except.ok.inj (parsed.symm.trans b.raw.outer))
      subst r
      simp [quoted,active]
  · simp_all [b.raw.outer]

theorem Certificate.failed (c : Certificate binding) :
    registeredRow? source (context c.before) 1024 = some (.error (.invalid c.issue)) := by
  rw [dispatch binding c.before c.applies,c.refused]
  rfl

theorem Certificate.selected (c : Certificate binding) :
    registeredRow? source (context c.state) 1024 = some (.ok c.row) := by
  unfold Certificate.state
  rw [dispatch binding (supply c.before c.schema) c.applies,c.checked]
  rfl

theorem Certificate.identity (c : Certificate binding) :
    c.row.schema = c.schema ∧ c.row.name = binding.routine.name ∧
    c.state.existing.contains c.row.toIdentity = false := by
  have name := congrArg RoutineDeclaration.name c.sameHeader
  refine ⟨c.destination, c.registered.registration.certificate.name.trans (name.trans c.named), ?_⟩
  have same : c.state = c.registered.registration.before :=
    Option.some.inj c.registered.registration.supplied
  rw [same]
  exact c.registered.registration.certificate.fresh

def missing? (b : PolymorphicObligation.Certificate source stmt) : Option (Missing b) := do
  match read : Advanced.quotedRoutineHeader? source with
  | none => none
  | some d =>
    match stock : InitialCatalog.polymorphicCreation? d with
    | none => none
    | some s =>
      match target : LanguageRoutineContract.creationNamespace s d.schema with
      | .error _ => none
      | .ok ns =>
        if dest : b.routine.schema = some ns ∧ ordinary s ns = true ∧
            ns ∉ s.schemas ∧ ns ∉ s.createSchemas then
          if ok : d.name = b.routine.name ∧ agrees b.routine d = true ∧
              sqlRegistrationApplies (context s).languageRoutines b.routine = true then
            match bad : registerSQL source b.routine (context s) 1024 b.raw.outer with
            | .error (.invalid issue) =>
              if code : issue.code = "postgresql.3F000" then
                return ⟨d,read,s,stock,ns,dest.1,target,dest.2.1,dest.2.2.1,dest.2.2.2,
                  ok.1,ok.2.1,ok.2.2,issue,bad,code⟩
              none
            | _ => none
          else none
        else none

def certify? (binding : PolymorphicObligation.Certificate source stmt) :
    Option (Certificate binding) := do
  let m ← missing? binding
  let s := supply m.before m.schema
  match checked : registerSQL source binding.routine (context s) 1024 binding.raw.outer with
  | .error _ => none
  | .ok reg =>
    if target : reg.registration.certificate.row.schema = m.schema then
      return ⟨m,reg,checked,target⟩
    else none

end SQLean.RoutineContract.SuppliedFamilyRegistration
