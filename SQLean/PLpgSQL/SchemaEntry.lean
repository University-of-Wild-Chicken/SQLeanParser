import SQLean.ExtensionContract.Spec
import SQLean.PLpgSQL.DescriptorInvocation
import SQLean.PLpgSQL.SiteEntry
import SQLean.PLpgSQL.StandaloneInvocation
import SQLean.PLpgSQL.TriggerFallthrough
import SQLean.RoutineContract.SuppliedFamilyRegistration

/-! A qualified routine rejected for a missing schema. Keep the initial
refusal, recheck the unchanged declaration with access to one additional
schema and prove the outcome on entry to the same validated block. -/
namespace SQLean.PLpgSQL.SchemaEntry
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open RoutineContract.SuppliedFamilyRegistration (ordinary supply)
open Lean (Json toJson)

variable {src : String} {r : Routine}

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- No obligation on the body other than successful registration and
validation in the named schema. Other missing-schema checks can reuse it. -/
structure Registration (src : String) (r : Routine) where
  outer : Advanced.parse src = .ok (.routine r)
  decl : RoutineDeclaration
  header : Advanced.quotedRoutineHeader? src = some decl
  stock : State
  initial : InitialCatalog.creation? decl = some stock
  schema : Name
  declared : decl.schema = some schema
  target : creationNamespace stock decl.schema = .ok schema
  qualified : r.schema = some schema
  eligible : ordinary stock schema = true
  absent : schema ∉ stock.schemas
  denied : schema ∉ stock.createSchemas
  diagnostic : SelectContract.Diagnostic
  rejected : registerPL src r (some stock) [] 1024 outer = .error (.invalid diagnostic)
  missing : diagnostic.code = "postgresql.3F000"
  installed : RegisteredPL src r (some (supply stock schema))
  accepted : registerPL src r (some (supply stock schema)) [] 1024 outer = .ok installed
  privileged : stock.superuser = true
  validated : stock.checkFunctionBodies = true
  destination : installed.registration.certificate.row.schema = schema
  named : installed.registration.certificate.row.name = r.name

theorem Registration.noStock (c : Registration src r) :
    ¬ Nonempty (RegisteredPL src r (some c.stock)) := by
  rintro ⟨reg⟩
  have same := Option.some.inj (reg.header.symm.trans c.header)
  have supplied : c.stock = reg.registration.before := Option.some.inj reg.registration.supplied
  have target := reg.registration.certificate.targetSchema
  have permitted := reg.registration.certificate.create
  generalize reg.registration.certificate.row.schema = ns at target permitted
  rw [← supplied,same,c.target] at target
  rw [← supplied,← Except.ok.inj target] at permitted
  exact c.denied permitted

theorem Registration.compiled (c : Registration src r) :
    Nonempty (StoredPLDefinition src r c.decl (some (supply c.stock c.schema))
      c.installed.registration.certificate.row.source) := by
  rw [Option.some.inj (c.header.symm.trans c.installed.header)]
  apply c.installed.compiled
  rw [← Option.some.inj c.installed.registration.supplied]
  exact c.validated

def register? (outer : Advanced.parse src = .ok (.routine r)) : Option (Registration src r) := do
  let ⟨d,header⟩ ← (Advanced.quotedRoutineHeader? src).attach
  let ⟨stock,initial⟩ ← (InitialCatalog.creation? d).attach
  match dest : creationNamespace stock d.schema with
  | .error _ => none
  | .ok ns =>
    let ⟨declared⟩ ← requireProof (d.schema = some ns)
    let ⟨privileged⟩ ← requireProof (stock.superuser = true)
    let ⟨valid⟩ ← requireProof (r.schema = some ns ∧ ordinary stock ns = true ∧
      ns ∉ stock.schemas ∧ ns ∉ stock.createSchemas)
    match refusal : registerPL src r (some stock) [] 1024 outer with
    | .error (.invalid issue) =>
      let ⟨code⟩ ← requireProof (issue.code = "postgresql.3F000")
      match installed : registerPL src r (some (supply stock ns)) [] 1024 outer with
      | .error _ => none
      | .ok p =>
        let row := p.registration.certificate.row
        let ⟨ok⟩ ← requireProof (stock.checkFunctionBodies = true ∧ row.schema = ns ∧ row.name = r.name)
        return ⟨outer,d,header,stock,initial,ns,declared,dest,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2,
          issue,refusal,code,p,installed,privileged,ok.1,ok.2.1,ok.2.2⟩
    | _ => none

/-- The stored string is the original literal, and the validator checks
the same block used below for the firing or invocation. -/
theorem Registration.sameBody (c : Registration src r) :
    ∃ ctx, compileContext (some (supply c.stock c.schema)) c.decl = some ctx ∧
      Nonempty (CompiledBlock c.installed.registration.certificate.row.source c.installed.block ctx) := by
  obtain ⟨p⟩ := c.compiled
  refine ⟨p.context,p.bound,?_⟩
  rw [RoutineBody.plpgsql.inj (c.installed.shape.symm.trans p.shape)]
  exact ⟨p.compiled⟩

variable {reg : Registration src r}

def signatureIs (reg : Registration src r) (args : List Nat) (result : Nat) : Bool :=
  let row := reg.installed.registration.certificate.row
  row.kind == "f" && row.args == args && row.result == result && !row.setResult &&
    !row.strict && !row.securityDefiner && row.volatility == "v" && row.configuration.isNone

structure Fallthrough (reg : Registration src r) where
  signature : signatureIs reg [] 2279 = true
  program : TriggerFallthrough.Certificate r
  selected : TriggerFallthrough.certify r = some program

open TriggerTransfer

/-- Only actual entries are quantified here. A skipped firing has no
entry and cannot be used to infer success of the body. -/
theorem Fallthrough.exact (c : Fallthrough reg) (e : Environment) (f : Frame) (answer : TriggerTransfer.Outcome) :
    Runs e ⟨f,[reg.installed.block]⟩ answer ↔ answer = ⟨f,.failed "2F005"⟩ := by
  rw [RoutineBody.plpgsql.inj (reg.installed.shape.symm.trans c.program.program.source)]
  exact c.program.silent.exact

def appending (field suffix : Name) : PLProgram :=
  .assignField "new" field (.concat (.column (some "new") field none) (.literal (.text suffix)))
    (.returnValue (.column none "new" none) .done)

def envFor (b : TriggerSite.Binding) : Environment :=
  ⟨DescriptorInvocation.site,b,1,[],none⟩

def frameFor (field : Name) (x : Option String) : Frame :=
  {old := [(field,.text none)],current := [(field,.text x)]}

theorem fires (field suffix : Name) (x : Option String) (b : TriggerSite.Binding)
    (different : (Advanced.Expr.concat (.column (some "new") field none) (.literal (.text suffix)) == .null) = false) :
    Runs (envFor b) ⟨frameFor field x,[appending field suffix]⟩
      ⟨frameFor field (x.map (· ++ suffix)),.returned (some "new")⟩ := by
  apply Runs.advance (next := ⟨frameFor field (x.map (· ++ suffix)),[.returnValue (.column none "new" none) .done]⟩)
  · conv => lhs; whnf
    simp [frameFor,replace,different]
    conv =>
      lhs; arg 1
      change (List.lookup field [(field, Datum.text x)]).bind fun v => concatenate? v (.text (some suffix))
      simp
    cases x <;> rfl
  · exact .final rfl

/-- Leave space for the four-byte varlena header. Reserve counts bytes
that will be appended to a non-null field. -/
def fitsText (reserve : Nat) : Option String → Prop
  | none => True
  | some s => s.utf8ByteSize + reserve ≤ 1073741819 ∧ Char.ofNat 0 ∉ s.toList

theorem fitsAppend {value : Option String} {suffix : String}
    (input : fitsText suffix.utf8ByteSize value) (valid : Char.ofNat 0 ∉ suffix.toList) :
    fitsText 0 (value.map (· ++ suffix)) := by
  cases value with
  | none => trivial
  | some s =>
    change s.utf8ByteSize + suffix.utf8ByteSize ≤ 1073741819 ∧ Char.ofNat 0 ∉ s.toList at input
    simp [fitsText,String.utf8ByteSize_append,input.1,input.2,valid]

/-- Inspect exact field spellings in the validated body. Comments are
trivia. A quoted-looking string literal cannot contribute a NEW, dot
and identifier token triple. -/
def references {stored : String} (raw : PostgresGrammar.Lexed stored) : List String :=
  let tokens := raw.tokens.map (·.lexeme)
  (tokens.zip (tokens.tail.zip tokens.tail.tail)).filterMap fun (base,dot,name) =>
    if (base.toLower == "new" || base == "\"new\"") && dot == "." then some name else none

def quotedField (field : Name) := "\"" ++ field ++ "\""

/-- A reserved keyword is not a PL field datum. The read and write
share one NEW record, so one quoted occurrence is sufficient. -/
def fieldDatum (stored : String) (field : Name) : Bool :=
  if Advanced.plReserved.contains field then
    match PostgresGrammar.lex stored with
    | .ok raw => (references raw).contains (quotedField field)
    | .error _ => false
  else true

/-- Exclude failed lexing and unfamiliar syntax from the negative
judgment. Both references have to be bare spellings of the same word. -/
structure Bare (stored : String) (field : Name) where
  reserved : Advanced.plReserved.contains field = true
  raw : PostgresGrammar.Lexed stored
  lexed : PostgresGrammar.lex stored = .ok raw
  lhs : String
  rhs : String
  both : references raw = [lhs,rhs]
  write : lhs.toLower = field ∧ lhs ≠ quotedField field
  read : rhs.toLower = field ∧ rhs ≠ quotedField field

theorem Bare.absent {stored field} (c : Bare stored field) :
    fieldDatum stored field = false := by
  have left := Ne.symm c.write.2
  have right := Ne.symm c.read.2
  unfold fieldDatum
  rw [c.reserved,c.lexed]
  simp [c.both,left,right]

private def bare? (stored field : String) : Option (Bare stored field) := do
  let ⟨reserved⟩ ← requireProof (Advanced.plReserved.contains field = true)
  match lexed : PostgresGrammar.lex stored with
  | .ok raw =>
    match both : references raw with
    | [lhs,rhs] =>
      let ⟨write⟩ ← requireProof (lhs.toLower = field ∧ lhs ≠ quotedField field)
      let ⟨read⟩ ← requireProof (rhs.toLower = field ∧ rhs ≠ quotedField field)
      return ⟨reserved,raw,lexed,lhs,rhs,both,write,read⟩
    | _ => none
  | .error _ => none

structure FieldSite (reg : Registration src r) where
  signature : signatureIs reg [] 2279 = true
  entry : DescriptorInvocation.Certificate r
  field : Name
  suffix : String
  body : reg.installed.block = appending field suffix
  columns : tableRow? (DescriptorInvocation.catalog entry.projection) (some "public") "probe" =
      some [⟨field,⟨.text,true⟩,SelectContract.ScalarType.text.defaultCollation⟩]
  different : (Advanced.Expr.concat (.column (some "new") field none) (.literal (.text suffix)) == .null) = false
  literal : suffix.utf8ByteSize ≤ 1073741819 ∧ Char.ofNat 0 ∉ suffix.toList

theorem FieldSite.typed (c : FieldSite reg) :
    Compiled .basicV37 c.entry.typed.context c.entry.typed.context.entryLocals reg.installed.block := by
  rw [RoutineBody.plpgsql.inj (reg.installed.shape.symm.trans c.entry.projection.source)]
  exact c.entry.replay.1

/-- SQL expression preparation resolves the PL datum before running
the value transfer. A typed field in the relation descriptor does not
establish its presence in the compiler's list of record fields. -/
inductive FieldFiring (site : FieldSite reg) (value : Option String) (b : TriggerSite.Binding) :
    TriggerTransfer.Outcome → Prop where
  | missing (bare : Bare reg.installed.registration.certificate.row.source site.field) :
      FieldFiring site value b ⟨frameFor site.field value,.failed "42703"⟩
  | bound (datum : fieldDatum reg.installed.registration.certificate.row.source site.field = true)
      (steps : Runs (envFor b) ⟨frameFor site.field value,[reg.installed.block]⟩ out) :
      FieldFiring site value b out

structure Unbound (reg : Registration src r) extends FieldSite reg where
  bare : Bare reg.installed.registration.certificate.row.source field

theorem Unbound.exact (c : Unbound reg) (value : Option String) (b : TriggerSite.Binding)
    (out : TriggerTransfer.Outcome) :
    FieldFiring c.toFieldSite value b out ↔ out = ⟨frameFor c.field value,.failed "42703"⟩ := by
  constructor
  · intro h
    cases h with
    | missing => rfl
    | bound found _ => exact False.elim (Bool.false_ne_true (c.bare.absent.symm.trans found))
  · rintro rfl
    exact .missing c.bare

structure Append (reg : Registration src r) extends FieldSite reg where
  datum : fieldDatum reg.installed.registration.certificate.row.source field = true

theorem Append.bound (c : Append reg) (value : Option String) (b : TriggerSite.Binding)
    (out : TriggerTransfer.Outcome) :
    FieldFiring c.toFieldSite value b out ↔
      Runs (envFor b) ⟨frameFor c.field value,[reg.installed.block]⟩ out := by
  refine ⟨fun h => ?_,FieldFiring.bound c.datum⟩
  cases h with
  | missing bare => exact False.elim (Bool.false_ne_true (bare.absent.symm.trans c.datum))
  | bound _ steps => exact steps

theorem Append.exact (c : Append reg) (value : Option String) (b : TriggerSite.Binding)
    (out : TriggerTransfer.Outcome) :
    Runs (envFor b) ⟨frameFor c.field value,[reg.installed.block]⟩ out ↔
      out = ⟨frameFor c.field (value.map (· ++ c.suffix)),.returned (some "new")⟩ := by
  rw [c.body]
  have witness := fires c.field c.suffix value b c.different
  exact ⟨fun other => deterministic other witness,fun same => same.symm ▸ witness⟩

theorem Append.effective (c : Append reg) (value : Option String) (b : TriggerSite.Binding)
    (out : TriggerTransfer.Outcome) (fits : fitsText c.suffix.utf8ByteSize value)
    (run : Runs (envFor b) ⟨frameFor c.field value,[reg.installed.block]⟩ out) :
    ∃ result, fitsText 0 result ∧ result = value.map (· ++ c.suffix) ∧
      effective? DescriptorInvocation.site (frameFor c.field value) out = some [(c.field,.text result)] := by
  rw [(c.exact value b out).mp run]
  exact ⟨_,fitsAppend fits c.literal.2,rfl,rfl⟩

private def fieldSite? (reg : Registration src r) (signature : signatureIs reg [] 2279 = true) :
    Option (FieldSite reg) := do
  let q ← TriggerSite.projection? r
  let entry ← DescriptorInvocation.check? r q.report
  match body : reg.installed.block with
  | .assignField "new" n (.concat (.column (some "new") m none) (.literal (.text suffix)))
      (.returnValue (.column none "new" none) .done) =>
    let ⟨literal⟩ ← requireProof (suffix.utf8ByteSize ≤ 1073741819 ∧ Char.ofNat 0 ∉ suffix.toList)
    let ⟨reads⟩ ← requireProof (m = n)
    let ⟨columns⟩ ← requireProof (tableRow? (DescriptorInvocation.catalog entry.projection) (some "public") "probe" =
      some [⟨n,⟨.text,true⟩,SelectContract.ScalarType.text.defaultCollation⟩])
    let ⟨neq⟩ ← requireProof ((Advanced.Expr.concat (.column (some "new") n none) (.literal (.text suffix)) == .null) = false)
    have ast : reg.installed.block = appending n suffix := by rw [reads] at body; exact body
    return ⟨signature,entry,n,suffix,ast,columns,neq,literal⟩
  | _ => none

/-- The first utility is unguarded. The installed extension discharges
the duplicate test before version lookup, any script execution or any
following commands, for every incoming int4 argument including NULL. -/
structure Conflict (reg : Registration src r) where
  signature : signatureIs reg [23] 23 = true
  evidence : EntryFacts.Evidence (.routine r) "plpgsql_install_inventory"
  duplicate : StandaloneInvocation.Duplicate r "plpgsql_install_inventory" evidence.plan.report
  samePlan : evidence.plan = .duplicateExtension duplicate.name duplicate.version
  legalName : ExtensionContract.filePart duplicate.name = true
  tail : PLProgram
  first : reg.installed.block =
    .sqlStatement (.extension ⟨duplicate.name,.create false [.version duplicate.version]⟩) tail
  fails : ∀ names : List Name, duplicate.name ∈ names → SiteEntry.Installation reg.installed.block names "42710"
  checked : duplicate.execution.result.state = some "42710"

theorem Conflict.exact (c : Conflict reg) {names : List Name} (present : c.duplicate.name ∈ names)
    (state : String) : SiteEntry.Installation reg.installed.block names state ↔ state = "42710" :=
  ⟨SiteEntry.duplicateOnly, fun h => h.symm ▸ c.fails names present⟩

private theorem noCreate {name : Name} {s t : ExtensionContract.State} {options : List ExtensionOption}
    (present : name ∈ s.installed.map (·.name)) :
    ¬ ExtensionContract.Transition s ⟨name,.create false options⟩ t := by
  intro h
  cases h with
  | create _ fresh _ _ _ _ _ _ _ =>
    obtain ⟨e,member,same⟩ := List.mem_map.mp present
    exact Bool.false_ne_true (fresh.symm.trans (List.any_eq_true.mpr ⟨e,member,beq_iff_eq.mpr same⟩))

/-- No successful next catalog exists for the first command. In
particular no installed package metadata can make its tail reachable. -/
theorem Conflict.noStep (c : Conflict reg) (s t : ExtensionContract.State)
    (present : c.duplicate.name ∈ s.installed.map (·.name)) :
    ¬ ExtensionContract.Transition s
      ⟨c.duplicate.name,.create false [.version c.duplicate.version]⟩ t :=
  noCreate present

private def conflict? (reg : Registration src r) : Option (Conflict reg) := do
  let ⟨sig⟩ ← requireProof (signatureIs reg [23] 23 = true)
  let facts ← EntryFacts.certify (.routine r) "plpgsql_install_inventory"
  let d ← StandaloneInvocation.duplicate? r "plpgsql_install_inventory" facts.plan.report
  let ⟨legalName⟩ ← requireProof (ExtensionContract.filePart d.name = true)
  let ⟨checked⟩ ← requireProof (d.execution.result.state = some "42710")
  let .installed _ name version _ body forced ← SiteEntry.derive? r | none
  let ⟨same⟩ ← requireProof (name = d.name ∧ version = d.version)
  have plan := (Option.some.inj (facts.source.symm.trans d.evidence.source)).trans d.first
  have fails : ∀ names : List Name, d.name ∈ names →
      SiteEntry.Installation reg.installed.block names "42710" := by
    rw [← same.1,RoutineBody.plpgsql.inj (reg.installed.shape.symm.trans body)]
    exact forced
  match first : reg.installed.block with
  | .sqlStatement (.extension ⟨m,.create false [.version w]⟩) tail =>
    let ⟨eq⟩ ← requireProof (m = d.name ∧ w = d.version)
    return ⟨sig,facts,d,plan,legalName,tail,by rw [← eq.1,← eq.2]; exact first,fails,checked⟩
  | _ => none

inductive Action (reg : Registration src r) where
  | fallthrough (proof : Fallthrough reg)
  | append (proof : Append reg)
  | unbound (proof : Unbound reg)
  | conflict (proof : Conflict reg)

structure Certificate (src : String) (r : Routine) where
  registration : Registration src r
  action : Action registration

def certify? (src : String) : Option (Σ r : Routine, Certificate src r) := do
  match outer : Advanced.parse src with
  | .ok (.routine r) =>
    guard (r.schema.isSome && r.properties.isEmpty && r.defaults.isEmpty &&
      r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
    let reg ← register? outer
    if shape : signatureIs reg [] 2279 = true then
      if let some ⟨program,selected⟩ := (TriggerFallthrough.certify r).attach then
        return ⟨r,reg,.fallthrough ⟨shape,program,selected⟩⟩
      let site ← fieldSite? reg shape
      let stored := reg.installed.registration.certificate.row.source
      if found : fieldDatum stored site.field = true then
        return ⟨r,reg,.append ⟨site,found⟩⟩
      return ⟨r,reg,.unbound ⟨site,← bare? stored site.field⟩⟩
    return ⟨r,reg,.conflict (← conflict? reg)⟩
  | _ => none

def Certificate.reason (c : Certificate src r) : String :=
  match c.action with
  | .fallthrough _ => "routine_plpgsql_fallthrough"
  | .append _ | .unbound _ => "plpgsql_field_assignment"
  | .conflict _ => "plpgsql_install_inventory"

def Certificate.issue (c : Certificate src r) : Option String :=
  match c.action with
  | .fallthrough _ => some "2F005"
  | .append _ => none
  | .unbound _ => some "42703"
  | .conflict p => p.duplicate.execution.result.state

def Certificate.report (c : Certificate src r) : Json :=
  let fields : List (String × Json) := match c.action with
    | .fallthrough p => [("kind","trigger-end"),("firing",p.program.report)]
    | .append p =>
      [("kind","trigger-append"),("field",p.field),("suffix",p.suffix),
       ("environment",DescriptorInvocation.environment p.entry.projection),
       ("returns","NEW"),("nullPreserved",toJson true)]
    | .unbound p =>
      [("kind","trigger-field-binding"),("field",p.field),("suffix",p.suffix),
       ("environment",DescriptorInvocation.environment p.entry.projection),
       ("fieldDatum",toJson false)]
    | .conflict p =>
      [("kind","extension-conflict"),("extension",p.duplicate.name),("reachedCommands",toJson 1),
       ("version",p.duplicate.version),("environment",p.duplicate.report.getObjValD "environment")]
  Json.mkObj ([("schema",toJson c.registration.schema),("routine",toJson r.name),("initialSqlstate","3F000"),
    ("validated",toJson true),("sqlstate",toJson c.issue)] ++ fields)

def Certificate.conditions (c : Certificate src r) : List String :=
  ["The initial CREATE fails with 3F000. In a separate fresh PostgreSQL 16.15 database add the displayed schema and compile this same declaration there with check_function_bodies enabled.",
   "Use bootstrap privileges, stock PL/pgSQL and settings, effective search path pg_catalog, public, a fresh signature even for OR REPLACE, sufficient resources and no competing objects, hooks or concurrent changes."] ++
  match c.action with
  | .fallthrough _ => TriggerFallthrough.conditions
  | .append _ =>
    ["Fire this function once at depth one as BEFORE INSERT FOR EACH ROW on public.probe with the displayed writable nullable text field, no other triggers, arguments or transition tables.",
     "Use stock text concatenation. NEW receives the suffix on non-NULL input and preserves NULL. Input and result must be valid PostgreSQL UTF8 text without NUL, at most 1073741819 bytes, with both row images fitting the tuple limits. The result stops at RETURN NEW."]
  | .unbound _ =>
    ["Fire once at depth one as BEFORE INSERT FOR EACH ROW on public.probe with the displayed writable nullable text field, no other triggers, arguments or transition tables.",
     "Both NEW field references are bare PL/pgSQL reserved words. No field datum was allocated. Resolving the right-hand reference raises 42703 before concatenation or assignment, including on NULL input."]
  | .conflict p => p.duplicate.conditions ++
    ["The named extension is installed before the call, preserving the function. Use the qualified function and any int4 or SQL NULL. The first unguarded CREATE EXTENSION fails before any later command."]

end SQLean.PLpgSQL.SchemaEntry
