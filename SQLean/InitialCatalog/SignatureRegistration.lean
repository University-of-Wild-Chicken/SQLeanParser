import SQLean.InitialCatalog.SignatureObligation
import SQLean.PostgresScript.PLDefinition
import SQLean.PLpgSQL.RuntimeSQL

/-! Recheck an unchanged PL/pgSQL declaration in a separate installation.
The supplied public domain and its array have symbolic OIDs. The language
catalog models their names, kind and lookup. Domain constraints, integer
representation and evaluation belong to the separate entry contract. -/
namespace SQLean.InitialCatalog
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open SignatureObligation

variable {source : String} {r : Routine} {allowVolatile : Bool}

/-- No body validator can compensate for a failed signature. -/
theorem SignatureObligation.Rejected.noRegistration (blocked : Rejected source r allowVolatile)
    (validator : String → Prop) :
    ¬ Nonempty (LanguageRoutineContract.Certificate blocked.initial blocked.decl validator) := by
  rintro ⟨reg⟩
  have fail := blocked.rejected
  rw [reg.types] at fail
  contradiction

namespace SignatureRegistration

private theorem excludesRegistration {s : State} {d : RoutineDeclaration}
    (read : Advanced.quotedRoutineHeader? source = some d)
    (failed : signature s d = .error (.sql "42704")) :
    ¬ Nonempty (RegisteredPL source r (some s)) := by
  rintro ⟨c⟩
  rw [Option.some.inj c.registration.supplied,Option.some.inj (read.symm.trans c.header),
      c.registration.certificate.types] at failed
  contradiction

private def visibleVoid (s : State) : Option TypeBinding :=
  s.searchPath.findSome? fun ns => s.types.find? fun t => t.schema == ns && t.name == "void"

/-- PostgreSQL chooses one base type, then looks up its array companion.
A later namespace cannot supply a companion for the selected base. -/
structure MissingVoidArray (s : State) where
  row : TypeBinding
  visible : visibleVoid s = some row
  builtin : row.schema = "pg_catalog" ∧ row.name = "void" ∧ row.oid = 2278
  absent : row.arrayOid = none
  closed : s.closedTypes = true
  scalar : typeOid s ⟨.named none "void",[]⟩ [2278] = .ok 2278
  array : typeOid s ⟨.array (.named none "void"),[]⟩ = .error (.sql "42704")

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def voidArray? (s : State) : Option (MissingVoidArray s) := do
  let ⟨row,visible⟩ ← (visibleVoid s).attach
  let ⟨builtin⟩ ← requireProof (row.schema = "pg_catalog" ∧ row.name = "void" ∧ row.oid = 2278)
  let ⟨absent⟩ ← requireProof (row.arrayOid = none)
  let ⟨closed⟩ ← requireProof (s.closedTypes = true)
  match scalar : typeOid s ⟨.named none "void",[]⟩ [2278],
      arr : typeOid s ⟨.array (.named none "void"),[]⟩ with
  | .ok 2278, .error (.sql "42704") => return ⟨row,visible,builtin,absent,closed,scalar,arr⟩
  | _, _ => none

def path (publicFirst : Bool) :=
  if publicFirst then ["public","pg_catalog"] else ["pg_catalog","public"]

def model (s : State) (target : Name) (publicFirst : Bool) : State :=
  let domain : TypeBinding := ⟨17000,"public",target,true,true,some 17001,some false⟩
  let companion : TypeBinding := ⟨17001,"public","_" ++ target,true,true,none,some false⟩
  {s with types := domain :: companion :: s.types, searchPath := path publicFirst}

variable {blocked : Rejected source r allowVolatile}

/-- Only the void-array case changes the effective search path. Replay
the failed lookup with the domain already present on the default path. -/
inductive Obstacle (b : Rejected source r allowVolatile) : Name → Bool → Type where
  | absent (missing : typeOid b.initial ⟨.named none target,[]⟩ = .error (.sql "42704")) :
      Obstacle b target false
  | shadowed (stock : MissingVoidArray b.initial)
      (stillVisible : MissingVoidArray (model b.initial "void" false))
      (stillBlocked : signature (model b.initial "void" false) b.decl = .error (.sql "42704")) :
      Obstacle b "void" true

private def obstacle? (b : Rejected source r allowVolatile) (target : Name) :
    (array : Bool) → Option (Obstacle b target array)
  | false => do
    match missing : typeOid b.initial ⟨.named none target,[]⟩ with
    | .error (.sql "42704") => return .absent missing
    | _ => none
  | true => do
    let ⟨same⟩ ← requireProof (target = "void")
    let stock ← voidArray? b.initial
    let ordinary := model b.initial "void" false
    let shadow ← voidArray? ordinary
    match failed : signature ordinary b.decl with
    | .error (.sql "42704") => return same.symm ▸ Obstacle.shadowed stock shadow failed
    | _ => none

private def ordinary (decl : RoutineDeclaration) (target : Name) : Bool :=
  decl.schema.all (· == "public") && PLpgSQL.RuntimeSQL.simpleIdentifier decl.name &&
    PLpgSQL.RuntimeSQL.simpleIdentifier target && !target.startsWith "pg_" &&
    !target.startsWith "_" && target.utf8ByteSize < 63

/-- For named argument installations reserve the type, its automatic
array name and the new routine without truncation or a stock collision.
Helper functions use the same freshness check. -/
def freshName (n : Name) : Bool :=
  PLpgSQL.RuntimeSQL.simpleIdentifier n && !n.startsWith "pg_" && !n.startsWith "_pg_" &&
    !catalogNames.contains n && !relationNames.contains n && !routineNames.contains n

def installationNames (r : Routine) (t : Name) : Bool :=
  r.schema.all (· == "public") && freshName r.name && freshName t && freshName ("_" ++ t) &&
    !t.startsWith "_" && t.utf8ByteSize < 63 && r.name != t && r.name != "_" ++ t

abbrev Shape := List Nat × Nat × Bool

def rowShape (row : ProcRow) : Shape := (row.args,row.result,row.setResult)

structure Certificate (b : Rejected source r allowVolatile) (target : Name)
    (array : Bool) (expected : Shape) where
  outer : Advanced.parse source = .ok (.routine r)
  names : ordinary b.decl target = true
  originalPath : b.initial.searchPath = path false
  obstacle : Obstacle b target array
  state : State
  projected : state = model b.initial target array
  integer : typeOid state ⟨.int,[]⟩ = .ok 23
  domain : typeOid state ⟨.named none target,[]⟩ = .ok 17000
  companion : typeOid state ⟨.array (.named none target),[]⟩ = .ok 17001
  enabled : state.checkFunctionBodies = true
  registration : RegisteredPL source r (some state)
  accepted : registerPL source r (some state) [] 1024 outer = .ok registration
  language : registration.registration.certificate.lang.name = "plpgsql"
  destination : registration.registration.certificate.row.schema = "public"
  nonStrict : registration.registration.certificate.row.strict = false
  shape : rowShape registration.registration.certificate.row = expected

variable {target : Name} {array : Bool} {expected : Shape}

theorem Certificate.noStockRegistration (_ : Certificate blocked target array expected) :
    ¬ Nonempty (RegisteredPL source r (some blocked.initial)) :=
  excludesRegistration blocked.read blocked.rejected

theorem Certificate.noDefaultArray (c : Certificate blocked target true expected) :
    ¬ Nonempty (RegisteredPL source r (some (model blocked.initial target false))) := by
  cases c.obstacle with
  | shadowed _ _ failed => exact excludesRegistration blocked.read failed

theorem Certificate.searchPath (c : Certificate blocked target array expected) :
    c.state.searchPath = path array := by
  rw [c.projected]
  rfl

theorem Certificate.authorized (c : Certificate blocked target array expected) :
    legal c.state = true ∧ "public" ∈ c.state.createSchemas ∧
    findLanguage c.state "plpgsql" = .ok c.registration.registration.certificate.lang ∧
    c.state.plpgsqlValidator = some c.registration.registration.certificate.lang.validator ∧
    c.registration.registration.certificate.lang.validator ≠ 0 := by
  have rights := c.registration.registration.certificate.create
  have lookup := c.registration.registration.certificate.languageLookup
  rw [c.destination] at rights
  rw [c.language] at lookup
  have same := Option.some.inj c.registration.registration.supplied
  rw [← same] at rights
  exact ⟨(congrArg legal same).trans c.registration.registration.certificate.wf, rights,
    (congrArg (fun s => findLanguage s "plpgsql") same).trans lookup,
    (congrArg State.plpgsqlValidator same).trans c.registration.validator,
    c.registration.hasValidator⟩

/-- The original header resolves to the very signature stored by registerPL. -/
theorem Certificate.signature (c : Certificate blocked target array expected) :
    LanguageRoutineContract.signature c.state blocked.decl = .ok expected := by
  rw [Option.some.inj c.registration.registration.supplied,
      Option.some.inj (blocked.read.symm.trans c.registration.header)]
  exact c.registration.registration.certificate.types.trans (congrArg Except.ok c.shape)

/-- The validator checked the original decoded literal with that same header. -/
theorem Certificate.compiled (c : Certificate blocked target array expected) :
    Nonempty (StoredPLDefinition source r blocked.decl (some c.state)
      c.registration.registration.certificate.row.source) := by
  rw [Option.some.inj (blocked.read.symm.trans c.registration.header)]
  apply c.registration.compiled
  rw [← Option.some.inj c.registration.registration.supplied]
  exact c.enabled

def certify? (outer : Advanced.parse source = .ok (.routine r))
    (b : Rejected source r allowVolatile) (target : Name) (array : Bool) (expected : Shape) :
    Option (Certificate b target array expected) := do
  let ⟨names⟩ ← requireProof (ordinary b.decl target = true)
  let ⟨original⟩ ← requireProof (b.initial.searchPath = path false)
  let why ← obstacle? b target array
  let s := model b.initial target array
  let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
  match integer : typeOid s ⟨.int,[]⟩, domain : typeOid s ⟨.named none target,[]⟩,
      companion : typeOid s ⟨.array (.named none target),[]⟩ with
  | .ok 23, .ok 17000, .ok 17001 =>
    match accepted : registerPL source r (some s) [] 1024 outer with
    | .ok reg =>
      let row := reg.registration.certificate.row
      let ⟨lang⟩ ← requireProof (reg.registration.certificate.lang.name = "plpgsql")
      let ⟨dest⟩ ← requireProof (row.schema = "public")
      let ⟨nonStrict⟩ ← requireProof (row.strict = false)
      let ⟨shape⟩ ← requireProof (rowShape row = expected)
      return ⟨outer,names,original,why,s,rfl,integer,domain,companion,enabled,reg,accepted,lang,dest,nonStrict,shape⟩
    | _ => none
  | _, _, _ => none

end SignatureRegistration
end SQLean.InitialCatalog
