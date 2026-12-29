import SQLean.DDLContract.Spec

namespace SQLean.TypeDefinitionContract
open Advanced

def profileName := "sqlean-pg16-type-definitions-v0.1"

structure Id where
  schema : Name
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure FieldType where
  name : Name
  modifier : Int
  collation : Option Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure Attribute where
  name : Name
  type : FieldType
  deriving Repr, BEq, DecidableEq, Inhabited

structure Constraint where
  name : Name
  predicate : DomainPredicate
  validated : Bool
  dropClear : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Domain where
  id : Id
  owner : Name
  base : FieldType
  defaultValue : Option Int
  notNull : Bool
  constraints : List Constraint
  /-- All relevant stored domain values. None denotes incomplete or nested dependencies. -/
  values : Option (List (Option Int))
  deriving Repr, BEq, DecidableEq, Inhabited

structure Composite where
  id : Id
  owner : Name
  /-- Dropping an attribute leaves its physical position allocated. -/
  slots : List (Option Attribute)
  independent : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure BaseType where
  id : Id
  owner : Name
  length : Int
  storage : Name
  /-- No domains or other descendants whose type storage would require an update. -/
  noDomains : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  actor : Name
  superuser : Bool
  ownedRoles : List Name
  schemas : List Name
  usableSchemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  searchPath : List Name
  closedNames : List Name
  builtinUsage : List Name
  otherTypes : List Id
  otherRelations : List Id
  domains : List Domain
  composites : List Composite
  bases : List BaseType
  deriving Repr, BEq, DecidableEq, Inhabited

def fieldType (t : DataType) : Option FieldType := match t.name,t.modifiers with
  | .smallInt,[] => some ⟨"int2",-1,none⟩
  | .int,[] => some ⟨"int4",-1,none⟩
  | .bigInt,[] => some ⟨"int8",-1,none⟩
  | .bool,[] => some ⟨"bool",-1,none⟩
  | .text,[] => some ⟨"text",-1,some "default"⟩
  | .varchar,[] => some ⟨"varchar",-1,some "default"⟩
  | .varchar,[n] => if 0 < n && n ≤ 10485760 then some ⟨"varchar",Int.ofNat n+4,some "default"⟩ else none
  | _,_ => none

def rank (type : FieldType) : Option Nat := match type.name with
  | "int2" => some 15 | "int4" => some 31 | "int8" => some 63 | _ => none

def fits (type : FieldType) (n : Int) := (rank type).any fun bits => -(2^bits : Int) ≤ n && n < (2^bits : Int)

def defaultFor (type : FieldType) : DomainDefault → Option (Option Int)
  | .null => some none
  | .integer n => if fits type n then some (some n) else none
  | .quoted s => do
    let n ← s.toInt?
    guard (s == toString n && fits type n)
    return some n

def accepts (p : DomainPredicate) (v : Option Int) : Bool := match p,v with
  | .isNull neg,x => if neg then x.isSome else x.isNone
  | .compare ..,none => true
  | .compare op b,some a => match op with
    | .eq => a == b | .ne => a != b | .lt => a < b | .le => a ≤ b | .gt => a > b | .ge => a ≥ b

def boundedTest : DomainPredicate → Bool
  | .isNull _ => true
  | .compare _ n => -(2^63 : Int) ≤ n && n < (2^63 : Int)

def owns (s : State) (owner : Name) := s.superuser || s.actor == owner || s.ownedRoles.contains owner
def allTypeIds (s : State) := s.domains.map (·.id) ++ s.composites.map (·.id) ++ s.bases.map (·.id) ++ s.otherTypes
def arrayId (id : Id) : Id := ⟨id.schema,"_" ++ id.name⟩
def target (s : State) (ns : Option Name) (n : Name) := (ns <|> s.creationSchema).map (fun x => Id.mk x n)
def resolved (s : State) (ns : Option Name) (n : Name) :=
  (ns.map List.singleton |>.getD s.searchPath).map (fun x => Id.mk x n) |>.find? (allTypeIds s).contains

/-- ALTER TYPE ... ATTRIBUTE goes through PostgreSQL's relation lookup. A domain
can hide a type name without hiding the standalone composite relation. -/
def resolvedComposite (s : State) (ns : Option Name) (n : Name) :=
  let relations := s.composites.map (·.id) ++ s.otherRelations
  (ns.map List.singleton |>.getD s.searchPath).map (fun x => Id.mk x n) |>.find? relations.contains

def legal (s : State) := Id.run do
  let ids := allTypeIds s
  let okId := fun (i : Id) => s.schemas.contains i.schema && DDLContract.exactName i.name
  return DDLContract.exactName s.actor && s.schemas.Nodup && s.schemas.all DDLContract.exactName &&
    s.usableSchemas.all s.schemas.contains && s.createSchemas.all s.schemas.contains &&
    s.creationSchema.all s.schemas.contains && s.searchPath.all s.usableSchemas.contains &&
    s.searchPath.head? == some "pg_catalog" && s.searchPath.Nodup && s.closedNames.all DDLContract.exactName &&
    ids.Nodup && ids.all okId && s.otherRelations.Nodup && s.otherRelations.all okId &&
    ((s.composites.map (·.id)) ++ s.otherRelations).Nodup &&
    s.domains.all (fun d => (rank d.base).isSome && d.base.modifier == -1 && d.base.collation.isNone &&
      DDLContract.exactName d.owner && d.defaultValue.all (fits d.base) && (d.constraints.map (·.name)).Nodup &&
      d.constraints.all (fun c => DDLContract.exactName c.name && boundedTest c.predicate) &&
      d.values.all (·.all (fun v => v.all (fits d.base) && (!d.notNull || v.isSome) &&
        d.constraints.all fun c => !c.validated || accepts c.predicate v))) &&
    s.composites.all (fun c => c.slots.length ≤ 1600 && DDLContract.exactName c.owner &&
      ((c.slots.filterMap id).map (·.name)).Nodup) &&
    s.bases.all (fun b => DDLContract.exactName b.owner && ["plain","external","extended","main"].contains b.storage)

def fresh (s : State) (id : Id) (composite : Bool) :=
  s.closedNames.contains id.name && s.createSchemas.contains id.schema && !id.schema.startsWith "pg_" &&
  id.schema != "information_schema" && (arrayId id).name.utf8ByteSize ≤ 63 &&
  !(allTypeIds s).contains id && !(allTypeIds s).contains (arrayId id) && (!composite || !s.otherRelations.contains id)

def newDomain (id : Id) (owner : Name) (base : FieldType) : Domain :=
  ⟨id,owner,base,none,false,[],some []⟩

def addCheck (d : Domain) (n : Name) (p : DomainPredicate) (skip : Bool) : Domain :=
  {d with constraints := d.constraints ++ [⟨n,p,!skip,true⟩]}

def createDomain (s : State) (d : Domain) : State :=
  {s with otherTypes := s.otherTypes ++ [arrayId d.id], domains := s.domains ++ [d]}

def updateDomain (s : State) (d : Domain) : State :=
  {s with domains := s.domains.map fun old => if old.id == d.id then d else old}

def updateComposite (s : State) (c : Composite) : State :=
  {s with composites := s.composites.map fun old => if old.id == c.id then c else old}

def updateStorage (s : State) (b : BaseType) (storage : Name) : State :=
  {s with bases := s.bases.map fun old => if old.id == b.id then {old with storage} else old}

inductive DomainStep (d : Domain) : DomainAlter → Domain → Prop where
  | setDefault (coerced : defaultFor d.base v = some value) : DomainStep d (.defaultValue (some v)) {d with defaultValue := value}
  | dropDefault : DomainStep d (.defaultValue none) {d with defaultValue := none}
  | nullability (safe : !b || d.notNull || d.values.any (·.all Option.isSome)) : DomainStep d (.nullability b) {d with notNull := b}
  | add (fresh : !(d.constraints.map (·.name)).contains n) (test : boundedTest p)
      (safe : skip || d.values.any (·.all (accepts p))) : DomainStep d (.addCheck n p skip) (addCheck d n p skip)
  | validate (found : d.constraints.find? (·.name == n) = some c) (safe : c.validated || d.values.any (·.all (accepts c.predicate))) :
      DomainStep d (.validate n) {d with constraints := d.constraints.map fun x => if x.name == n then {x with validated := true} else x}
  | drop (found : d.constraints.find? (·.name == n) = some c) (clear : c.dropClear = true) :
      DomainStep d (.dropCheck n guarded cascade) {d with constraints := d.constraints.filter (·.name != n)}
  | absent (missing : !(d.constraints.map (·.name)).contains n) : DomainStep d (.dropCheck n true cascade) d

inductive Clauses : Domain → List DomainClause → Domain → Prop where
  | nil : Clauses d [] d
  | defaultValue (step : DomainStep d (.defaultValue (some v)) next) (tail : Clauses next rest result) :
      Clauses d (.defaultValue v :: rest) result
  | nullability (step : DomainStep d (.nullability b) next) (tail : Clauses next rest result) :
      Clauses d (.nullability b :: rest) result
  | check (step : DomainStep d (.addCheck n p false) next) (tail : Clauses next rest result) :
      Clauses d (.check n p :: rest) result

def consistent (cs : List DomainClause) := (cs.filter (· matches .defaultValue _)).length ≤ 1 &&
  !(cs.contains (.nullability false) && cs.contains (.nullability true))

/-- Attribute types bind in a stock path headed by pg_catalog. A catalog
spelling such as int4 is distinct in the AST from the INTEGER keyword. -/
def scalarAttribute (t : DataType) : Option FieldType :=
  fieldType t <|> match t.name,t.modifiers with
  | .named ns n,[] => do
    guard (ns.all (· == "pg_catalog"))
    guard (["int2","int4","int8","bool","text","varchar","float4","float8","numeric",
      "inet","money","point","timestamp","timestamptz","json","jsonb","tsquery","tsvector"].contains n)
    return ⟨n,-1,if n == "text" || n == "varchar" then some "default" else none⟩
  | .real,[] => some ⟨"float4",-1,none⟩
  | .doublePrecision,[] => some ⟨"float8",-1,none⟩
  | .timestamp,[] => some ⟨"timestamp",-1,none⟩
  | .timestampTZ,[] => some ⟨"timestamptz",-1,none⟩
  | .json,[] => some ⟨"json",-1,none⟩
  | .jsonb,[] => some ⟨"jsonb",-1,none⟩
  | .numeric,[] => some ⟨"numeric",-1,none⟩
  | .numeric,[p] => if 0 < p && p ≤ 1000 then some ⟨"numeric",65536*(p : Int)+4,none⟩ else none
  | .numeric,[p,scale] => if 0 < p && p ≤ 1000 && scale ≤ 1000 then
      some ⟨"numeric",65536*(p : Int)+scale+4,none⟩ else none
  | _,_ => none

/-- A one-dimensional array retains the element collation and needs both
USAGE facts. Scalar-only snapshots remain inconclusive for such fields. -/
def attributeDescriptor (t : DataType) : Option (FieldType × Option Name) := do
  if let some base := scalarAttribute t then return (base,none)
  guard t.modifiers.isEmpty
  let element ← match t.name with
    | .array el => some el
    | .declaredArray el keyword bounds => do
      guard ((keyword || !bounds.isEmpty) && bounds.length ≤ 1)
      some el
    | _ => none
  let base ← scalarAttribute ⟨element,[]⟩
  return (⟨"_" ++ base.name,-1,base.collation⟩,some base.name)

def arrayAttribute (s : State) (t : DataType) : Option FieldType := do
  let (array,some el) ← attributeDescriptor t | none
  guard (s.builtinUsage.contains el)
  return array

def buildAttribute (s : State) (decl : Name × DataType) : Option Attribute := do
  let desc ← attributeDescriptor decl.2
  guard (s.builtinUsage.contains desc.1.name &&
    (DDLContract.exactName decl.1 && desc.2.all s.builtinUsage.contains))
  return ⟨decl.1,desc.1⟩

inductive AttributeStep (s : State) (c : Composite) : CompositeAlter → List (Option Attribute) → Prop where
  | add (typed : buildAttribute s (n,t) = some a) (space : c.slots.length < 1600)
      (fresh : !(c.slots.filterMap id).any (·.name == n)) : AttributeStep s c (.add n t) (c.slots ++ [some a])
  | drop (found : (c.slots.filterMap id).any (·.name == n)) :
      AttributeStep s c (.drop n g) (c.slots.map fun slot => if slot.any (·.name == n) then none else slot)
  | absent (fresh : !(c.slots.filterMap id).any (·.name == n)) : AttributeStep s c (.drop n true) c.slots
  | change (typed : buildAttribute s (n,t) = some a) (found : (c.slots.filterMap id).any (·.name == n)) :
      AttributeStep s c (.change n t) (c.slots.map fun slot => if slot.any (·.name == n) then some a else slot)

inductive Transition (s : State) : TypeDefinition → State → Prop where
  | domain {id : Id} (addr : target s ns n = some id) (space : fresh s id false) (base : fieldType t = some b)
      (usage : s.builtinUsage.contains b.name) (integer : (rank b).isSome) (coherent : consistent cs)
      (rules : Clauses (newDomain id s.actor b) cs d) :
      Transition s ⟨ns,n,.createDomain t cs⟩ (createDomain s d)
  | alterDomain {id : Id} (closed : n ∈ s.closedNames) (addr : resolved s ns n = some id)
      (exists_ : s.domains.find? (·.id == id) = some d) (own : owns s d.owner) (edit : DomainStep d a result) :
      Transition s ⟨ns,n,.alterDomain a⟩ (updateDomain s result)
  | composite {id : Id} (addr : target s ns n = some id) (space : fresh s id true)
      (fields : declarations.mapM (buildAttribute s) = some attrs) (unique : (attrs.map (·.name)).Nodup) (capacity : attrs.length ≤ 1600) :
      Transition s ⟨ns,n,.createComposite declarations⟩
        {s with otherTypes := s.otherTypes ++ [arrayId id],composites := s.composites ++ [⟨id,s.actor,attrs.map some,true⟩]}
  | alterComposite {id : Id} (closed : n ∈ s.closedNames) (addr : resolvedComposite s ns n = some id)
      (exists_ : s.composites.find? (·.id == id) = some c) (own : owns s c.owner) (free : c.independent)
      (edit : AttributeStep s c a slots) : Transition s ⟨ns,n,.alterComposite a cascade⟩ (updateComposite s {c with slots})
  | storage {id : Id} {setting : Name} (closed : n ∈ s.closedNames) (addr : resolved s ns n = some id)
      (exists_ : s.bases.find? (·.id == id) = some b) (own : owns s b.owner)
      (known : ["plain","external","extended","main"].contains setting.toLower)
      (fixed : b.length == -1 || setting.toLower == "plain")
      (plain : setting.toLower != "plain" || b.storage == "plain")
      (privilege : b.storage != "plain" || setting.toLower == "plain" || s.superuser) (free : b.noDomains) :
      Transition s ⟨ns,n,.storage setting⟩ (updateStorage s b setting.toLower)

structure Certificate (input : Option State) (stmt : TypeDefinition) where
  before : State
  supplied : input = some before
  inputValid : legal before = true
  after : State
  step : Transition before stmt after
  outputValid : legal after = true

end SQLean.TypeDefinitionContract
