import SQLean.RoutineContract.NamespaceSignature
import SQLean.PLpgSQL.ResolvedLocals
import SQLean.InitialCatalog.Relations

/-! PL/pgSQL CREATE authorization and the first missing local declaration.
No object OIDs or runtime values are available in a names-only inventory.
A body compilation result is independent of the registration check. -/
namespace SQLean.PLpgSQL.DeclarationLookup
open Advanced
open RoutineContract.SQLSignature
open Lean (Json toJson)

private def permanent (name : Name) : Bool :=
  name != "pg_temp" && !name.startsWith "pg_temp_" && !name.startsWith "pg_toast"

/-- CREATE privilege is required even for a compatible replacement and
even if every declaration and statement would typecheck. -/
structure Denied (s : TableNamespace.State) (r : Routine) : Prop where
  ordinary : r.schema ≠ some "pg_temp"
  listed : r.schema.getD s.creationSchema ∈ s.namespaces
  blocked : r.schema.getD s.creationSchema ∉ s.createSchemas

private theorem Denied.impossible (d : Denied s r)
    {c : LanguageRoutineContract.State}
    (destination : c.creationSchema = s.creationSchema)
    (rights : c.createSchemas = s.createSchemas)
    (resolved : LanguageRoutineContract.creationNamespace c r.schema = .ok ns)
    (permitted : ns ∈ c.createSchemas) : False := by
  have target : r.schema.getD s.creationSchema = ns := by
    cases eq : r.schema with
    | none => simpa [eq,LanguageRoutineContract.creationNamespace,destination] using resolved
    | some name =>
      have notTemp : name ≠ "pg_temp" := by simpa [eq] using d.ordinary
      simpa [eq,LanguageRoutineContract.creationNamespace,notTemp] using resolved
  exact d.blocked (by rwa [target,← rights])

theorem Denied.excludes (d : Denied s r)
    {c : LanguageRoutineContract.State}
    (destination : c.creationSchema = s.creationSchema)
    (rights : c.createSchemas = s.createSchemas) :
    ¬ LanguageRoutineContract.BuiltinAccess r (some c) := by
  intro access
  cases access with
  | registered access =>
    obtain ⟨a⟩ := access
    exact d.impossible destination rights a.target a.create

theorem Denied.noRegistration (d : Denied s r)
    {c : LanguageRoutineContract.State} {header : RoutineDeclaration}
    (destination : c.creationSchema = s.creationSchema)
    (rights : c.createSchemas = s.createSchemas)
    (written : header.schema = r.schema) (body : String → Prop) :
    ¬ Nonempty (LanguageRoutineContract.Certificate c header body) := by
  rintro ⟨cert⟩
  exact d.impossible destination rights (written ▸ cert.targetSchema) cert.create

def denied? (s : TableNamespace.State) (r : Routine) : Option (PLift (Denied s r)) := do
  guard (r.body matches .plpgsql _)
  let target := r.schema.getD s.creationSchema
  guard (TableNamespace.idOK target && permanent target && target != "pg_catalog" &&
    (r.schema.isSome || s.searchPath.contains target))
  if ordinary : r.schema ≠ some "pg_temp" then
    if listed : target ∈ s.namespaces then
      if blocked : target ∉ s.createSchemas then return ⟨⟨ordinary,listed,blocked⟩⟩
  none

def Denied.report {s r} (_ : Denied s r) : Json :=
  Json.mkObj [("schema",toJson (r.schema.getD s.creationSchema)),("permission","CREATE")]

def permissionConditions := [
  "On PostgreSQL 16.15 the supplied creation schema and effective CREATE privileges cover the named target. No temporary alias, privilege changes or interfering hooks."]

/-- %ROWTYPE and table.column%TYPE both need a relation. The latter
falls back to parsing a type name including the percent token when the
anchor cannot bind. This gives a syntax error instead of 42P01. -/
inductive Lookup where
  | nominal (ref : Reference) (typeRef : Bool)
  | anchor (schema : Option Name) (relation : Name) (column : Option Name)

def Lookup.code : Lookup → String
  | .nominal _ false => "42704"
  | .nominal _ true => "42601"
  | .anchor _ _ none => "42P01"
  | .anchor _ _ (some _) => "42601"

def Lookup.report : Lookup → Json
  | .nominal ref typeRef => Json.mkObj [("type",toJson ref.name),("schema",toJson ref.schema),
      ("array",toJson ref.array),("typeRef",toJson typeRef)]
  | .anchor ns n c => Json.mkObj [("relation",toJson n),("schema",toJson ns),("column",toJson c)]

def anchorPath (path : List Name) (schema : Option Name) :=
  (schema.map List.singleton).getD path

structure NoRelation (s : TableNamespace.State) (ns : Option Name) (name : Name) : Prop where
  searched : ns.all s.searchPath.contains = true
  absent : (anchorPath s.searchPath ns).all (fun sc => !s.relations.contains (sc,name)) = true

theorem NoRelation.excludes (d : NoRelation s ns n)
    (h : PostgresGrammar.TypedModes.NamespaceTypes.Extends s c) :
    ∀ id ∈ c.relations, id.schema ∈ anchorPath c.searchPath ns → id.name ≠ n := by
  rw [h.path]
  intro id member visible eq
  have inPath : id.schema ∈ s.searchPath := by
    cases ns with
    | none => exact visible
    | some sc =>
      have visible : id.schema = sc := List.mem_singleton.mp visible
      rw [visible]
      simpa using d.searched
  have clear := List.all_eq_true.mp d.absent id.schema visible
  have known : (id.schema,n) ∈ s.relations := eq ▸ h.relation id member inPath
  simp [known] at clear

inductive Missing (s : TableNamespace.State) : Lookup → Prop where
  | nominal (failure : Namespace.Missing s ref) : Missing s (.nominal ref typeRef)
  | anchor (failure : NoRelation s ns n) : Missing s (.anchor ns n col)

/-- A completion can supply descriptors and type OIDs, but it cannot
satisfy the compiler lookup selected by the proof. -/
def Lookup.Bound (types : LanguageRoutineContract.State) (rels : NominalContract.Snapshot) :
    Lookup → Prop
  | .nominal ref _ => ∃ oid, LanguageRoutineContract.typeOid types ref.written = .ok oid
  | .anchor ns n _ => ∃ id ∈ rels.relations, id.schema ∈ anchorPath rels.searchPath ns ∧ id.name = n

theorem Missing.excludes (d : Missing s k) (ht : Namespace.Extends s types)
    (hr : PostgresGrammar.TypedModes.NamespaceTypes.Extends s rels) :
    ¬ Lookup.Bound types rels k := by
  cases d with
  | nominal failure =>
    rintro ⟨oid,ok⟩
    rw [failure.failed ht] at ok
    contradiction
  | anchor failure =>
    rintro ⟨id,mem,visible,name⟩
    exact failure.excludes hr id mem visible name

private def absent? (s : TableNamespace.State) : (l : Lookup) → Option (PLift (Missing s l))
  | .nominal ref _ => do
    if spell : ConversionContract.nameOk ref.name then
      if listed : ref.schema.all s.searchPath.contains then
        if miss : (anchorPath s.searchPath ref.schema).all
            (PostgresGrammar.TypedModes.NamespaceTypes.absent s ref.name) then
          return ⟨.nominal ⟨spell,listed,miss⟩⟩
    none
  | .anchor ns n _ => do
    guard (!InitialCatalog.relationNames.contains n && !InitialCatalog.informationSchemaNames.contains n)
    if listed : ns.all s.searchPath.contains then
      if miss : (anchorPath s.searchPath ns).all (fun sc => !s.relations.contains (sc,n)) then
        return ⟨.anchor ⟨listed,miss⟩⟩
    none

private def simple (t : DataType) : Bool :=
  t.modifiers.isEmpty && (t.name matches .int | .bigInt | .smallInt | .bool | .text | .varchar |
    .numeric | .real | .doublePrecision | .date | .timestamp | .uuid | .bytea)

/-- Only step past plain, uninitialized built-in locals and RECORD.
An unresolved earlier declaration always blocks a later diagnosis. -/
private def preceding? : PLDeclaration → Option Name
  | .recordVar n => some n
  | .scalar ⟨n,t,false,false,none⟩ => if simple t then some n else none
  | _ => none

private def target? (bound : List Name) (d : PLDeclaration) : Option (Name × Lookup) := do
  let anchor := fun (n : Name) (ns : Option Name) (rel : Name) (col : Option Name) => do
    guard (ns.all TableNamespace.idOK && TableNamespace.idOK rel && col.all TableNamespace.idOK)
    guard (!(rel :: ns.toList).any bound.contains)
    return (n,Lookup.anchor ns rel col)
  match d with
  | .scalar ⟨n,t,false,false,_⟩ =>
    let .named ns name := t.name.scalarBase | none
    let ref : Reference := ⟨ns,name,t.name.isArray⟩
    guard (t == ref.written && ns.all TableNamespace.idOK && TableNamespace.idOK name)
    return (n,.nominal ref false)
  | .typeRef n [t] false false none none =>
    -- A single %TYPE name checks lexical variables before scalar pg_type.
    -- Omit special PL names and positional parameter aliases.
    guard (TableNamespace.idOK t && !bound.contains t && !t.startsWith "tg_" &&
      !t.startsWith "$" && !["sqlstate","sqlerrm"].contains t)
    return (n,.nominal ⟨none,t,false⟩ true)
  | .rowType n ns rel | .rowSpecified n ns rel .. => anchor n ns rel none
  -- Only the first formal precedes every other cursor-local binding.
  | .anchoredCursor n _ _ ((_,.rowType ns rel) :: _) => anchor n ns rel none
  | .anchoredCursor n _ _ ((_,.typeRef [rel,col]) :: _) => anchor n none rel (some col)
  | .anchoredCursor n _ _ ((_,.typeRef [ns,rel,col]) :: _) => anchor n (some ns) rel (some col)
  | .typeRef n [rel,col] false false none none => anchor n none rel (some col)
  | .typeRef n [ns,rel,col] false false none none => anchor n (some ns) rel (some col)
  | _ => none

structure Site where
  position : Nat
  localName : Name
  lookup : Lookup

private def locate? (outerNames : List Name) (p : PLProgram) : Option Site := do
  let .declared declarations _ .done := p | none
  let prior := declarations.takeWhile (preceding? · |>.isSome)
  let names := prior.filterMap preceding?
  let d ← declarations[prior.length]?
  let (localName,lookup) ← target? (outerNames ++ names ++ ["found","new","old"]) d
  guard ((localName :: names).Nodup && (localName :: names).all TableNamespace.idOK)
  return ⟨prior.length + 1,localName,lookup⟩

structure Refusal (s : TableNamespace.State) (outerNames : List Name) (p : PLProgram) where
  site : Site
  selected : locate? outerNames p = some site
  failed : Missing s site.lookup

theorem Refusal.excludes (d : Refusal s names p) (ht : Namespace.Extends s types)
    (hr : PostgresGrammar.TypedModes.NamespaceTypes.Extends s rels) :
    ¬ Lookup.Bound types rels d.site.lookup := d.failed.excludes ht hr

def compilationPath (s : TableNamespace.State) : Bool :=
  s.searchPath.head? == some "pg_catalog" && s.searchPath.all permanent

def decide? (s : TableNamespace.State) (names : List Name) (p : PLProgram) :
    Option (Refusal s names p) := do
  guard (compilationPath s)
  let ⟨site,h⟩ ← (locate? names p).attach
  let ⟨bad⟩ ← absent? s site.lookup
  return ⟨site,h,bad⟩

def header (r : Routine) : Bool :=
  r.properties.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.defaults.isEmpty &&
  r.arguments.all (fun a => a.mode == .input && a.name.all TableNamespace.idOK && simple a.type) &&
  RoutineContract.signatureNamesValid r &&
  match r.result with
  | .voidFunction | .procedure => true
  | .scalar t => simple t || t == ⟨.named none "record",[]⟩ ||
      (r.arguments.isEmpty && t == ⟨.named none "trigger",[]⟩)
  | _ => false

def conditions := [
  "When the PostgreSQL 16.15 PL/pgSQL compiler enters the supplied block, pg_catalog is unmodified and first. The namespace inventory covers every type and relation on the effective search path. No concurrent DDL or hooks.",
  "Stock compiler options and language privileges. A named body judgment concerns compilation independently of any earlier registration failure."]

def Refusal.report {s names p} (d : Refusal s names p) : Json :=
  Json.mkObj [("stage","compilation"),("sqlstate",toJson d.site.lookup.code),
    ("position",toJson d.site.position),("variable",toJson d.site.localName),("lookup",d.site.lookup.report)]

def Refusal.issue {s names p} (d : Refusal s names p) : SelectContract.Diagnostic :=
  ⟨"postgresql." ++ d.site.lookup.code,match d.site.lookup with
    | .nominal _ false => "The declared local type has no visible binding"
    | .nominal _ true => "No variable or type can bind the %TYPE declaration"
    | .anchor _ _ none => "The %ROWTYPE relation has no visible binding"
    | .anchor _ _ (some _) => "The relation for %TYPE is absent and the percent token cannot form a type name"⟩

end SQLean.PLpgSQL.DeclarationLookup
