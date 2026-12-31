import SQLean.SuppliedCreationCatalog
import SQLean.RoutineContract.CompositeArguments
import SQLean.DDLContract.StorageProperties

/-! Registration of a composite type or table whose attributes refer to
supplied table rows. Each source table contributes a row type and one
automatic array type, independently of the number of written brackets. -/
namespace SQLean.SuppliedCompositeCreation
open Advanced SelectContract SuppliedCreationCatalog
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-composite-creation-v0.1"
def conditions := [
  "The supplied ordinary permanent public tables, named indexes, row types and automatic arrays are complete. Each array has the row name prefixed by one underscore. No other public or temporary objects compete.",
  "PostgreSQL 16.15 uses search_path = public, implicit pg_catalog lookup, public as the creation schema and an empty session temporary namespace. Ordinary heap defaults apply without intervening DDL or hooks. The role has USAGE on the named types and schemas, CREATE in public and TEMP on the database.",
  "The projection describes registration and nullable attributes by qualified identity. The logical pg_temp denotes this session's temporary namespace. OID allocation, physical storage and default ACLs are external."]

structure Request where
  name : Name
  composite : Bool
  temporary : Bool
  fields : List (Name × DataType)

def Request.schema (r : Request) := if r.temporary then "pg_temp" else "public"

def request? : Advanced.Statement → Option Request
  | .typeDefinition ⟨ns,n,.createComposite fields⟩ => do
    guard (ns.all (· == "public"))
    return ⟨n,true,false,fields⟩
  | .createTable c => do
    let p := c.options.persistence
    let temp := p == .temporary
    -- CREATE TABLE processes unqualified serial aliases before type lookup.
    -- Qualification and CREATE TYPE both bypass that rewrite.
    guard ((temp || p == .permanent) && c.options == {persistence := p} &&
      c.schema.all (· == (if temp then "pg_temp" else "public")) &&
      !c.ifNotExists && c.constraints.isEmpty && c.columns.all (fun col =>
        (DDLContract.TableStorage.serialType ⟨col.type.name.scalarBase,[]⟩).isNone &&
        col.nullable.isNone && col.defaultValue.isNone && !col.primaryKey && !col.unique))
    return ⟨c.name,false,temp,c.columns.map (fun x => (x.name,x.type))⟩
  | _ => none

private def fresh (s : Snapshot) (r : Request) : Bool :=
  !r.fields.isEmpty && [r.name,"_" ++ r.name].all fun n =>
    TableNamespace.idOK n && !InitialCatalog.relationNames.contains n &&
    !InitialCatalog.catalogNames.contains n && !s.names.relations.contains ("public",n) &&
    !s.names.types.contains ("public",n)

structure Reference where
  schema : Option Name
  name : Name
  dimensions : Nat

private def brackets (t : TypeName) : Nat → TypeName
  | 0 => t
  | n+1 => .array (brackets t n)

def Reference.element (r : Reference) : DataType := ⟨.named r.schema r.name,[]⟩

def Reference.declaration (r : Reference) : DataType :=
  ⟨brackets r.element.name r.dimensions,[]⟩

private def reference? : TypeName → Option Reference
  | .named ns n => some ⟨ns,n,0⟩
  | .array t => do
    let r ← reference? t
    return {r with dimensions := r.dimensions + 1}
  | _ => none

structure Field where
  name : Name
  row : RoutineContract.CompositeArguments.Row
  dimensions : Nat

/-- The element is resolved against the pre-creation catalog. The row
descriptor and its paired type exist before any target is installed. -/
inductive Binding (s : Snapshot) : (Name × DataType) → Field → Prop where
  | resolved (ref : Reference) (written : t = ref.declaration)
      (bounded : ref.dimensions ≤ 6)
      (lookup : RoutineContract.CompositeArguments.resolveRow? false s.catalog
        ⟨none,ref.element,.input⟩ = some row)
      (owner : row.identity = ⟨some "public",ref.name⟩)
      (paired : ("public",ref.name) ∈ s.names.types ∧ ("public","_" ++ ref.name) ∈ s.names.types) :
      Binding s (n,t) ⟨n,row,ref.dimensions⟩

inductive Bindings (s : Snapshot) : List (Name × DataType) → List Field → Prop where
  | nil : Bindings s [] []
  | cons (one : Binding s decl field) (rest : Bindings s ds fs) :
      Bindings s (decl :: ds) (field :: fs)

theorem Bindings.labels (h : Bindings s declarations fields) :
    fields.map Field.name = declarations.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons one _ ih => cases one; simp [ih]

private def bind? (s : Snapshot) (n : Name) (t : DataType) : Option {f // Binding s (n,t) f} := do
  let ref ← reference? t.name
  if ok : t = ref.declaration ∧ ref.dimensions ≤ 6 then
    let some ⟨row,lookup⟩ :=
      (RoutineContract.CompositeArguments.resolveRow? false s.catalog ⟨none,ref.element,.input⟩).attach | none
    if linked : row.identity = ⟨some "public",ref.name⟩ ∧
        ("public",ref.name) ∈ s.names.types ∧ ("public","_" ++ ref.name) ∈ s.names.types then
      return ⟨_,.resolved ref ok.1 ok.2 lookup linked.1 linked.2⟩
  none

private def bindAll? (s : Snapshot) :
    (ds : List (Name × DataType)) → Option {fs // Bindings s ds fs}
  | [] => some ⟨[],.nil⟩
  | (n,t) :: rest => do
    let head ← bind? s n t
    let tail ← bindAll? s rest
    return ⟨_,.cons head.property tail.property⟩

/-- The backing relation of a standalone composite occupies the same
relation and type names as a heap. Use only this projection of schema
creation. The supplied scalar query catalog is not extended here. -/
def Request.backing (r : Request) : CreateTable :=
  {schema := some r.schema, name := r.name,
   columns := r.fields.map fun (n,t) => {name := n, type := t}}

def Request.install (r : Request) (s : Snapshot) :=
  DDLContract.SchemaCreate.applyCreate s.catalog s.names r.backing
    (if r.temporary then some "pg_temp" else none)

def Request.descriptor (r : Request) : CatalogTable :=
  {schema := some r.schema, name := r.name,
   columns := r.backing.columns.map fun c => {c with nullable := some true}}

def Registered (s : Snapshot) (r : Request) (rows : Advanced.Catalog) (ns : TableNamespace.State) : Prop :=
  TableNamespace.wellFormed ns = true ∧ TableNamespace.compatible ns rows = true ∧
  ns.relations = s.names.relations ++ [(r.schema,r.name)] ∧
  ns.types = s.names.types ++ [(r.schema,r.name),(r.schema,"_" ++ r.name)] ∧
  (rows == s.catalog ++ [r.descriptor]) = true

instance (s r rows ns) : Decidable (Registered s r rows ns) := by
  unfold Registered
  infer_instance

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  request : Request
  written : request? stmt = some request
  snapshot : Snapshot
  decoded : snapshot? schema = some snapshot
  valid : ViewDefinitionContract.legal snapshot.names {} snapshot.tables = true
  environment : EnvironmentEvidence .basicV37 snapshot.catalog []
  available : fresh snapshot request = true
  fields : List Field
  bound : Bindings snapshot request.fields fields
  rows : Advanced.Catalog
  after : TableNamespace.State
  created : request.install snapshot = .ok (rows,after)
  registered : Registered snapshot request rows after

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  let some ⟨r,written⟩ := (request? stmt).attach | none
  let some ⟨s,decoded⟩ := (snapshot? schema).attach | none
  if ok : ViewDefinitionContract.legal s.names {} s.tables = true ∧ fresh s r = true then
    let env ← (checkEnvironment .basicV37 s.catalog []).toOption
    match h : r.install s with
    | .ok (rows,after) =>
      if post : Registered s r rows after then
        let fields ← bindAll? s r.fields
        return ⟨r,written,s,decoded,ok.1,env.down,ok.2,fields.val,fields.property,rows,after,h,post⟩
    | .error _ => none
  none

private def Field.json (f : Field) : Json :=
  let id := f.row.identity
  let identity := fun (n : Name) => Json.mkObj [("schema",toJson id.schema),("name",toJson n)]
  let stored := if f.dimensions == 0 then id.name else "_" ++ id.name
  Json.mkObj [("name",toJson f.name),("rowType",identity id.name),("type",identity stored),
    ("dimensions",toJson f.dimensions),("nullable",toJson true),("collation",.null)]

def Certificate.report (c : Certificate schema stmt) : Json :=
  let r := c.request
  Json.mkObj [("schema",toJson r.schema),("name",toJson r.name),
    ("kind",toJson (if r.composite then "composite" else "table")),("temporary",toJson r.temporary),
    ("arrayName",toJson ("_" ++ r.name)),("fields",toJson (c.fields.map Field.json))]

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  proof : Certificate schema statement

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok stmt => return ⟨grammar,actions,stmt,parsed,← check? schema stmt⟩
    | .error _ => none
  else none

end SQLean.SuppliedCompositeCreation
