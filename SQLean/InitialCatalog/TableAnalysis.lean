import Lean.Data.Json
import SQLean.InitialCatalog.Query
import SQLean.PgCatalogContract.Inventory
import SQLean.DDLContract.Spec

/-! First-error judgments and catalog projections for CREATE TABLE.
Each invocation starts in the same unmodified database. In particular,
a previous temporary table cannot supply a parent or a referenced key. -/
namespace SQLean.InitialCatalog.TableAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-stock-table-analysis-v0.1"

def conditions : List String :=
  ["PostgreSQL 16.15, UTF8, stock pg_catalog first, empty public schema, fresh bootstrap owner with TEMP privilege. No temporary namespace, user objects, hooks, concurrent DDL or system table modification override.",
   "Each declaration runs independently with default heap, B-tree and tablespace settings. A successful command projects the new columns, primary key and inheritance link. Fresh object OIDs, physical storage and the temporary namespace number remain external."]

def relevant : Advanced.Statement → Bool
  | .createTable _ => true
  | _ => false

structure Attribute where
  name : Name
  typeOid : Nat
  notNull : Bool
  collationOid : Nat
  deriving BEq

structure Effect where
  target : Name
  temporary : Bool
  columns : List Attribute
  parent : Option Name := none
  copied : Option Name := none
  primary : Option (Name × Name) := none

def Effect.json (e : Effect) : Json :=
  let inherited := e.parent.isSome
  let attrs := e.columns.map fun a =>
    Json.mkObj [("name", toJson a.name), ("typeOid", toJson a.typeOid),
      ("notNull", toJson a.notNull), ("collationOid", toJson a.collationOid),
      ("isLocal", toJson (!inherited)), ("inheritanceCount", toJson (if inherited then 1 else 0))]
  let keys := e.primary.toList.map fun (index,col) =>
    Json.mkObj [("name", toJson index), ("column", toJson col),
      ("primary", toJson true), ("unique", toJson true)]
  Json.mkObj [("schema", toJson (if e.temporary then "pg_temp" else "public")),
    ("name", toJson e.target), ("persistence", toJson (if e.temporary then "t" else "p")),
    ("columns", toJson attrs), ("keys", toJson keys),
    ("parent", toJson e.parent), ("copiedFrom", toJson e.copied)]

inductive Verdict where
  | reject (state detail : String)
  | create (effect : Effect)

structure Decision where
  rule : String
  verdict : Verdict

private def reject (rule code detail : String) : Decision := ⟨rule,.reject code detail⟩

private def destination (c : CreateTable) : Bool :=
  if c.options.persistence == .temporary then c.schema.isNone
  else c.options.persistence == .permanent && c.schema.all (· == "public")

private def simpleOptions (c : CreateTable) : Bool :=
  c.options == {persistence := c.options.persistence}

private def integer (a : Column) : Bool :=
  [TypeName.int,.bigInt,.smallInt].contains a.type.name && a.type.modifiers.isEmpty &&
    DDLContract.userColumn a.name && a.defaultValue.isNone && !a.unique

private def intAttribute (a : Column) : Attribute :=
  ⟨a.name, match a.type.name with | .smallInt => 21 | .bigInt => 20 | _ => 23,
    a.primaryKey || a.nullable == some false, 0⟩

private def simple (c : CreateTable) : Option Decision := do
  guard (simpleOptions c && !c.columns.isEmpty && c.columns.length ≤ 1600 && c.columns.all integer)
  let names := c.columns.map (·.name)
  let plain := c.columns.all (!·.primaryKey) && c.constraints.isEmpty
  if c.schema.any unknownSchema then
    guard (plain && c.options.persistence == .permanent && c.schema.all TableNamespace.idOK)
    return reject "target-namespace" "3F000" "The requested creation schema is absent"
  guard (destination c)
  if !names.Nodup then
    guard plain
    return reject "duplicate-column" "42701" "Two column declarations have the same name"
  if plain then
    -- The temp namespace can take a name visible in pg_catalog.
    guard (c.options.persistence == .temporary && relationNames.contains c.name)
    return ⟨"temporary-shadow",.create {target := c.name, temporary := true, columns := c.columns.map intAttribute}⟩
  let [.unique [key]] := c.constraints | none
  guard (DDLContract.userColumn key)
  if !names.contains key then
    guard (c.columns.all (!·.primaryKey))
    return reject "key-column" "42703" "The UNIQUE key names an undeclared column"
  -- transformIndexConstraints keeps the primary key when its unnamed
  -- unique index has identical keys, options and deferrability.
  let [primary] := c.columns.filter (·.primaryKey) | none
  guard (primary.name == key && primary.nullable != some true && c.name.utf8ByteSize ≤ 58)
  return ⟨"coalesced-key",.create {
    target := c.name, temporary := c.options.persistence == .temporary,
    columns := c.columns.map intAttribute, primary := some (c.name ++ "_pkey",key)}⟩

/-- Only unqualified or explicitly pg_catalog names resolve to a
catalog relation. Views and incomplete inventories are not parents. -/
private def stock? (src : TableDefinitionRef) : Option PgCatalogContract.Relation := do
  guard (src.schema.all (· == "pg_catalog"))
  PgCatalogContract.relations.find? (fun r => r.name == src.name && r.kind == "r")

def stockAttribute (f : PgCatalogContract.Field) : Attribute :=
  ⟨f.name, f.oid, !f.nullable, if f.collation.isSome then 950 else 0⟩

def copyEffect (name : Name) (r : PgCatalogContract.Relation) (temporary inherits : Bool) : Effect :=
  {target := name, temporary, columns := r.fields.map stockAttribute,
   parent := if inherits then some r.name else none,
   copied := if inherits then none else some r.name}

theorem copyOrder (n : Name) (r : PgCatalogContract.Relation) (t inh : Bool) :
    (copyEffect n r t inh).columns.map Attribute.name = r.fields.map PgCatalogContract.Field.name := by
  simp [copyEffect, List.map_map, Function.comp_def, stockAttribute]

theorem copyNoKey (n : Name) (r : PgCatalogContract.Relation) (t inh : Bool) :
    (copyEffect n r t inh).primary = none := rfl

private def copy? (c : CreateTable) : Option Decision := do
  guard (destination c && c.columns.isEmpty && c.constraints.isEmpty)
  let (src, inherits) ← match c.options.inherits, c.options.likeTable with
    | [src], none => do
      guard (c.options == {inherits := [src]})
      pure (src,true)
    | [], some (src,[]) => do
      guard (c.options == {persistence := c.options.persistence, likeTable := some (src,[])})
      pure (src,false)
    | _, _ => none
  let r ← stock? src
  guard (c.name != r.name && !r.fields.isEmpty && r.fields.all (fun f => f.collation.all (· == .c)))
  return ⟨if inherits then "inherit-catalog" else "like-catalog",
    .create (copyEffect c.name r (c.options.persistence == .temporary) inherits)⟩

private def missingCollation (a : Column) (rules : List TableRule) : Option Decision := do
  guard (a == {name := a.name, type := a.type})
  let ⟨none,.collate ["public",coll],[]⟩ :: rest := rules | none
  guard (TableNamespace.idOK coll && (rest.isEmpty || rest == [⟨none,.nullable false,[]⟩]))
  match a.type.name,a.type.modifiers with
  | .varchar, [n] => guard (n > 0 && n ≤ 10485760)
  | .varchar, [] | .text, [] => pure ()
  | _, _ => none
  return reject "column-collation" "42704" "There is no collation in the empty public schema"

private def reference? (a : Column) (rules : List TableRule) : Option Decision := do
  guard (integer a && !a.primaryKey)
  let [⟨none,.references [] target [k] [] none,[]⟩] := rules | none
  guard (TableNamespace.idOK target.name && DDLContract.userColumn k)
  if target.schema == some "pg_temp" then
    return reject "reference-namespace" "3F000" "The session has no temporary namespace"
  let _ ← stock? target
  return reject "system-reference" "42501" "A foreign key cannot install triggers on a protected system catalog"

private def exclusion? (c : CreateTable) (a : Column) (rule : TableRule) : Option Decision := do
  guard (integer a && !a.primaryKey && rule.attributes.isEmpty && rule.name.all TableNamespace.idOK)
  let .exclude method [(key,op)] none index := rule.clause | none
  guard (method.all (· == "btree") && index == {} && op.qualifiers.isEmpty && !op.decorated &&
    key == ⟨.column a.name,none,none,[],none,none⟩)
  if ["<>","!="].contains op.symbol then
    return reject "exclusion-family" "42809" "The inequality operator is outside the B-tree integer operator family"
  guard (op.symbol == "=" && rule.name == some c.name)
  return reject "index-name" "42P07" "The exclusion index would use the new table's own relation name"

private def ordered? (c : CreateTable) : Option Decision := do
  guard (destination c && c.options.persistence == .permanent && c.constraints.isEmpty &&
    c.options == {declarations := c.options.declarations})
  let [a] := c.columns | none
  guard (DDLContract.userColumn a.name)
  match c.options.declarations with
  | [.column col rules] => do
    guard (a == col)
    missingCollation a rules <|> reference? a rules
  | [.column col [],.rule rule] => do
    guard (a == col)
    exclusion? c a rule
  | _ => none

def derive (reason : String) (stmt : Advanced.Statement) : Option Decision := do
  guard (reason == "ddl_shape")
  let .createTable c := stmt | none
  guard (TableNamespace.idOK c.name && !c.ifNotExists && (DDLContract.actionError stmt).isNone)
  simple c <|> copy? c <|> ordered? c

structure Result where
  stmt : Advanced.Statement
  reason : String
  decision : Decision
  derived : derive reason stmt = some decision

def Result.issue (r : Result) : Option SelectContract.Diagnostic :=
  match r.decision.verdict with
  | .reject code message => some ⟨"postgresql." ++ code,message⟩
  | .create _ => none

def Result.unchanged (r : Result) : Bool := r.issue.isSome

def Result.json (r : Result) : Json :=
  let (state, effect) := match r.decision.verdict with
    | .reject code _ => (code,Json.null)
    | .create e => ("00000",e.json)
  Json.mkObj [("rule",toJson r.decision.rule),("sqlstate",toJson state),("effect",effect)]

theorem Result.unique (a b : Result) (stmt : a.stmt = b.stmt) (reason : a.reason = b.reason) :
    a.decision = b.decision := by
  have h := a.derived
  rw [stmt,reason,b.derived] at h
  exact (Option.some.inj h).symm

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  let ⟨decision,h⟩ ← (derive reason stmt).attach
  return ⟨stmt,reason,decision,h⟩

end SQLean.InitialCatalog.TableAnalysis
