import SQLean.InitialCatalog.Transfer

/-! Conditional static admission for COPY TO. The checked projection is a
column descriptor with format and endpoint permission. It contains no
capability to open a destination, run a command or deliver any data. -/
namespace SQLean.InitialCatalog.ChannelAnalysis
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-stock-channel-analysis-v0.1"

def conditions : List String := [
  "PostgreSQL 16.15 bootstrap superuser sqlean_test in database postgres, UTF8, default search path, empty public schema, no temporary namespace, hooks or concurrent DDL.",
  "Stock pg_catalog heaps, live attributes, grants and row-security flags. Permission to request server-side COPY channels is assumed for the bootstrap role.",
  "Static COPY TO descriptor and options only. External I/O, file availability, program execution, delivery and success at runtime are outside this contract."]

def relevant : Advanced.Statement → Bool
  | .copyCommand _ => true
  | _ => false

inductive Source where
  | heap (r : PgCatalogContract.Relation)
  | literal
  deriving Repr, BEq

def Source.tables : Source → Catalog
  | .heap r => [r.table ⟨PgCatalogContract.relations⟩]
  | .literal => []

def Source.inventory : Source → CopyContract.State
  | .heap r =>
    let access : CopyContract.Relation :=
      ⟨"pg_catalog",r.name,[],r.fields.map (·.name),[],[],false,false,false⟩
    { Transfer.copyState with relations := [access] }
  | .literal => Transfer.copyState

private def simpleQuery (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  unless q == {body := .select {items := s.items}} do return false
  match s.items with
  | [] => return true
  | [.expression (.literal (.int n)) alias] => return n ≤ 2147483647 && alias.all TableNamespace.idOK
  | _ => return false

/-- The only ordinary sources here are complete stock heaps. In
particular a system view cannot take this route. Query exports are
limited to a closed SELECT with zero columns or one integer constant. -/
def source? (c : CopyCommand) : Option Source := do
  guard (!c.fromInput && c.predicate.isNone)
  match c.subject with
  | .relation id [] =>
    guard (c.endpoint == .stdout && c.options.isEmpty && id.database.all (· == "postgres")
      && id.schema.all (· == "pg_catalog") && (id.database.isNone || id.schema.isSome))
    let r ← PgCatalogContract.relations.find? (fun r => r.kind == "r" && r.name == id.name)
    return .heap r
  | .statement (.query q) =>
    guard ((c.endpoint matches .file _ | .program _) && simpleQuery q)
    guard (c.options.isEmpty || c.options == [("format",.scalar (.text "csv"))])
    return .literal
  | _ => none

structure Admission (cmd : CopyCommand) where
  source : Source
  selected : source? cmd = some source
  checked : CopyContract.Certificate .basicV37 source.tables (some source.inventory) cmd

/-- Every accepted external projection has an ordinary protocol
certificate for exactly the same source, column order and options. -/
def Admission.protocol (a : Admission cmd) :
    CopyContract.Certificate .basicV37 a.source.tables (some a.source.inventory)
      {cmd with endpoint := .stdout} :=
  {a.checked with channel := rfl, preparation := a.checked.preparation}

theorem Admission.same_projection (a : Admission cmd) :
    a.protocol.columns = a.checked.columns ∧ a.protocol.format = a.checked.format := ⟨rfl,rfl⟩

private def admission? (cmd : CopyCommand) : Option (Admission cmd) := do
  let ⟨source,h⟩ ← (source? cmd).attach
  let witness ← (CopyContract.check .basicV37 source.tables (some source.inventory) cmd 1024).toOption
  return ⟨source,h,witness⟩

/-- In the connected database a three-part RangeVar resolves exactly
like its schema-qualified form. Restrict this negative lookup to known
schemas and the unmodified protocol stream. -/
private def missing? (cmd : CopyCommand) : Option ConstraintRef := do
  let ⟨.relation id [],false,.stdout,[],none⟩ := cmd | none
  guard (id.database.all (· == "postgres") && id.schema.any (fun s => s == "public" || s == "pg_catalog"))
  let probe := {cmd with subject := CopySubject.relation {id with database := none} []}
  let proof ← Transfer.copyRejection? probe
  guard (proof.error matches .noRelation _)
  return id

inductive Result where
  | missing (id : ConstraintRef)
  | admitted (cmd : CopyCommand) (proof : Admission cmd)

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  guard (reason == "copy.catalog")
  let .copyCommand cmd := stmt | none
  if let some id := missing? cmd then return .missing id
  return .admitted cmd (← admission? cmd)

def Result.issue : Result → Option SelectContract.Diagnostic
  | .missing id => some ⟨"postgresql.42P01","COPY source relation '" ++ id.name ++ "' does not exist"⟩
  | .admitted .. => none

def Result.unchanged : Result → Bool
  | .missing _ => false
  | .admitted .. => true

def Result.columns (_ : Result) : List Json := []
def Result.collations (_ : Result) : List (Option String) := []

def Result.fields (r : Result) (column : OutputColumn → Json) : List (String × Json) :=
  match r with
  | .missing _ => []
  | .admitted _ a => [("copyColumns",toJson (a.checked.columns.map column)),("copyOptions",toJson a.checked.format)]

private def channel : CopyEndpoint → String
  | .program _ => "program"
  | .file _ => "file"
  | .stdout | .stdin => "protocol"

def Result.json : Result → Json
  | .missing id => Json.mkObj [("rule",toJson "missing-relation"),("database",toJson id.database),
      ("schema",toJson id.schema),("name",toJson id.name),("sqlstate",toJson "42P01")]
  | .admitted cmd a =>
    let details := match a.source with
      | .heap r =>
        let attributes := r.fields.map fun f =>
          Json.mkObj [("name",toJson f.name),("oid",toJson f.oid),("nullable",toJson f.nullable),
            ("collation",toJson (f.collation.map (·.label)))]
        [("rule",toJson "catalog-heap"),("schema",toJson "pg_catalog"),("name",toJson r.name),
         ("attributes",toJson attributes)]
      | .literal => [("rule",toJson "literal-query")]
    Json.mkObj ([("channel",toJson (channel cmd.endpoint)),("columnCount",toJson a.checked.columns.length),
      ("scope",toJson "static-projection")] ++ details)

end SQLean.InitialCatalog.ChannelAnalysis
