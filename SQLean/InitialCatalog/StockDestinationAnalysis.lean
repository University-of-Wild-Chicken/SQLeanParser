import SQLean.InitialCatalog.DestinationAnalysis
import SQLean.PgCatalogContract.StockFields

/-! CREATE TABLE AS from a closed integer projection, its non-recursive CTE,
or a projection of a stock heap. The source, created table and front-end
descriptors are separate. Plain EXPLAIN plans the source without creating a
relation, while EXPLAIN ANALYZE creates even a zero-column result. -/
namespace SQLean.InitialCatalog.StockDestinationAnalysis
open Advanced
open Lean (Json toJson)
open DestinationAnalysis (Field Descriptor)

def profileName := "sqlean-pg16-stock-destination-v0.1"

def conditions := [
  "Independent PostgreSQL 16.15 statements in database postgres as bootstrap superuser sqlean_test, UTF8 with the default search path and heap access method. The public schema is empty, no temporary namespace exists and the stock catalog descriptors are unchanged.",
  "Normal resources and no concurrent DDL or hooks. Catalog scans depend on their statement snapshot. Row values, generated plan text, allocated OIDs and later catalog state are external."]

private def closed (q : Advanced.Query) : Option (Field × Nat) := do
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items,whereClause := s.whereClause}})
  let [.expression (.literal (.int n)) (some label)] := s.items | none
  guard (n ≤ 2147483647 && DDLContract.userColumn label)
  let rows ← match s.whereClause with
    | none | some (.literal (.bool true)) => some 1
    | some (.literal (.bool false)) => some 0
    | _ => none
  return (⟨label,"int4",-1,none⟩,rows)

/-- Physical types and collations are copied by attribute, independent of
whether the source row has a NOT NULL constraint. CTAS does not copy it. -/
private def columnField (a : PgCatalogContract.Field) : Option Field := do
  guard ([16,20,21,23,25,26].contains a.oid && DDLContract.userColumn a.name)
  return ⟨a.name,a.typname,-1,a.collation.map CollationId.label⟩

private def projection (r : SystemRelations.Descriptor) (s : Advanced.Select) :
    Option (List Field) := do
  guard (r.kind == "r")
  if s.items == [.all none none] then return ← r.fields.mapM columnField
  let fields ← s.items.mapM fun item => do
    let .expression (.column none name none) alias := item | none
    let a ← r.fields.find? (·.name == name)
    let f ← columnField a
    guard (alias.all DDLContract.userColumn)
    return {f with name := alias.getD name}
  guard (fields.length ≤ 1600 && (fields.map Field.name).Nodup)
  return fields

private inductive Source where
  | absent
  | rows (rule : String) (fields : List Field) (count : Option Nat)

private def source (q : Advanced.Query) : Option Source := do
  if let some (field,rows) := closed q then return .rows "literal" [field] (some rows)
  let .select s := q.body | none
  let some (.table name none [] ns) := s.source | none
  guard (TableNamespace.idOK name &&
    q == {ctes := q.ctes,body := .select {items := s.items,source := s.source}})
  if !q.ctes.isEmpty then
    let [cte] := q.ctes | none
    guard (ns.isNone && cte.name == name && cte.options == {} && cte.columns.isEmpty &&
      s.items == [.all none none])
    let (field,rows) ← closed cte.query
    return .rows "cte" [field] (some rows)
  if ns == some "pg_temp" then
    guard (s.items == [.all none none])
    return .absent
  guard (ns.all (· == "pg_catalog"))
  let core : List SystemRelations.Descriptor := PgCatalogContract.relations.map fun r =>
    ⟨r.name,r.kind,r.fields⟩
  let heap ← (core ++ SystemRelations.descriptors).find? (·.name == name)
  return .rows "catalog" (← projection heap s) none

def relevant : Advanced.Statement → Bool
  | .materialization (.create false false _ _ [] _ true)
  | .explainCommand _ (.materialization (.create false false _ _ [] _ true)) => true
  | _ => false

private inductive Decision where
  | missing
  | analyzed (table : Descriptor) (rule : String) (count : Option Nat) (explain execute : Bool)

private def decide? (reason : String) (stmt : Advanced.Statement) : Option Decision := do
  let (cmd,explain,execute) ← match stmt with
    | .materialization cmd => some (cmd,false,true)
    | .explainCommand opts (.materialization cmd) => do
      guard ((opts.isEmpty || opts == [.setting "analyze" .omitted]) &&
        decide (ExplainContract.OptionsValid opts))
      pure (cmd,true,!opts.isEmpty)
    | _ => none
  let .create false false ns name [] q true := cmd | none
  let openReason := if !execute && ns.isSome then "explain.creation_namespace" else "materialization.catalog"
  guard (reason == openReason && ns.all (· == "public") && TableNamespace.idOK name &&
    TableNamespace.idOK ("_" ++ name) && !relationNames.contains name &&
    !catalogNames.contains name && !catalogNames.contains ("_" ++ name))
  match ← source q with
  | .absent => return .missing
  | .rows rule fields count => return .analyzed ⟨"public",name,fields,true⟩ rule count explain execute

structure Result where
  issue : Option SelectContract.Diagnostic
  unchanged : Bool
  fields : List (String × Json)
  columns : List Json
  collations : List (Option String)
  json : Json

private def report : Decision → Result
  | .missing =>
    ⟨some ⟨"postgresql.42P01","The source relation does not exist in the temporary namespace"⟩,
      false,[],[],[],Json.mkObj [("rule","temporary-source"),("sqlstate","42P01")]⟩
  | .analyzed table rule count explain execute =>
    let plan := Json.mkObj [("name","QUERY PLAN"),("type","text"),("nullable",toJson false)]
    let field := if explain then ("explainedDestination",if execute then toJson table else Json.null)
      else ("destinationDescriptor",toJson table)
    let tag := if explain then "EXPLAIN" else "SELECT"
    let effects := if execute then [("catalogUnchanged",toJson false)] else []
    ⟨none,!execute,field :: ("commandTag",toJson tag) :: effects,
      if explain then [plan] else [],if explain then [some "default"] else [],
      Json.mkObj [("rule",toJson rule),("sqlstate",Json.null),("creates",toJson execute),
        ("sourceRows",toJson count),("destination",toJson table)]⟩

def check? (reason : String) (stmt : Advanced.Statement) : Option Result :=
  (decide? reason stmt).map report

/-- Every success has as many protocol collations as protocol columns.
In particular a zero-field source still returns one column under EXPLAIN. -/
theorem protocolWidth {reason stmt r} (h : check? reason stmt = some r) :
    r.columns.length = r.collations.length := by
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases d with
  | missing => rfl
  | analyzed _ _ _ explain _ => cases explain <;> rfl

end SQLean.InitialCatalog.StockDestinationAnalysis
