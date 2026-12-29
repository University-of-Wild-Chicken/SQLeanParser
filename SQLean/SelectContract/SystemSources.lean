import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.QueryChild
import SQLean.IndexContract.Lookup
import SQLean.AdvancedQueryValidation

/-! Resolve a stock system range under a compact application schema. The
lookup requirements expose all live attributes, including those without
a scalar declaration inverse. The query proof controls name resolution.
In particular a syntactic table reference alone never establishes an error. -/
namespace SQLean.SelectContract.SystemSources
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 in UTF8 as the bootstrap superuser. The displayed system relations and information_schema domains have their stock descriptors, including effective visibility and collations.",
  "The search path is pg_catalog followed by an empty public schema. Unshadowed stock routines, types, operators, casts and collations, no extensions, temporary objects, hooks or concurrent DDL.",
  "Query analysis and descriptor only. A rejected view fails while transforming its query. No execution, row contents or runtime effects are inferred."]

abbrev Key := Name × Name
abbrev Lookup := Key → Option SystemRelations.Descriptor

def stock : Lookup
  | ("pg_catalog", n) =>
    match PgCatalogContract.relations.find? (·.name == n) with
    | some r => some ⟨r.name,r.kind,r.fields⟩
    | none => SystemRelations.descriptors.find? (·.name == n)
  | ("information_schema", n) => SystemRelations.informationViews.find? (·.name == n)
  | _ => none

/-- Top-level CTE names need no external range. Any other unrepresented
range makes the projection unavailable, including a non-stock schema. -/
def keys (q : Advanced.Query) : List Key :=
  ((queryTableReferences 1024 q).filterMap fun (ns,n) =>
    if ns.isNone && q.ctes.any (·.name == n) then none
    else some (ns.getD "pg_catalog", n)).eraseDups

private def fieldJson (f : PgCatalogContract.Field) : Json :=
  Json.mkObj [("name",toJson f.name),("oid",toJson f.oid),("nullable",toJson f.nullable),
    ("collation",toJson (f.collation.map CollationId.label))]

private def relation (k : Key) (r : SystemRelations.Descriptor) : Json :=
  Json.mkObj [("schema",toJson k.1),("name",toJson r.name),("kind",toJson r.kind),
    ("columns",toJson (r.fields.map fieldJson))]

private def child? : Advanced.Statement → Option Advanced.Query
  | .query q | .view (.create _ _ _ q) => some q
  | .view (.define d) => do
    guard (!d.recursive && d.into.isNone && d.options.isEmpty && d.checkOption.isNone)
    return d.query
  | _ => none

/-- A successful view child is insufficient for CREATE VIEW. Only a
query can carry a positive result. Negative answers require a witnessed
failure during transformation before any view can be installed. -/
inductive Analysis : Advanced.Statement → Type where
  | ordinary (c : SystemRelations.Certificate q) : Analysis (.query q)
  | physical (c : SystemRelations.StockCertificate q) : Analysis (.query q)
  | information (c : SystemRelations.InformationCertificate q) : Analysis (.query q)
  | operand (c : QueryChild.Rejection s) : Analysis s
  | binding (c : SystemRelations.Rejection q) : Analysis (.query q)
  | view (issue : String × String) (h : SystemRelations.viewFailure? s = some issue) : Analysis s
  | registry (n : Name) (h : QueryLookup.refute? q = some (.noRelation n))
      (absent : n ∉ relationNames) : Analysis (.query q)

private def analyzeCore : (s : Advanced.Statement) → Option (Analysis s)
  | .query q => do
    match h : QueryLookup.refute? q with
    | some (.noRelation n) =>
      guard (!n.contains '.')
      if absent : n ∉ relationNames then return .registry n h absent else none
    | some _ => none
    | none =>
      if let some c := SystemRelations.reject? q then return .binding c
      if let some c := SystemRelations.informationCheck? q then return .information c
      if let some c := SystemRelations.certify? q then return .ordinary c
      return .physical (← SystemRelations.stockCheck? q)
  | .view v => do
    match h : SystemRelations.viewFailure? (.view v) with
    | some issue => return .view issue h
    | none => none
  | _ => none

private def analyze? (s : Advanced.Statement) : Option (Analysis s) := do
  if let some c := QueryChild.refute? s then return .operand c
  analyzeCore s

structure Certificate (src : String) (s : Advanced.Statement) (catalog : Lookup) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  query : Advanced.Query
  child : child? s = some query
  referenced : keys query ≠ []
  rows : List SystemRelations.Descriptor
  projected : (keys query).mapM catalog = some rows
  analysis : Analysis s

/-- Changing unrelated descriptors does not change the list of rows
used as premises. Other binding assumptions are separate conditions. -/
theorem Certificate.agreement {catalog : Lookup} (c : Certificate src s stock)
    (agree : ∀ k ∈ keys c.query, catalog k = stock k) :
    (keys c.query).mapM catalog = some c.rows := by
  suffices ∀ ks : List Key, (∀ k ∈ ks, catalog k = stock k) →
      ks.mapM catalog = ks.mapM stock from (this _ agree).trans c.projected
  intro ks
  induction ks with
  | nil => intro; rfl
  | cons k ks ih =>
    intro h
    rw [List.mapM_cons, List.mapM_cons, h k (by simp), ih (fun n hn => h n (by simp [hn]))]

structure Plan where
  output : List OutputColumn
  domains : Option (List (Option Name))
  issue : Option Diagnostic
  json : Json

private def summary (rows : List Json) (rule : String) (code : Option String) :=
  Json.mkObj [("relations",toJson rows),("rule",toJson rule),("sqlstate",toJson code)]

private def refuse (rows : List Json) (rule code detail : String) : Plan :=
  ⟨[],none,some ⟨"postgresql." ++ code, detail⟩,summary rows rule (some code)⟩

def Certificate.plan (c : Certificate src s catalog) : Plan :=
  let rows := List.zipWith relation (keys c.query) c.rows
  match c.analysis with
  | .ordinary proof => ⟨proof.output,none,none,summary rows "query" none⟩
  | .physical proof => ⟨proof.output,none,none,summary rows "physical-columns" none⟩
  | .information proof =>
    let columns := proof.fields.map fun f => OutputColumn.mk f.name ⟨f.base,f.nullable⟩ f.collation
    let domains := proof.fields.map fun f =>
      if ["sql_identifier","character_data","yes_or_no","cardinal_number","time_stamp"].contains f.typname
        then some f.typname else none
    ⟨columns,some domains,none,summary rows "information-schema" none⟩
  | .operand proof => refuse rows "operand" proof.error.code proof.error.detail
  | .binding proof => refuse rows "binding" proof.issue.1 proof.issue.2
  | .view issue _ => refuse rows "view-query" issue.1 issue.2
  | .registry n .. => refuse rows "regclass" "42P01" (QueryLookup.Error.noRelation n).detail

def check? (src : String) (s : Advanced.Statement) : Option (Certificate src s stock) := do
  if compact : IndexContract.Lookup.compact src then
    match empty : Advanced.decodeCatalogJson src, child : child? s with
    | .ok [], some q =>
      if refs : keys q ≠ [] then
        match projected : (keys q).mapM stock with
        | some rows => return ⟨compact,empty,q,child,refs,rows,projected,← analyze? s⟩
        | none => none
      else none
    | _, _ => none
  else none

end SQLean.SelectContract.SystemSources
