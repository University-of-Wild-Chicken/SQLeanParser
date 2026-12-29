import SQLean.SelectContract.Dependencies
import SQLean.CopyContract.TargetLookup

namespace SQLean.SelectContract.DependencyLookup
open Advanced Dependencies NominalContract CopyContract.TargetLookup
open Lean (Json toJson)

inductive Kind where
  | table
  | regclass (schema : Option Name)

/-- The projection closes names on the searched path, never the routine
catalog. Only explicit regclass inputs need a stock type identity. -/
def CoversNames (snapshot : Catalog) (ns : Option Name) (ts : Catalog) (s : Snapshot) : Kind → Prop
  | .table => Covers snapshot ts ns
  | .regclass k =>
    resolve s ⟨.named k "regclass",[]⟩ = some ⟨.regclass,false⟩ ∧
    ∀ id ∈ s.relations, id.schema ∈ (ns.map List.singleton).getD s.searchPath →
      ClosedAlter.Represented snapshot InitialCatalog.relationNames id.name

structure Refutation (src : String) (root : Fragment) where
  name : Name
  schema : Option Name
  kind : Kind
  lookup : ClosedAlter.Lookup src name
  projected : ∀ ts s ps, CoversNames lookup.tables schema ts s kind → ¬ Bound ts s ps root

theorem Refutation.noNominal (r : Refutation src (.query q))
    (complete : CoversNames r.lookup.tables r.schema ts s r.kind) :
    ¬ Nonempty (NominalContract.Certificate s ps q) := by
  rintro ⟨c⟩
  exact r.projected ts s ps complete (nominal c)

theorem Refutation.noTableRead (r : Refutation src (.source (.table n a cols ns)))
    (complete : CoversNames r.lookup.tables r.schema ts s r.kind) :
    ¬ CopyContract.Required.Read
      ⟨.select ⟨items,some (.table n a cols ns),w,g,havingClause,d,ds⟩,[],false,o,l,p,k,b⟩ ts :=
  fun h => r.projected ts s [] complete (ordinaryTable h)

abbrev Result (src : String) (root : Fragment) := Option (Refutation src root)

private def lift {root child : Fragment} (edge : Requires root child) (hit : Result src child) :
    Result src root := do
  let r ← hit
  return ⟨r.name,r.schema,r.kind,r.lookup,fun ts s ps coverage h =>
    r.projected ts s ps coverage (descend edge h)⟩

private def literal? (src : String) (raw : String) (t : Advanced.DataType) :
    Result src (.term (.cast (.literal (.text raw)) t)) := do
  let (ns,n) ← match raw.splitOn "." with
    | [n] => some (none,n)
    | [k,n] => some (some k,n)
    | _ => none
  if ref : reference raw n ns then
    let .named k _ := t.name | none
    if eq : t = ⟨.named k "regclass",[]⟩ then
      guard (k.all (· == "pg_catalog"))
      let l ← ClosedAlter.lookup? src ns n
      return ⟨n,ns,.regclass k,l,by
        intro ts s ps coverage h
        obtain ⟨stock,covered⟩ := coverage
        obtain ⟨key,visible,found⟩ := input ref (eq ▸ stock) h
        exact l.absent.excludes (covered ⟨key,n⟩ found visible)⟩
    none
  else none

/-- Only a successfully checked necessary edge can propagate a failure.
Stopping at the first witness does not assert a diagnostic ordering. -/
def scan (src : String) : Nat → (part : Fragment) → Result src part
  | k+1, .query ⟨.select s,[],false,_,_,_,_,_⟩ =>
    lift .plain (scan src k (.select s))
  | k+1, .query ⟨.namedWindows s _ _,[],false,_,_,_,_,_⟩ =>
    lift .windows (scan src k (.select s))
  | k+1, .query ⟨.fetchWithTies q,[],false,_,_,_,_,_⟩ =>
    lift .ties (scan src k (.query q))
  | k+1, .query ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ =>
    lift .setLeft (scan src k (.query l)) <|> lift .setRight (scan src k (.query r))
  | k+1, .query ⟨.values rows,[],false,_,_,_,_,_⟩ =>
    rows.attach.findSome? fun row => row.val.attach.findSome? fun e =>
      lift (.value row.property e.property) (scan src k (.term e.val))
  | k+1, .select s =>
    (match h : s.source with
      | some f => lift (.fromItem h) (scan src k (.source f))
      | none => none) <|>
    (s.items.attach.findSome? fun
      | ⟨.expression e _,mem⟩ => lift (.project mem) (scan src k (.term e))
      | _ => none) <|>
    (match h : s.whereClause with
      | some e => lift (.predicate h) (scan src k (.term e))
      | none => none) <|>
    (match h : s.having with
      | some e => lift (.havingClause h) (scan src k (.term e))
      | none => none)
  | _+1, .source (.table n _ _ ns) => do
    let l ← ClosedAlter.lookup? src ns n
    return ⟨n,ns,.table,l,fun _ _ _ coverage h => noBinding l coverage (base h)⟩
  | k+1, .source (.decorated f d _) =>
    if same : transparent d then lift (.decorate same) (scan src k (.source f)) else none
  | k+1, .source (.join _ l r (.on e)) =>
    lift .joinLeft (scan src k (.source l)) <|> lift .joinRight (scan src k (.source r)) <|>
    lift .joinOn (scan src k (.term e))
  | k+1, .source (.join _ l r _) =>
    lift .joinLeft (scan src k (.source l)) <|> lift .joinRight (scan src k (.source r))
  | k+1, .source (.derived q ..) => lift .derived (scan src k (.query q))
  | k+1, .source (.derivedAnonymous q ..) => lift .anonymous (scan src k (.query q))
  | k+1, .source (.rangeFunction e ..) => lift .range (scan src k (.term e))
  | k+1, .source (.functionTable _ es) =>
    es.attach.findSome? fun e => lift (.rowsFrom e.property) (scan src k (.term e.val))
  | k+1, .term (.call _ es) =>
    es.attach.findSome? fun e => lift (.positional e.property) (scan src k (.term e.val))
  | k+1, .term (.namedCall _ args) =>
    args.attach.findSome? fun a => lift (.named a.property) (scan src k (.term a.val.expression))
  | _+1, .term (.cast (.literal (.text raw)) t) => literal? src raw t
  | k+1, .term (.cast e _) => lift .cast (scan src k (.term e))
  | k+1, .term (.unary _ e) => lift .unary (scan src k (.term e))
  | k+1, .term (.isNull e _) => lift .nullTest (scan src k (.term e))
  | k+1, .term (.binary _ l r) =>
    lift .left (scan src k (.term l)) <|> lift .right (scan src k (.term r))
  | k+1, .term (.array es) =>
    es.attach.findSome? fun e => lift (.array e.property) (scan src k (.term e.val))
  | k+1, .term (.row es) =>
    es.attach.findSome? fun e => lift (.row e.property) (scan src k (.term e.val))
  | k+1, .term (.aggregate _ e _) => lift .aggregate (scan src k (.term e))
  | k+1, .term (.inList e es) =>
    lift .subject (scan src k (.term e)) <|>
    es.attach.findSome? fun v => lift (.valueIn v.property) (scan src k (.term v.val))
  | k+1, .term (.inQuery _ q) => lift .sublist (scan src k (.query q))
  | k+1, .term (.quantifiedQuery _ _ _ q) => lift .quantified (scan src k (.query q))
  | k+1, .term (.scalarQuery q) => lift .scalar (scan src k (.query q))
  | k+1, .term (.exists q) => lift .existsSub (scan src k (.query q))
  | k+1, .term (.arrayQuery q) => lift .arraySub (scan src k (.query q))
  | _, _ => none

def profileName := "sqlean-pg16-select-dependencies-v0.1"

def Refutation.conditions (r : Refutation src part) := [
  "The supplied tables, named key indexes and stock names cover all relations on the effective search path or in the requested schema, including temporary relations, views, sequences and foreign tables.",
  "Standalone PostgreSQL 16.15 analysis with stable lookup and no hooks or ephemeral named relations. A different error may be reported first."] ++
  match r.kind with
  | .table => []
  | .regclass _ => ["The written cast resolves to the stock pg_catalog.regclass type and its input function without shadowing."]

def Refutation.code (r : Refutation src part) := match r.kind with
  | .table => "select.missing_relation"
  | .regclass _ => "select.missing_regclass"

def Refutation.json (r : Refutation src part) : Json :=
  Json.mkObj [("kind",toJson "select-dependencies"),("stage",toJson "catalog-check"),
    ("status",toJson "invalid"),("resolution",toJson "closed-relations"),
    ("missingRelation",toJson (r.schema.toList ++ [r.name])),
    ("obstruction",toJson r.code),("obligations",Json.arr #[]),("conditions",toJson r.conditions)]

end SQLean.SelectContract.DependencyLookup
