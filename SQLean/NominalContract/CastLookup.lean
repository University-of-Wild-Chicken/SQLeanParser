import SQLean.NominalContract.RequiredTypes
import SQLean.NominalContract.Checker
import SQLean.InitialCatalog.Types
import SQLean.SchemaJson

namespace SQLean.NominalContract.CastLookup
open Advanced SelectContract.Dependencies SelectContract.ScopedInputs RequiredTypes
open Lean (Json toJson)

def stock := InitialCatalog.catalogNames ++ InitialCatalog.informationSchemaNames

structure Missing (s : Snapshot) (tables : Catalog) (scope : List Name) (part : Fragment) where
  namespaceName : Option Name
  name : Name
  required : Required namespaceName name scope part
  absent : Absent s stock tables namespaceName name

theorem Missing.rejects (r : Missing s tables scope part) (covered : Covers types s stock tables) :
    ¬ RequiredTypes.Analyzed types s scope part :=
  excludes r.required r.absent covered

abbrev Result (s : Snapshot) (ts : Catalog) (scope : List Name) (part : Fragment) :=
  Option (Missing s ts scope part)

private def lift (edge : Step scope parent inner child) (hit : Result s ts inner child) :
    Result s ts scope parent := do
  let r ← hit
  return ⟨r.namespaceName,r.name,.via (.through edge) r.required,r.absent⟩

private def each (member : arg ∈ operands e) (hit : Result s ts scope (.term arg)) :
    Result s ts scope (.term e) := do
  let r ← hit
  return ⟨r.namespaceName,r.name,.via (.operand member) r.required,r.absent⟩

private def via (edge : Requires parent child) (hit : Result s ts scope child) :
    Result s ts scope parent := lift (.ordinary edge) hit

/-- The path has to close every possible match. Ignore names subject to
clipping or automatic array naming, and the temporary namespace alias. -/
private def missing? (s : Snapshot) (ts : Catalog) (scope : List Name)
    (e : Advanced.Expr) (t : DataType) : Result s ts scope (.term (.cast e t)) := do
  match written : t.name.scalarBase with
  | .named ns n =>
    guard (nameOK n && !n.startsWith "_" && (TypeName.catalogAlias? n).isNone &&
      (path s ns).all (fun k => nameOK k && k != "pg_temp"))
    if absent : Absent s stock ts ns n then return ⟨ns,n,.cast written,absent⟩
    none
  | _ => none

/-- Bounded proof search. Failing to find a witness leaves the enclosing
query undecided, including when an argument or sibling is unsupported. -/
def scan (snap : Snapshot) (ts : Catalog) :
    Nat → (scope : List Name) → (part : Fragment) → Result snap ts scope part
  | k+1, scope, .query ⟨b,d::ds,_,o,l,p,locks,f⟩ =>
    let inner := names (d::ds) scope
    lift (.body (by simp)) (scan snap ts k inner (.query ⟨b,[],false,o,l,p,locks,f⟩)) <|>
      (d::ds).attach.findSome? fun cte =>
        lift (.definition cte.property) (scan snap ts k inner (.query cte.val.query))
  | k+1, scope, .query ⟨.select s,[],false,_,_,_,_,_⟩ => via .plain (scan snap ts k scope (.select s))
  | k+1, scope, .query ⟨.namedWindows s _ _,[],false,_,_,_,_,_⟩ =>
    via .windows (scan snap ts k scope (.select s))
  | k+1, scope, .query ⟨.fetchWithTies q,[],false,_,_,_,_,_⟩ => via .ties (scan snap ts k scope (.query q))
  | k+1, scope, .query ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ =>
    via .setLeft (scan snap ts k scope (.query l)) <|> via .setRight (scan snap ts k scope (.query r))
  | k+1, scope, .query ⟨.values rows,[],false,_,_,_,_,_⟩ =>
    rows.attach.findSome? fun row => row.val.attach.findSome? fun e =>
      via (.value row.property e.property) (scan snap ts k scope (.term e.val))
  | k+1, scope, .select s =>
    (match h : s.source with
      | some f => via (.fromItem h) (scan snap ts k scope (.source f))
      | none => none) <|>
    (s.items.attach.findSome? fun
      | ⟨.expression e _,mem⟩ => via (.project mem) (scan snap ts k scope (.term e))
      | _ => none) <|>
    (match h : s.whereClause with
      | some e => via (.predicate h) (scan snap ts k scope (.term e))
      | none => none) <|>
    (match h : s.having with
      | some e => via (.havingClause h) (scan snap ts k scope (.term e))
      | none => none)
  | k+1, scope, .source (.join _ l r (.on e)) =>
    via .joinLeft (scan snap ts k scope (.source l)) <|> via .joinRight (scan snap ts k scope (.source r)) <|>
      via .joinOn (scan snap ts k scope (.term e))
  | k+1, scope, .source (.decorated f d _) =>
    if same : transparent d then via (.decorate same) (scan snap ts k scope (.source f)) else none
  | k+1, scope, .source (.join _ l r _) =>
    via .joinLeft (scan snap ts k scope (.source l)) <|> via .joinRight (scan snap ts k scope (.source r))
  | k+1, scope, .source (.derived q ..) => via .derived (scan snap ts k scope (.query q))
  | k+1, scope, .source (.derivedAnonymous q ..) => via .anonymous (scan snap ts k scope (.query q))
  | k+1, scope, .source (.rangeFunction e ..) => via .range (scan snap ts k scope (.term e))
  | k+1, scope, .source (.functionTable _ es) =>
    es.attach.findSome? fun e => via (.rowsFrom e.property) (scan snap ts k scope (.term e.val))
  | k+1, scope, .term (.call _ es) =>
    es.attach.findSome? fun e => via (.positional e.property) (scan snap ts k scope (.term e.val))
  | k+1, scope, .term (.namedCall _ args) =>
    args.attach.findSome? fun a => via (.named a.property) (scan snap ts k scope (.term a.val.expression))
  | k+1, scope, .term (.cast e t) =>
    missing? snap ts scope e t <|> via .cast (scan snap ts k scope (.term e))
  | k+1, scope, .term (.row es) =>
    es.attach.findSome? fun e => via (.row e.property) (scan snap ts k scope (.term e.val))
  | k+1, scope, .term (.array es) =>
    es.attach.findSome? fun e => via (.array e.property) (scan snap ts k scope (.term e.val))
  | k+1, scope, .term (.inList e es) =>
    via .subject (scan snap ts k scope (.term e)) <|>
    es.attach.findSome? fun a => via (.valueIn a.property) (scan snap ts k scope (.term a.val))
  | k+1, scope, .term (.unary _ e) => via .unary (scan snap ts k scope (.term e))
  | k+1, scope, .term (.isNull e _) => via .nullTest (scan snap ts k scope (.term e))
  | k+1, scope, .term (.aggregate _ e _) => via .aggregate (scan snap ts k scope (.term e))
  | k+1, scope, .term (.binary _ l r) =>
    via .left (scan snap ts k scope (.term l)) <|> via .right (scan snap ts k scope (.term r))
  | k+1, scope, .term (.inQuery e q) =>
    via .sublist (scan snap ts k scope (.query q)) <|> each (by simp [operands]) (scan snap ts k scope (.term e))
  | k+1, scope, .term (.quantifiedQuery _ _ e q) =>
    via .quantified (scan snap ts k scope (.query q)) <|> each (by simp [operands]) (scan snap ts k scope (.term e))
  | k+1, scope, .term (.scalarQuery q) => via .scalar (scan snap ts k scope (.query q))
  | k+1, scope, .term (.exists q) => via .existsSub (scan snap ts k scope (.query q))
  | k+1, scope, .term (.arrayQuery q) => via .arraySub (scan snap ts k scope (.query q))
  | k+1, scope, .term e =>
    (operands e).attach.findSome? fun child =>
      each child.property (scan snap ts k scope (.term child.val))
  | _, _, _ => none

structure Refutation (src : String) (q : Advanced.Query) where
  snapshot : Snapshot
  tables : Catalog
  decoded : NominalContract.decode? src = .ok (some snapshot)
  environment : WellFormed snapshot
  catalog : Advanced.decodeCatalogJson src = .ok tables
  missing : Missing snapshot tables [] (.query q)

def check? (src : String) (q : Advanced.Query) : Option (Refutation src q) := do
  let fields ← (Json.parse src >>= Json.getObj?).toOption
  guard (fields.toList.all (fun f => ["tables","typeCatalog","rawModeVariables"].contains f.1))
  guard ((fields.get? "rawModeVariables").all (· == Json.arr #[]))
  match decoded : NominalContract.decode? src with
  | .ok (some s) =>
    guard (!s.closedNamespaces.isEmpty)
    if env : WellFormed s then
      match catalog : Advanced.decodeCatalogJson src with
      | .ok ts => return ⟨s,ts,decoded,env,catalog,← scan s ts 1024 [] (.query q)⟩
      | _ => none
    else none
  | _ => none

def profileName := "sqlean-pg16-required-cast-types-v0.1"
def code := "select.missing_cast_type"
def conditions := [
  "typeCatalog supplies the effective type search path, including any temporary namespace. Every type in each consulted closed namespace is represented by the supplied identities, table row names or stock PostgreSQL 16 types.",
  "A required cast cannot resolve its type. A different error can occur first."]

def Refutation.json (r : Refutation src q) : Json := Json.mkObj [
  ("status",toJson "invalid"),("stage",toJson "catalog-check"),
  ("missingType",toJson r.missing.name),("schema",toJson r.missing.namespaceName),
  ("lookupPath",toJson (path r.snapshot r.missing.namespaceName)),
  ("firstError",toJson false)]

end SQLean.NominalContract.CastLookup
