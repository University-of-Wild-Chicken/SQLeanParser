import SQLean.InitialCatalog.Xml
import SQLean.ExplainContract.Spec
import SQLean.RenderContract.Admissibility
import Lean.Data.Json

/-! Registration of closed, read-only query definitions in the fresh database.
These judgments preserve the stored column descriptor of a new view and the
parameter and result descriptor of a SQL PREPARE. They do not execute the
query or issue a reusable session state. -/
namespace SQLean.InitialCatalog.QueryRegistration
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-query-registration-v0.1"

def conditions := Xml.conditions ++
  ["Empty public schema and SQL PREPARE registry, bootstrap creation rights and the stock PostgreSQL 16.15 function signatures. Only registration, parameters and result descriptors are checked. Query execution and later session state are external."]

structure Column where
  name : Name
  sqlType : String
  collation : Option String
  deriving Lean.ToJson

structure Registration where
  name : Name
  kind : String
  parameters : List String
  columns : List Column
  deriving Lean.ToJson

private def field (name : Name) (t : ScalarType) : Option Column := do
  guard (TableNamespace.idOK name)
  let ty ← match t with
    | .int32 => some "integer"
    | .int64 => some "bigint"
    | .text => some "text"
    | .numeric [] => some "numeric"
    | .char [k] => do
      guard (0 < k && k ≤ 10485760)
      pure s!"character({k})"
    | .catalogAtom .xml => some "xml"
    | _ => none
  return ⟨name,ty,t.defaultCollation.map CollationId.label⟩

private def small (n : Nat) := decide (n ≤ 2147483647)

private def generator : Advanced.Expr → Bool
  | .call path [.literal (.int a),.literal (.int b)] =>
    builtinName path == some "generate_series" && small a && small b
  | _ => false

private def projectSet (q : Advanced.Query) : Option Column := do
  let ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (generator e)
  field (alias.getD "generate_series") .int32

private def unknownCast : Advanced.Expr → Bool
  | .cast (.literal (.text _)) ⟨.named ns "unknown",[]⟩ => ns.all (· == "pg_catalog")
  | _ => false

/-- At the outer SELECT boundary, unknown literals and explicit unknown
values resolve to text. A decimal literal without an exponent is numeric. -/
private def literalView (q : Advanced.Query) : Option (List Column) := do
  let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (items.any fun i => match i with | .expression e _ => unknownCast e | _ => false)
  items.mapM fun i => do
    let .expression e (some label) := i | none
    match e with
    | .null | .literal (.text _) => field label .text
    | .literal (.int k) => do guard (small k); field label .int32
    | .decimal s =>
      let [a,b] := s.splitOn "." | none
      guard (s.length ≤ 1000 && a.toNat?.isSome && b.toNat?.isSome)
      field label (.numeric [])
    | _ => do guard (unknownCast e); field label .text

private def keywordView (q : Advanced.Query) : Option (List Column) := do
  let ⟨.select ⟨[.expression (.fieldSelect (.column none key none) attr) alias],
      some (.table n none [] none),none,[],none,false,[]⟩,[cte],false,[],none,none,[],false⟩ := q | none
  let ⟨.select ⟨[.expression (.call p []) (some k)],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := cte.query | none
  guard (n == cte.name && k == key && [k,n].all TableNamespace.idOK &&
    cte.columns.isEmpty && !cte.options.traversal && builtinName p == some "pg_get_keywords" &&
    ["word","catdesc","baredesc"].contains attr)
  return [← field (alias.getD attr) .text]

private def recursiveSum (q : Advanced.Query) : Option (List Column) := do
  let ⟨.select ⟨[.expression (.aggregate .sum col false) alias],
      some (.table n none [] none),none,[],none,false,[]⟩,[cte],true,[],none,none,[],false⟩ := q | none
  let [label] := cte.columns | none
  guard (n == cte.name && [n,label].all TableNamespace.idOK && cte.options == {} &&
    col == .column none label)
  let ⟨.set .union true seed step,[],false,[],none,none,[],false⟩ := cte.query | none
  let ⟨.values [[.literal (.int a)]],[],false,[],none,none,[],false⟩ := seed | none
  let ⟨.select ⟨[.expression (.binary .add x (.literal (.int b))) none],
      some (.table r none [] none),some (.binary .lt y (.literal (.int c))),[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := step | none
  guard (r == n && x == col && y == col && [a,b,c].all small)
  return [← field (alias.getD "sum") .int64]

private def jsonView (q : Advanced.Query) : Option (List Column) := do
  let ⟨.select ⟨[.expression (.filteredAggregate (.pgScalar (.jsonAggregate form) args)
      (.binary .gt i (.literal (.int k)))) alias],some (.rangeFunction series (some n) [] _ false),
      none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (generator series && small k && TableNamespace.idOK n && i == .column none n)
  let (label,arg) ← match form,args with
    | .object _ (.json none) _ _ (some ⟨⟨.text,[]⟩,.omitted,none⟩),[key,value] => do
      guard (key == i)
      pure ("json_objectagg",value)
    | .array (.json none) [] _ (some ⟨⟨.text,[]⟩,.omitted,none⟩),[value] =>
      some ("json_arrayagg",value)
    | _,_ => none
  let .cast (.concat (.literal (.text _)) x) ⟨.bytea,[]⟩ := arg | none
  guard (x == i)
  return [← field (alias.getD label) .text]

private def xmlView (q : Advanced.Query) : Option (List Column) := do
  if let ⟨.select ⟨[.expression (.call path [.literal (.text _)]) alias],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q then
    guard (builtinName path == some "xmlcomment")
    return [← field (alias.getD "xmlcomment") (.catalogAtom .xml)]
  let cert ← Xml.decide? q
  let .ok [c] := cert.result | none
  let .select s := q.body | none
  guard (s.source.isNone && c.collation == c.type.base.defaultCollation)
  return [← field c.name c.type.base]

private def repeatCount (i : Advanced.Expr) : Advanced.Expr → Bool
  | .binary .mul (.literal (.int k)) x => small k && i == x
  | .binary .sub (.literal (.int k)) (.binary .mul (.literal (.int m)) x) =>
    small k && small m && i == x
  | _ => false

private def groupedText (q : Advanced.Query) : Option (List Column) := do
  let ⟨.select ⟨items,some (.rangeFunction series (some r) [col] _ false),
      none,[key],none,false,[]⟩,[],false,[⟨sort,.basic _,_⟩],none,none,[],false⟩ := q | none
  let .binary .gt i (.literal (.int k)) := key | none
  guard (generator series && [r,col].all TableNamespace.idOK && small k &&
    i == .column none col && key == sort && items.length < 1664)
  items.mapM fun item => do
    let .expression (.call p [.call a [.call f [.literal (.text _),count]],.literal (.text _)]) alias := item | none
    guard (builtinName p == some "array_to_string" && builtinName a == some "array_agg" &&
      builtinName f == some "repeat" && repeatCount i count)
    field (alias.getD "array_to_string") .text

private def prepared (d : Advanced.PreparedQuery) : Option Registration := do
  let .query q := d.body | none
  guard (TableNamespace.idOK d.name && d.writtenTypes.isEmpty)
  let _ ← (RenderContract.inspectQuery q).toOption
  if d.types.isEmpty then
    let cols ← ((projectSet q).map List.singleton) <|> groupedText q
    guard (!cols.isEmpty)
    return ⟨d.name,"prepared",[],cols⟩
  let [⟨.named ns "xml",[]⟩] := d.types | none
  let ⟨.select ⟨[.expression (.pgScalar (.xml (.concat 2)) [.literal (.text raw),
      .parameter (.numbered 1)]) alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (ns.all (· == "pg_catalog") && simpleXmlDocument raw)
  return ⟨d.name,"prepared",["xml"],[← field (alias.getD "xmlconcat") (.catalogAtom .xml)]⟩

private def analyze : Advanced.Statement → Option Registration
  | .view (.create ns n [] q) => do
    guard (ns.all (· == "public") && TableNamespace.idOK n)
    let _ ← (RenderContract.inspectQuery q).toOption
    let row ← xmlView q <|> literalView q <|> keywordView q <|> recursiveSum q <|> jsonView q
    guard (!row.isEmpty && row.length ≤ 1600 && (row.map (·.name)).Nodup)
    return ⟨n,"view",[],row⟩
  | .prepared (.prepare d) => prepared d
  | _ => none

def check (s : Advanced.Statement) : Option { r // analyze s = some r } :=
  match analyze s with
  | some r => some ⟨r,rfl⟩
  | none => none

private def explain : Advanced.Statement → Option (List ExplainContract.PlanColumn)
  | .explainCommand opts (.declare c) => do
    guard (decide (ExplainContract.OptionsValid opts) && !explainFlag opts .analyze &&
      TableNamespace.idOK c.name && c.hold.isNone && c.into.isNone &&
      (c.options.isEmpty || c.options == [.scroll] || c.options == [.noScroll]))
    let _ ← projectSet c.query
    return [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩]
  | _ => none

def explained (s : Advanced.Statement) : Option { r // explain s = some r } :=
  match explain s with
  | some r => some ⟨r,rfl⟩
  | none => none

end SQLean.InitialCatalog.QueryRegistration
