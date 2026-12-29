import SQLean.PostgresGrammar.TypedModes.AstJson
import SQLean.InitialCatalog.MaterializationRegistration
import SQLean.InitialCatalog.Spec
import SQLean.DDLContract.Spec

/-! Standalone catalog lookups and stored numeric expressions from the
PostgreSQL isolation suite. There are no preceding setup commands, held
locks, open transactions or concurrent sessions in these judgments. -/
namespace SQLean.InitialCatalog.IsolationCatalog
open Advanced MaterializationRegistration
open Lean (Json toJson)

def conditions :=
  ["Fresh UTF8 PostgreSQL 16.15 database as the bootstrap superuser, empty public schema, default search path and unmodified system relations, operators and casts. Each statement is independent of isolation setup and other sessions. No event triggers, interruptions or resource failures."]

private def col (n : Name) : Advanced.Expr := .column none n none

/-- A regclass input need not be an SQL identifier. Exclude OID strings,
special dash, qualified or quoted names, case folding and truncation here. -/
private def simple (n : Name) : Bool :=
  TableNamespace.idOK n && n.toList.head?.any (fun c => c.isLower || c == '_') &&
    n.toList.all (fun c => c.isLower || c.isDigit || c == '_')

inductive Lookup where
  | regclass (strength : LockStrength)
  | subquery
  deriving Lean.ToJson

private def lookup? (q : Advanced.Query) : Option (Name × Lookup) := do
  let .select s := q.body | none
  let plain : Advanced.Select := {items := s.items, source := s.source, whereClause := s.whereClause}
  guard (q == {body := .select plain, locking := q.locking})
  match s.source, q.locking with
  | some (.table "pg_class" none [] ns), [⟨strength,[],.block⟩] =>
    guard (ns.all (· == "pg_catalog") && s.items == [.expression (col "relhasindex") none])
    let some (.binary .eq lhs (.cast (.literal (.text rel)) ⟨.named none "regclass",[]⟩)) :=
      s.whereClause | none
    guard (lhs == col "oid" && simple rel)
    return (rel,.regclass strength)
  | some (.table "pg_database" none [] ns), [] =>
    guard (ns.all (· == "pg_catalog"))
    let [.expression (.literal (.text _)) _] := s.items | none
    let some (.binary .and cond (.binary .gt age (.scalarQuery child))) := s.whereClause | none
    guard (cond == .binary .eq (col "datname") (.contextValue .currentCatalog) &&
      age == .call ["age"] [col "datfrozenxid"])
    let .select sub := child.body | none
    let some (.table rel none [] none) := sub.source | none
    let [.expression (.aggregate .min (.call ["age"] [.column none _ none]) false) none] := sub.items | none
    guard (TableNamespace.idOK rel && child == {body := .select {items := sub.items, source := sub.source}})
    return (rel,.subquery)
  | _,_ => none

structure Missing (q : Advanced.Query) where
  name : Name
  site : Lookup
  resolved : lookup? q = some (name,site)
  absent : name ∉ relationNames

theorem Missing.noBinding (m : Missing q) (schema : Name) :
    (schema,m.name) ∉ (tableNamespace false).relations := by
  intro h
  obtain ⟨n,mem,eq⟩ := List.mem_map.mp h
  have same : n = m.name := congrArg Prod.snd eq
  exact m.absent (same ▸ mem)

def missing? (q : Advanced.Query) : Option (Missing q) := do
  let ⟨(n,site),found⟩ ← (lookup? q).attach
  if h : n ∉ relationNames then return ⟨n,site,found,h⟩ else none

def Missing.json (m : Missing q) := Json.mkObj [
  ("missing",toJson m.name),("lookup",toJson m.site),
  ("sourceOid",toJson (match m.site with | .regclass _ => 1259 | .subquery => 1262)),
  ("sqlstate","42P01")]

/-- Immutable numeric multiplication with the implicit int4-to-numeric
cast. Preserve both the column declarations and the exact source term. -/
structure Product where
  key : Name
  operand : Name
  result : Name
  factor : Nat
  deriving Lean.ToJson

private def extract? (c : Advanced.CreateTable) : Option Product := do
  let [key,arg,out] := c.columns | none
  let [.column _ [],.column _ [],.column _ [⟨none,.generated
    (.binary .mul (.column none ref none) (.literal (.int k))) true,[]⟩]] :=
    c.options.declarations | none
  let expr := Advanced.Expr.binary .mul (col ref) (.literal (.int k))
  guard (ref == arg.name && k ≤ 2147483647 && c.schema.all (· == "public") &&
    TableNamespace.idOK c.name && TableNamespace.idOK ("_" ++ c.name) &&
    !relationNames.contains c.name && !catalogNames.contains c.name &&
    !catalogNames.contains ("_" ++ c.name) && c.constraints.isEmpty)
  let names := c.columns.map (·.name)
  guard (names.all DDLContract.userColumn && names.eraseDups == names)
  guard (key == {name := key.name,type := ⟨.text,[]⟩,primaryKey := true} &&
    arg == {name := arg.name,type := ⟨.numeric,[]⟩,nullable := some false} &&
    out == {name := out.name,type := ⟨.numeric,[]⟩} &&
    c.options == {declarations := [.column key [],.column arg [],
      .column out [⟨none,.generated expr true,[]⟩]]})
  return ⟨key.name,arg.name,out.name,k⟩

structure Generated (c : Advanced.CreateTable) where
  product : Product
  bound : extract? c = some product
  distinct : product.operand ≠ product.result
  int4 : product.factor ≤ 2147483647

def generated? (c : Advanced.CreateTable) : Option (Generated c) := do
  let ⟨p,proof⟩ ← (extract? c).attach
  if h : p.operand ≠ p.result ∧ p.factor ≤ 2147483647 then
    return ⟨p,proof,h.1,h.2⟩
  else none

def Generated.destination {c : Advanced.CreateTable} (g : Generated c) : Registration :=
  {name := c.name, kind := "r", arrayType := "_" ++ c.name, columns := [
    ⟨g.product.key,"text",some "default",false⟩,
    ⟨g.product.operand,"numeric",none,false⟩,
    ⟨g.product.result,"numeric",none,true⟩]}

def Generated.json (g : Generated c) := Json.mkObj [
  ("destination",toJson g.destination),("storedProduct",toJson g.product),
  ("primaryKey",toJson g.product.key),("operatorOid",toJson 1760),("castFunctionOid",toJson 1740)]

end SQLean.InitialCatalog.IsolationCatalog
