import SQLean.InitialCatalog.SystemRelations
import SQLean.PgCatalogContract.Checker
import SQLean.MaterializationContract.Spec
import Lean.Data.Json

/-!
Registration-only judgments for fresh CREATE TABLE AS and CREATE
MATERIALIZED VIEW. A source descriptor, alias substitution and storable
column types justify the destination tuple descriptor. No rows, data
population, refresh semantics or reusable catalog successor are inferred.
-/
namespace SQLean.InitialCatalog.MaterializationRegistration
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-materialization-registration-v0.1"

def conditions :=
  ["Fresh public and temporary namespaces, stock PostgreSQL 16.15 bootstrap privileges, built-in signatures and heap defaults. The logical name pg_temp denotes this backend’s assigned namespace. Only destination registration and column descriptors are covered. Query execution, populated rows, subsequent catalog transitions and refresh are outside this judgment."]

structure Field where
  name : Name
  sqlType : String
  collation : Option String
  nullable : Bool := true
  deriving Lean.ToJson

structure Registration where
  name : Name
  schema : Name := "public"
  kind : String
  owner : Name := "sqlean_test"
  arrayType : Name
  accessMethod : Name := "heap"
  tablespace : Nat := 0
  columns : List Field
  deriving Lean.ToJson

/-- pg_type names. Every admitted type has typmod -1 in this profile. -/
private def typeName? : ScalarType → Option Name
  | .smallInt => some "int2" | .int32 => some "int4" | .int64 => some "int8"
  | .bool => some "bool" | .real => some "float4" | .numeric [] => some "numeric"
  | .text => some "text" | .date => some "date" | .timestampTZ [] => some "timestamptz"
  | .name => some "name" | .array .text => some "_text"
  | .char [] => some "bpchar" | .bit [] => some "bit"
  | .array (.catalogAtom .aclitem) => some "_aclitem"
  | .catalogAtom atom =>
    if [.oid,.internalChar,.xid,.nodeTree].contains atom then some atom.name else none
  | _ => none

private def field (col : OutputColumn) : Option Field := do
  let typ ← typeName? col.type.base
  let coll := col.collation.map CollationId.label
  guard (coll.all fun n => n == "default" || n == "C")
  return {name := col.name, sqlType := typ, collation := coll}

/-- Arithmetic accepted in the two-argument int4 generator's endpoints. -/
private def endpoint : Advanced.Expr → Option Nat
  | .literal (.int n) => if n ≤ 65535 then some n else none
  | .binary .mul l r => do
    let n := (← endpoint l) * (← endpoint r)
    guard (n ≤ 65535)
    return n
  | .binary .sub l r => do
    let n ← endpoint l
    let m ← endpoint r
    guard (m ≤ n)
    return n - m
  | _ => none

private def generator : Advanced.Expr → Bool
  | .call name [lo,hi] => SetReturningContract.series name && (endpoint lo).isSome && (endpoint hi).isSome
  | _ => false

private def literal : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | .literal _ | .null => true
  | .unary .neg (.literal (.int n)) => n ≤ 2147483647
  | _ => false

private def indexExpr : Advanced.Expr → Bool
  | .column _ _ none => true
  | .binary .sub (.literal (.int k)) (.column _ _ none) => k ≤ 2147483647
  | .binary .mod (.column _ _ none) (.literal (.int k)) => k > 0 && k ≤ 2147483647
  | .binary .mod (.binary .div (.column _ _ none) (.literal (.int n))) (.literal (.int k)) =>
    n > 0 && n ≤ 2147483647 && k > 0 && k ≤ 2147483647
  | _ => false

private def seriesField : Advanced.SelectItem → Bool
  | .expression (.cast e ⟨.text,[]⟩) _ => indexExpr e || literal e
  | .expression (.cast (.literal (.text s)) ⟨.name,[]⟩) _ =>
    s.utf8ByteSize < 64 && !s.toList.contains '\u0000'
  | .expression (.caseExpr (some e) branches (some fallback)) _ =>
    indexExpr e && branches.all (fun pair => literal pair.1 && literal pair.2) &&
      (literal fallback || indexExpr fallback)
  | .expression (.call name [.literal (.text _),.literal (.int len),.literal (.text _)]) _ =>
    (name == ["rpad"] || name == ["pg_catalog","rpad"]) && len ≤ 1048576
  | .expression e _ => generator e || indexExpr e || literal e
  | _ => false

/-- PostgreSQL resolves an unknown result literal to text after processing
the top-level target list. Never erase a nested cast or a typed operand. -/
private def literalTarget : Advanced.SelectItem → Option Advanced.SelectItem
  | .expression (.cast (.literal (.text s)) ⟨.named none "unknown",[]⟩) (some n) =>
    some (.expression (.literal (.text s)) (some n))
  | item@(.expression (.decimal _) _) => some item
  | item@(.expression e _) => if literal e then some item else none
  | _ => none

private def catalogFilter : Option Advanced.Expr → Bool
  | none => true
  | some (.pattern (.column none "relname" none) (.literal (.text pat)) false) =>
    pat.length ≤ 128 && pat.toList.all (fun c => c.isAlphanum || c == '_' || c == '%')
  | some (.regex (.column none "relname" none) (.literal (.text pat)) false false) =>
    pat.length ≤ 128 && pat.toList.all (fun c => c.isAlphanum || c == '_')
  | some (.binary .eq (.column none "relkind" none) (.literal (.text s))) => s.utf8ByteSize == 1
  | some (.inList (.column none "relname" none) xs) =>
    xs.all fun | .literal (.text _) => true | _ => false
  | some (.binary .eq (.column none "relnamespace" none) (.scalarQuery q)) =>
    match q.body with
    | .select core =>
      q == {body := .select {
        items := [.expression (.column none "oid" none) none],
        source := some (.table "pg_namespace" none [] none), whereClause := core.whereClause}} &&
      (core.whereClause matches some (.binary .eq (.column none "nspname" none) (.literal (.text _))))
    | _ => false
  | _ => false

private def relnameFilter : Advanced.Expr → Bool
  | .binary .eq (.column (some _) "relname" none) (.literal (.text _)) => true
  | _ => false

/-- UNION ALL preserves a common base type but discards differing
modifiers. A bit or bpchar descriptor with typmod -1 is distinct from
a new BIT or CHAR declaration with the implicit length one. -/
private def fixedWidthArm (q : Advanced.Query) : Bool := Id.run do
  let .select core := q.body | return false
  unless q == {body := .select {items := core.items}} && !core.items.isEmpty do return false
  return core.items.all fun
    | .expression (.cast (.literal (.text _)) ⟨.char,[n]⟩) alias =>
      alias.all TableNamespace.idOK && 0 < n && n ≤ 10485760
    | .expression (.cast (.literal (.int k)) ⟨.bit,[n]⟩) alias =>
      alias.all TableNamespace.idOK && k ≤ 2147483647 && 0 < n && n ≤ 83886080
    | _ => false

private def source (q : Advanced.Query) : Option (List OutputColumn) := do
  guard (q == {body := q.body})
  if let .set .union true l r := q.body then
    guard (fixedWidthArm l && fixedWidthArm r)
    let cert ← (SelectContract.checkQuery .basicV37 [] [] q 1024).toOption
    guard (cert.output.all fun c => c.type.base == .char [] || c.type.base == .bit [])
    return cert.output
  if let .values rows := q.body then
    guard (rows.all fun row => row.all fun
      | .cast (.literal (.text _)) ⟨.date,[]⟩ => true
      | e => literal e)
    return (← (SelectContract.checkQuery .basicV37 [] [] q 1024).toOption).output
  let .select s := q.body | none
  guard (s == {items := s.items, source := s.source, whereClause := s.whereClause, distinct := s.distinct})
  match s.source with
  | some (.table "pg_class" none [] ns) =>
    guard (ns.all (· == "pg_catalog") && !s.distinct && catalogFilter s.whereClause &&
      s.items.all fun | .expression (.column ..) _ | .all .. => true | _ => false)
    let registry : PgCatalogContract.Registry := ⟨PgCatalogContract.relations⟩
    return (← (PgCatalogContract.check .basicV37 registry [] [] q 1024).toOption).output
  | some (.join .cross (.table "pg_stat_user_tables" _ [] (some "pg_catalog"))
      (.table "pg_statio_user_tables" _ [] (some "pg_catalog")) sep) =>
    guard (sep matches .none | .comma)
    let some (.binary .and left right) := s.whereClause | none
    guard (!s.distinct && relnameFilter left && relnameFilter right && s.items.all fun
      | .expression (.column ..) _ | .expression (.binary .add (.column ..) (.column ..)) _
      | .expression (.call ["pg_stat_get_snapshot_timestamp"] []) _ => true
      | _ => false)
    SystemRelations.check? q
  | some (.rangeFunction call _ _ false false) =>
    guard (generator call && s.whereClause.isNone && s.items.all seriesField && !SetReturningContract.handles q)
    return (← (SelectContract.checkQuery .basicV37 [] [] q 1024).toOption).output
  | none =>
    guard (s.whereClause.isNone && !s.distinct)
    -- Preserve the explicit target alias. Strip only a proven int4 identity
    -- cast on a single two-argument generator with bounded int4 endpoints.
    if let [.expression (.cast call ⟨.int,[]⟩) (some label)] := s.items then
      if generator call then
        let query : Advanced.Query := {body := .select {items := [.expression call (some label)]}}
        let cert ← (SetReturningContract.check 1024 .basicV37 [] [] query).toOption
        let [col] := cert.output | none
        guard (col.type.base == .int32 && col.collation.isNone && col.name == label)
        return [col]
    if SetReturningContract.handles q then
      guard (s.items.all seriesField && (s.items.filter SetReturningContract.direct).length == 1)
      return (← (SetReturningContract.check 1024 .basicV37 [] [] q).toOption).output
    let items ← s.items.mapM literalTarget
    guard (items != s.items)
    return (← (SelectContract.checkQuery .basicV37 [] [] {body := .select {items}} 1024).toOption).output
  | _ => none

private def register (cmd : Advanced.Statement) : Option Registration := do
  let (mv,schema,n,aliases,q) ← match cmd with
    | .materialization (.create mv _ ns n aliases q data) => do
      guard (ns.all (· == "public"))
      if q.body matches .set .. then guard (!data && !mv)
      pure (mv,"public",n,aliases,q)
    | .queryInto c => do
      let d := c.destination
      let .select sel := c.query.body | none
      guard (!c.materialized && c.innerInto.isNone && d.persistence == .temporary &&
        d.target.database.isNone && d.target.schema.isNone && !d.withoutOids && d.onCommit.isNone &&
        d.tablespace.isNone && d.storage.isEmpty && d.accessMethod.isNone &&
        (sel.source matches some (.table "pg_class" none [] _)))
      pure (false,"pg_temp",d.target.name,d.aliases,c.query)
    | _ => none
  guard (TableNamespace.idOK n && TableNamespace.idOK ("_" ++ n) &&
    !relationNames.contains n && !catalogNames.contains n && !catalogNames.contains ("_" ++ n))
  let out ← source q
  guard (!out.isEmpty && MaterializationContract.storedColumnsOk aliases out)
  let cols ← (ViewContract.viewColumns aliases out).mapM field
  return {name := n, schema, kind := if mv then "m" else "r", arrayType := "_" ++ n, columns := cols}

structure Certificate (cmd : Advanced.Statement) where
  registration : Registration
  checked : register cmd = some registration

def check (cmd : Advanced.Statement) : Option (Certificate cmd) :=
  match h : register cmd with
  | none => none
  | some out => some ⟨out,h⟩

end SQLean.InitialCatalog.MaterializationRegistration
