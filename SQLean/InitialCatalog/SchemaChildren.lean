import SQLean.InitialCatalog.Spec
import SQLean.InitialCatalog.Roles
import SQLean.SchemaElementContract.Checker
import SQLean.SequenceContract.Parameters
import Lean.Data.Json

/-!
CREATE SCHEMA runs its child utilities in family order. In a fresh namespace
check each empty table's key, inheritance and reference constraints against
earlier tables. Keep the physical registration separate from the ordinary
schema checker, which validates the projected columns, views and indexes.
Unknown options, unsupported bounds and namespace collisions defer.
-/
namespace SQLean.InitialCatalog.SchemaChildren
open Advanced

structure Field where
  name : Name
  sqlType : String
  notNull : Bool
  sequenceKind : String := ""
  deriving Lean.ToJson, Inhabited

structure Reference where
  columns : List Name
  target : Name
  keys : List Name
  deferred : Bool
  deferrable : Bool
  updateCascade : Bool
  deleteCascade : Bool
  deriving Lean.ToJson, Inhabited

structure Relation where
  name : Name
  fields : List Field
  primaryKey : List Name
  uniqueKeys : List Name
  references : List Reference
  strategy : String
  partitionKey : Option Name
  parent : Option Name := none
  bound : List Nat := []
  deriving Lean.ToJson, Inhabited

private def safeName (n : Name) :=
  TableNamespace.idOK n && !n.startsWith "_" &&
    !["tableoid","ctid","xmin","xmax","cmin","cmax","oid"].contains n

private def primary (cols : List Advanced.Column) (t : CreateTable) : Option (List Name) := do
  let singles := (cols.filter (·.primaryKey)).map (·.name)
  match t.constraints with
  | [] => guard (singles.length ≤ 1); return singles
  | [.primaryKey keys] => do
    guard (singles.isEmpty && !keys.isEmpty && keys.length ≤ 8 && keys.Nodup &&
      keys.all fun k => cols.any (·.name == k))
    return keys
  | _ => none

private def fields (cols : List Advanced.Column) (keys : List Name) : Option (List Field) := do
  guard (!cols.isEmpty && cols.length ≤ 32 && (cols.map (·.name)).Nodup)
  cols.mapM fun c => do
    guard (safeName c.name && c.nullable != some true && !(c.unique && keys.contains c.name))
    let serial := c.type == ⟨.named none "serial",[]⟩
    let text := c.type == ⟨.text,[]⟩
    guard ((serial || text || c.type == ⟨.int,[]⟩) &&
      c.defaultValue.all (fun | .literal (.text _) => text | _ => false))
    return {
      name := c.name, sqlType := if text then "text" else "int4",
      notNull := serial || c.nullable == some false || keys.contains c.name,
      sequenceKind := if serial then "serial" else ""}

private def integral (cols : List Field) (n : Name) :=
  cols.any (fun f => f.name == n && f.sqlType == "int4")

private def foreignKey (schema : Name) (previous : List Relation) (cols : List Field)
    (column : Option Name) (rule : TableRule) : Option Reference := do
  let .references localKeys target keys actions none := rule.clause | none
  let source ← match column with
    | some n => do guard (localKeys.isEmpty); pure [n]
    | none => some localKeys
  let ref ← previous.find? (·.name == target.name)
  guard (target.schema.all (· == schema) && ref.parent.isNone && !source.isEmpty && source.Nodup &&
    source.all (integral cols) && source.length == ref.primaryKey.length &&
    (keys.isEmpty || keys == ref.primaryKey) && ref.primaryKey.all (integral ref.fields) &&
    rule.name.all (fun n => safeName n && !n.endsWith "_pkey" && !n.endsWith "_key") &&
    (actions.map Prod.fst).Nodup && actions.all (·.2 == .cascade))
  let attrs := rule.attributes
  guard (attrs.isEmpty || attrs == [.deferrable true,.initiallyDeferred false] ||
    attrs == [.deferrable true,.initiallyDeferred true])
  return {
    columns := source, target := target.name, keys := ref.primaryKey,
    deferred := attrs.contains (.initiallyDeferred true), deferrable := !attrs.isEmpty,
    updateCascade := actions.contains (false,.cascade), deleteCascade := actions.contains (true,.cascade)}

private def declarations (schema : Name) (previous : List Relation) (t : CreateTable)
    (before : List Field) : Option (List Field × List Reference) := do
  let ds := t.options.declarations
  if ds.isEmpty then return (before,[])
  let written := ds.filterMap fun | .column c _ => some c | _ => none
  guard (written == t.columns)
  let mut cols := before
  let mut refs := []
  for item in ds do
    match item with
    | .rule r =>
      refs := (← foreignKey schema previous cols none r) :: refs
    | .column c rs =>
      match rs with
      | [] => pure ()
      | [⟨none,.identity true [],[]⟩] =>
        guard (c.type == ⟨.int,[]⟩ && c.defaultValue.isNone)
        cols := cols.map fun f => if f.name == c.name then {f with sequenceKind := "identity",notNull := true} else f
      | [r] => refs := (← foreignKey schema previous cols (some c.name) r) :: refs
      | [⟨none,.check (.binary .gt (.column none n none) (.literal (.int limit))),[]⟩, r,
          ⟨none,.defaultValue (.literal (.int value)),[]⟩] =>
        guard (c.name == n && c.type == ⟨.int,[]⟩ && c.defaultValue.isNone &&
          limit ≤ 2147483647 && value ≤ 2147483647)
        refs := (← foreignKey schema previous cols (some c.name) r) :: refs
      | _ => none
    | _ => none
  guard (refs.length ≤ 1)
  return (cols,refs)

/-- pg_catalog.abs(int4) is immutable. Fold only inputs whose
positive magnitude is representable, including the result of negation.
The int4 minimum and wider literals stay outside this judgment. -/
inductive Int4Magnitude : Advanced.Expr → Nat → Prop where
  | positive (fits : n ≤ 2147483647) :
      Int4Magnitude (.call ["pg_catalog","abs"] [.literal (.int n)]) n
  | negative (fits : n ≤ 2147483647) :
      Int4Magnitude (.call ["pg_catalog","abs"] [.unary .neg (.literal (.int n))]) n

private def magnitude? : (e : Advanced.Expr) → Option {n // Int4Magnitude e n}
  | .call ["pg_catalog","abs"] [.literal (.int n)] =>
    if fits : n ≤ 2147483647 then some ⟨n,.positive fits⟩ else none
  | .call ["pg_catalog","abs"] [.unary .neg (.literal (.int n))] =>
    if fits : n ≤ 2147483647 then some ⟨n,.negative fits⟩ else none
  | _ => none

private def endpoint : PartitionDatum → Option Nat
  | .minimum => some 0
  | .maximum => some 2147483649
  | .value (.literal (.int i)) => do guard (i ≤ 2147483647); return i+1
  | .value e => do return (← magnitude? e).val + 1
  | .currentTimestamp => none

/-- Range endpoints use an order-preserving +1 offset between the sentinels.
LIST members are unshifted int4 literals. Siblings may not overlap. -/
private def partitionBound (previous : List Relation) (parent : Relation)
    (bound : TablePartitionBound) : Option (List Nat) := do
  let siblings := previous.filter (·.parent == some parent.name)
  match parent.strategy, bound with
  | "list", .list values =>
    let numbers ← values.mapM (fun | .literal (.int n) => some n | _ => none)
    guard (!numbers.isEmpty && numbers.Nodup && numbers.all (fun n => n ≤ 2147483647 &&
      !siblings.any (fun old => old.bound.contains n)))
    return numbers
  | "range", .range [a] [b] =>
    let low ← endpoint a
    let high ← endpoint b
    guard (low < high && siblings.all fun old =>
      match old.bound with | [l,h] => high ≤ l || h ≤ low | _ => false)
    return [low,high]
  | _,_ => none

private def table (schema : Name) (previous : List Relation) (t : CreateTable) : Option Relation := do
  guard (safeName t.name && !relationNames.contains t.name && !t.ifNotExists && t.schema.all (· == schema) && !previous.any (·.name == t.name) &&
    t.options == {origin := t.options.origin, declarations := t.options.declarations, partitionBy := t.options.partitionBy})
  let (base,keys,uniqueCols,parent,bound) ← match t.options.origin with
    | .ordinary => do
      let keys ← primary t.columns t
      let columns ← fields t.columns keys
      pure (columns,keys,(t.columns.filter (·.unique)).map (·.name),none,[])
    | .partition ref bound => do
      let parent ← previous.find? (·.name == ref.name)
      guard (ref.schema.all (· == schema) && t.columns.isEmpty && t.constraints.isEmpty &&
        parent.uniqueKeys.isEmpty && parent.fields.all (·.sequenceKind.isEmpty))
      pure (parent.fields,parent.primaryKey,[],some ref.name,← partitionBound previous parent bound)
    | _ => none
  let (columns,refs) ← declarations schema previous t base
  if let some n := parent then
    let source ← previous.find? (·.name == n)
    guard (refs.isEmpty || (source.parent.isNone && source.references.isEmpty))
  let (strategy,key) ← match t.options.partitionBy with
    | none => some ("",none)
    | some (method,[⟨.column n,none,none⟩]) => do
      guard ((method == "list" || method == "range") && integral columns n &&
        (keys.isEmpty || keys.contains n) && uniqueCols.isEmpty && columns.all (·.sequenceKind.isEmpty))
      pure (method,some n)
    | _ => none
  return {
    name := t.name, fields := columns, primaryKey := keys, uniqueKeys := uniqueCols,
    references := refs, strategy, partitionKey := key, parent, bound}

private def auxiliary (r : Relation) : List Name :=
  (if r.primaryKey.isEmpty then [] else [r.name ++ "_pkey"]) ++
  r.uniqueKeys.map (fun n => r.name ++ "_" ++ n ++ "_key") ++
  (r.fields.filter (fun f => !f.sequenceKind.isEmpty)).map (fun f => r.name ++ "_" ++ f.name ++ "_seq")

private def ordinary (r : Relation) : CreateTable :=
  {name := r.name, columns := r.fields.map fun f =>
    {name := f.name, type := ⟨if f.sqlType == "text" then .text else .int,[]⟩,
      nullable := if f.notNull then some false else none}}

structure Projection where
  tables : List Relation
  elements : List SchemaElement

def project (cmd : CreateSchema) (elements : List SchemaElement) : Option Projection := do
  let .named ns none := cmd.target | none
  guard (!cmd.ifNotExists && safeName ns && (SchemaElementContract.actionError cmd elements).isNone)
  let mut tables : List Relation := []
  let mut names : List Name := []
  let mut children : List SchemaElement := []
  for e in SchemaElementContract.scheduled elements do
    match e with
    | .table t =>
      let r ← table ns tables t
      names := (r.name :: auxiliary r) ++ names
      tables := tables ++ [r]
      children := SchemaElement.table (ordinary r) :: children
    | .view v =>
      guard (v.persistence == .permanent && !v.replace && !v.recursive && v.options.isEmpty &&
        v.into.isNone && v.checkOption.isNone && safeName v.name && v.aliases.isEmpty && v.schema.isNone)
      let .select sel := v.query.body | none
      let some (.table n none [] none) := sel.source | none
      let src ← tables.find? (·.name == n)
      guard (v.query == {body := .select {items := sel.items,source := sel.source}} &&
        !sel.items.isEmpty && sel.items.all fun
          | .expression (.binary .add (.column none k none) (.literal (.int i))) (some alias) =>
            integral src.fields k && i ≤ 2147483647 && safeName alias
          | _ => false)
      names := v.name :: names
      children := e :: children
    | .index i =>
      let some name := i.name | none
      let t ← tables.find? (·.name == i.table)
      let [key] := i.keys | none
      guard (t.strategy.isEmpty && !i.only && !i.concurrently && !i.ifNotExists && i.method.isNone &&
        i.includes.isEmpty && i.nullsNotDistinct.isNone && key == {name := key.name} &&
        t.fields.any (·.name == key.name))
      names := name :: names
      children := e :: children
    | _ => none
  guard (!tables.isEmpty && tables.length ≤ 32 && names.all TableNamespace.idOK && names.Nodup &&
    !names.any (·.startsWith "_"))
  return ⟨tables, children.reverse⟩

structure Certificate (cmd : CreateSchema) (elements : List SchemaElement) where
  physical : Projection
  expanded : project cmd elements = some physical
  checked : SchemaElementContract.Certificate .basicV37 (some roleSchema)
    (some (tableNamespace false)) cmd physical.elements

def check (cmd : CreateSchema) (es : List SchemaElement) : Option (Certificate cmd es) := do
  match h : project cmd es with
  | none => none
  | some out =>
    let cert ← (SchemaElementContract.check .basicV37 (some roleSchema)
      (some (tableNamespace false)) cmd out.elements 1024).toOption
    return ⟨out,h,cert⟩

private def firstView (v : ViewDefinition) : Option String := do
  if v.recursive then
    -- The recursive view becomes a WITH RECURSIVE binding whose column
    -- aliases must fit the output of the defining query.
    guard (v.schema.isNone && safeName v.name && v.persistence == .permanent &&
      v.options.isEmpty && v.checkOption.isNone && v.into.isNone &&
      v.aliases.length == 1 && v.aliases.all safeName && v.query == {body := .select {items := []}})
    return "42P10"
  guard (!v.replace && !v.recursive && v.schema.isNone && v.aliases.isEmpty && v.options.isEmpty &&
    v.checkOption.isNone && v.into.isNone && safeName v.name)
  let .select sel := v.query.body | none
  if v.persistence == .temporary then
    let [.expression (.literal (.int n)) none] := sel.items | none
    guard (n ≤ 2147483647 && v.query == {body := .select {items := sel.items}})
    return "42P16"
  let some (.table n none [] none) := sel.source | none
  let [.expression (.column none _ none) none] := sel.items | none
  guard (v.persistence == .permanent && v.query == {body := .select {items := sel.items,source := sel.source}} &&
    safeName n && !relationNames.contains n)
  return "42P01"

private def failingBound (ns : Name) (parent child : CreateTable) : Option String := do
  let r ← table ns [] parent
  guard (r.strategy == "range" && r.primaryKey.isEmpty && r.fields.length == 1 &&
    child.name != parent.name && safeName child.name && child.schema.isNone && child.columns.isEmpty &&
    !child.ifNotExists && child.constraints.isEmpty && child.options == {origin := child.options.origin})
  let .partition src (.range [.value (.literal (.int n))] [.value (.call [schema,_] [.literal (.int arg)])]) :=
    child.options.origin | none
  guard (src.schema.isNone && src.name == parent.name && n ≤ 2147483647 && arg ≤ 2147483647 &&
    schema != ns && safeName schema && unknownSchema schema)
  return "3F000"

/-- A sibling conflict requires two independently well-formed
partitions of the same root, and a concrete shared int4 key. -/
private def overlapping (ns : Name) (root x y : CreateTable) : Option String := do
  let p ← table ns [] root
  guard (p.strategy == "list" && p.fields.length == 1 && p.primaryKey.isEmpty &&
    root.options.declarations.isEmpty && x.name != y.name &&
    x.options == {origin := x.options.origin} && y.options == {origin := y.options.origin})
  let first ← table ns [p] x
  let last ← table ns [p] y
  guard (first.parent == some p.name && last.parent == some p.name)
  let some _ := first.bound.find? (fun n => last.bound.contains n) | none
  return "42P17"

/-- The stock integer B-tree operator family cannot compare text with
an integer key, nor can text equality accept an implicit int4 argument.
Check name registration and the referenced primary key first. -/
private def incompatible (ns : Name) (parent child : CreateTable) : Option String := do
  let [key] := parent.columns | none
  let [col] := child.columns | none
  let [.column written [⟨none,.references [] target keys [] none,[]⟩]] := child.options.declarations | none
  guard (written == col && parent.options == {} && parent.constraints.isEmpty &&
    key == {name := key.name,type := key.type,primaryKey := true} &&
    col == {name := col.name,type := col.type} && child.constraints.isEmpty &&
    child.options == {declarations := child.options.declarations} &&
    target.name == parent.name && target.schema.all (· == ns) && (keys.isEmpty || keys == [key.name]))
  let p ← table ns [] parent
  let c ← table ns [p] {child with options := {}}
  guard (p.primaryKey == [key.name] && (auxiliary p).all TableNamespace.idOK &&
    !(auxiliary p).contains c.name && [key.type,col.type].all
      (fun t => t == ⟨.int,[]⟩ || t == ⟨.text,[]⟩) && key.type != col.type)
  return "42804"

/-- PostgreSQL validates sequence options before registering the relation
in its destination namespace. A valid sequence cannot be temporary inside
an ordinary named CREATE SCHEMA. -/
private def temporarySequence (seq : SequenceDDL) : Option String := do
  guard (seq.create && !seq.conditional && seq.target.schema.isNone && safeName seq.target.name &&
    seq.persistence == .temporary && (seq.options.isEmpty || (seq.options matches [.start _])) &&
    seq.options.all SequenceContract.numberInRange)
  let params := SequenceContract.parameters none seq.options
  return if params.legal then "42P16" else "22023"

/-- Header and namespace checks precede lookup of the first view or bound. -/
private def lookup? (cmd : CreateSchema) (es : List SchemaElement) : Option String := do
  let .named ns none := cmd.target | none
  guard (!cmd.ifNotExists && (SchemaElementContract.actionError cmd es).isNone)
  let h ← (SchemaContract.check (some roleSchema) cmd 1024).toOption
  guard h.created
  match es with
  | [.view v] => firstView v
  | [.sequence seq] => temporarySequence seq
  | [.sequence a,.sequence b] =>
    guard (a == b && a.create && !a.conditional && a.target.schema.isNone &&
      safeName a.target.name && a.options.isEmpty && a.persistence == .permanent)
    return "42P07"
  | [.index i] =>
    guard (!i.concurrently && i.schema.isNone && safeName i.table)
    return "42P01"
  | [.trigger t] =>
    guard (t.relation.schema.isNone && t.relation.database.isNone && safeName t.relation.name &&
      t.events == [.insert] && t.transitions.isEmpty && t.fromRelation.isNone &&
      t.attributes.isEmpty && t.condition.isNone && !t.replace)
    return "42P01"
  | [.grant g] =>
    let .objects .table [target] := g.targets | none
    guard (target.schema.isNone && target.database.isNone && safeName target.name &&
      !relationNames.contains target.name && g.edit == .grant false && g.privileges == .all [] &&
      g.grantees == [.currentRole] && g.grantor.isNone)
    return "42P01"
  | [.table t] =>
    guard (t.schema.isNone && safeName t.name && t.columns.isEmpty && t.constraints.isEmpty &&
      t.options == {origin := t.options.origin})
    match t.options.origin with
    | .typed r =>
      guard (r.schema.all (· == "pg_catalog") && safeName r.name)
      if !(← hasType? r.schema r.name) then return "42704"
      -- A stock catalog relation has a row type but is not a
      -- standalone composite type suitable for CREATE TABLE OF.
      guard (r.name.startsWith "pg_" && relationNames.contains r.name)
      return "42809"
    | .partition r .fallback =>
      guard (r.schema.isNone && safeName r.name && !relationNames.contains r.name)
      return "42P01"
    | _ => none
  | [.table p,.table t] => failingBound ns p t <|> incompatible ns p t
  | [.table p,.table a,.table b] => overlapping ns p a b
  | _ => none

structure Refutation (cmd : CreateSchema) (es : List SchemaElement) where
  code : String
  failed : lookup? cmd es = some code

def refute? (cmd : CreateSchema) (es : List SchemaElement) : Option (Refutation cmd es) :=
  match h : lookup? cmd es with
  | none => none
  | some code => some ⟨code,h⟩

def conditions : List String :=
  ["Registration describes empty permanent tables, declared foreign keys and partition edges. Inherited triggers, later inserts, generated key values and DML execution are outside this judgment."]

end SQLean.InitialCatalog.SchemaChildren
