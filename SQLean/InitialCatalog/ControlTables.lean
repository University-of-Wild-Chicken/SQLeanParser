import SQLean.InitialCatalog.DefinitionLookup

/-!
Additional CREATE TABLE judgments for an initially empty public schema.
Successful shape checks project the new relation and the facts they establish.
A foreign key can have several eligible indexes. Reuse the full storage
transition with a witness for relative index OID order in that case.
-/
namespace SQLean.InitialCatalog.ControlTables
open Advanced DDLContract.TableStorage
open Lean (Json toJson)

def profileName := "sqlean-pg16-initial-table-rules-v0.1"

structure Outcome where
  rule : String
  code : Option String
  facts : List (String × Json) := []

private def reject (rule code : String) : Outcome := ⟨rule,some code,[]⟩
private def accept (rule : String) : Outcome := ⟨rule,none,[]⟩
private def integer : DataType := ⟨.int,[]⟩
private def plain (col : Column) := col == {name := col.name, type := integer : Column}
private def number (e : Advanced.Expr) : Bool := match e with
  | .literal (.int n) => n ≤ 2147483647
  | _ => false
private def basic (col : Column) : Bool :=
  col.type == integer && col.nullable.isNone && col.defaultValue.all number && !col.primaryKey && !col.unique

private def absent (target : TableDefinitionRef) : Bool :=
  TableNamespace.idOK target.name &&
    target.schema.any (fun s => TableNamespace.idOK s && unknownSchema s)

/-- Namespace lookup for LIKE precedes expansion of any copied attributes.
Only pass plain local columns before the first reference. -/
private def copied (c : Advanced.CreateTable) : Option Outcome := do
  let o := c.options
  guard (o.partitionBy.isNone && o.writtenStorage.isEmpty && c.constraints.isEmpty &&
    (o.onCommit.isNone || o.persistence == .temporary))
  let source ← match o.likeTable with
    | some (ref,_) => do
      guard (o.declarations.isEmpty && c.columns.isEmpty)
      pure ref
    | none => do
      let cols := o.declarations.takeWhile fun d => d matches .column _ []
      guard (cols.all fun d => match d with
        | .column col [] => plain col || col == {name := col.name, type := ⟨.text,[]⟩ : Column}
        | _ => false)
      let .like ref _ ← o.declarations[cols.length]? | none
      pure ref
  guard (absent source)
  return reject "like-schema" "3F000"

private def tableState : State :=
  {storage false with
    builtinCasts := some true, builtinOpclasses := some true,
    additionalRoutines := some [], lz4 := some true}

private def isReference : CreateTableElement → Bool
  | .rule ⟨_,.references ..,_⟩ => true
  | _ => false

/-- Obtain the allocated names by registering just the keys. The final
transition checks all references against precisely this key inventory.
The numbers are ranks represented as legal OIDs, not actual backend OIDs. -/
private def order? (c : Advanced.CreateTable) : Option IndexOidOrder := do
  let ds := c.options.declarations.filter (fun e => !isReference e)
  let keys := {c with options := {c.options with declarations := ds}}
  let .ok r := DDLContract.TableStorage.apply [] (tableNamespace false) tableState keys | none
  let [t] := r.tables | none
  guard (t.namedKeys.length ≥ 2)
  -- namedKeys groups written inline constraints separately. Use declaration
  -- order when the table mixes bare and DEFERRABLE unique keys.
  let columns := ds.filterMap fun
    | .key (.unique keys) | .rule ⟨_,.key false _ (.columns keys) _,_⟩ => some keys
    | _ => none
  guard (columns.length == t.namedKeys.length && columns.Nodup)
  let ns ← columns.mapM fun keys =>
    (t.namedKeys.find? fun pair => pair.2 == keys).map Prod.fst
  return ⟨("public", c.name), ns.zipIdx.map (fun (name,i) => (name,16384+i))⟩

private def transition (c : Advanced.CreateTable) : Option Outcome := do
  let ordered := c.options.declarations.any isReference
  guard (ordered || c.ifNotExists)
  let order ← if ordered then (order? c).map some else some none
  let st := {tableState with indexOidOrder := order}
  let p := SelectContract.Profile.basicV37
  let .ok verdict := DDLContract.TableStorage.analyze p [] [] (tableNamespace false) st c false | none
  match verdict with
  | .certified step =>
    let [t] := step.result.tables | none
    let [s] := step.result.storage.stored | none
    let refs := s.properties.constraints.filterMap fun r =>
      r.foreignKey.map fun fk => Json.mkObj [("constraint", toJson r.name), ("index",toJson fk.referencedIndex)]
    guard (!ordered || !refs.isEmpty)
    return ⟨if ordered then "ordered-reference" else "heap",none,
      [("indexOrder",toJson (order.toList.flatMap fun v => v.entries.map Prod.fst)),
       ("references",toJson refs),("columns",toJson (t.columns.map (·.name))),
       ("sequences",toJson (s.properties.sequences.map (·.name)))]⟩
  | .refuted code _ => return reject "heap" code
  | _ => none

private def greater (col : Column) : Advanced.Expr → Bool
  | .binary .gt (.column none n none) x => n == col.name && number x
  | _ => false

private def checkColumns (c : Advanced.CreateTable) : Option Outcome := do
  guard (c.constraints.isEmpty && c.options.writtenStorage.isEmpty)
  let ds := c.options.declarations
  if let some (method,ks) := c.options.partitionBy then
    let [.column a [],.column b [⟨none,.generated e true,[]⟩]] := ds | none
    guard (plain a && plain b)
    match e,ks with
    | .binary .add (.column none n none) v,[⟨.column key,none,none⟩] =>
      guard (n == a.name && number v && key == b.name && ["list","hash","range"].contains method)
      return reject "generated-partition-key" "42P17"
    | .call [fn] [.column none whole none],[⟨.expression term,none,none⟩] =>
      -- ParseFuncOrColumn first tries selecting a field of the whole row.
      -- Both occurrences therefore name a live int4 column, not a function.
      guard (whole == c.name && !c.columns.any (·.name == whole) && fn == a.name &&
        term == e && method == "range")
      return ⟨"field-projection",none,[("attribute",toJson a.name)]⟩
    | _,_ => none
  match ds with
  | [.column a [⟨none,.check (.isNull (.column none "tableoid" none) _),[]⟩]] =>
    guard (plain a)
    return accept "tableoid-check"
  | [.column a [],.column b [⟨none,.generated (.column none "tableoid" none) true,[]⟩]] =>
    guard (plain a && plain b)
    return accept "tableoid-generation"
  | [.column a [⟨none,.storage "plain",[]⟩],.column b [⟨none,.storage "extended",[]⟩]] =>
    guard (plain a && b == {name := b.name,type := ⟨.text,[]⟩ : Column})
    return accept "attribute-storage"
  | [.column a [⟨some n,.check (.literal (.bool _)),[]⟩]] =>
    guard (plain a && TableNamespace.idOK n)
    return accept "named-check"
  | [.column a [⟨some n,.check e,[]⟩],.column b [⟨some m,.key false none .column index,[]⟩]] =>
    guard (plain a && plain b && greater a e && n == m && TableNamespace.idOK n && index == {})
    return reject "constraint-name" "42710"
  | [.column a [],.column b [⟨none,.references [] target [key] [] none,[]⟩]] =>
    guard (plain {a with primaryKey := false} && a.primaryKey && plain b && absent target &&
      TableNamespace.idOK key)
    return reject "reference-schema" "3F000"
  | _ => none

private def partitions (c : Advanced.CreateTable) : Option Outcome := do
  let o := c.options
  if let [⟨["fillfactor"],some (.number v)⟩] := o.writtenStorage then
    guard (o.partitionBy.isNone && c.columns.all basic && o.declarations.isEmpty &&
      c.constraints.isEmpty && v.length == 1 && v.toNat?.isSome)
    return reject "heap-fillfactor" "22023"
  guard (o.writtenStorage.isEmpty)
  let (method,[⟨term,none,opclass⟩]) ← o.partitionBy | none
  guard (["hash","range","list"].contains method)
  let cols := c.columns.map (·.name)
  if let [.column a [],.rule ⟨none,.check e,[.noInherit]⟩] := o.declarations then
    guard (basic a && greater a e && term == .column a.name && opclass.isNone)
    return reject "partition-inheritance" "42P16"
  guard (o.declarations.isEmpty)
  if let .column name := term then
    guard (c.columns.all basic)
    if let [.primaryKey [n]] := c.constraints then
      guard (opclass.isNone && cols.contains n && cols.contains name && n != name)
      return reject "partition-key-coverage" "0A000"
    guard (c.constraints.isEmpty && DDLContract.userColumn name)
    if !cols.contains name then return reject "partition-column" "42703"
    let [cl] ← opclass | none
    guard (TableNamespace.idOK cl && !(Operators.classes (if method == "hash" then "hash" else "btree")).contains cl)
    return reject "partition-opclass" "42704"
  guard (opclass.isNone && c.constraints.isEmpty)
  match term with
  | .expression (.cast (.row [.column none first none,.column none second none]) _) =>
    guard (c.columns.all basic && cols.contains first && !cols.contains second &&
      DDLContract.userColumn second && second != c.name)
    return reject "row-field" "42703"
  | .expression (.binary .add (.column none n none) val) =>
    guard (cols.contains n && number val && c.columns.any (·.unique) &&
      c.columns.all fun col => basic {col with unique := false})
    return reject "expression-unique" "0A000"
  | _ => none

private def derive (c : Advanced.CreateTable) : Option Outcome := do
  let o := c.options
  guard (c.schema.all (· == "public") && TableNamespace.idOK c.name &&
    (c.columns.map (·.name)).Nodup && c.columns.all (fun col =>
      TableNamespace.idOK col.name && DDLContract.userColumn col.name) &&
    o.origin == .ordinary && o.inherits.isEmpty && o.accessMethod.isNone &&
    o.storage.isEmpty && !o.withoutOids && o.tablespace.isNone)
  if let some miss := copied c then return miss
  guard (o.likeTable.isNone && o.onCommit.isNone && o.persistence == .permanent && !c.columns.isEmpty)
  checkColumns c <|> partitions c <|> transition c

structure Certificate (c : Advanced.CreateTable) where
  result : Outcome
  verified : derive c = some result

def check? (c : Advanced.CreateTable) : Option (Certificate c) := do
  let ⟨r,h⟩ ← (derive c).attach
  return ⟨r,h⟩

theorem unique {c : Advanced.CreateTable} (a b : Certificate c) : a.result = b.result :=
  Option.some.inj (a.verified.symm.trans b.verified)

def Certificate.json {cmd} (c : Certificate cmd) : Json :=
  Json.mkObj ([("rule",toJson c.result.rule),("sqlstate",toJson c.result.code),
    ("table",toJson cmd.name)] ++ c.result.facts)

def Certificate.conditions {cmd} (c : Certificate cmd) :=
  ["The public and temporary namespaces are initially empty. PostgreSQL 16.15 stock types, casts and operator classes are visible. The role can create the relation. No concurrent DDL, hooks or name conflicts."] ++
    if c.result.rule == "ordered-reference" then
      ["The new unique indexes receive increasing OIDs in the reported indexOrder. The index order premise is local to this statement."] else []

end SQLean.InitialCatalog.ControlTables
