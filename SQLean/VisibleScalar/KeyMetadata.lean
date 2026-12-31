import SQLean.CatalogSyntax
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

/-! Functional dependencies for GROUP BY over an ordinary base table.
The shared table decoder already preserves the key columns. An optional
boolean on that same table records pg_constraint.condeferrable. Neither
the initial constraint mode nor a SET CONSTRAINTS command changes it. -/
namespace SQLean.VisibleScalar.KeyMetadata
open Advanced
open Lean (Json)

structure Primary where
  columns : List Name
  deferrable : Option Bool

/-- Only bare column references common to every grouping set count here.
A missing key column rules out a dependency regardless of deferrability. -/
def Primary.dependency (p : Primary) (keys : List Name) : Option Bool :=
  if p.columns.isEmpty || !p.columns.all keys.contains then some false
  else p.deferrable.map (!·)

theorem Primary.dependency_iff (p : Primary) (keys : List Name) :
    p.dependency keys = some true ↔
      p.columns ≠ [] ∧ (∀ n ∈ p.columns, n ∈ keys) ∧ p.deferrable = some false := by
  unfold dependency
  split
  · simp_all
    grind
  · cases h : p.deferrable with
    | none => simp
    | some b => cases b <;> simp_all

theorem Primary.unknown_iff (p : Primary) (keys : List Name) :
    p.dependency keys = none ↔
      p.columns ≠ [] ∧ (∀ n ∈ p.columns, n ∈ keys) ∧ p.deferrable = none := by
  unfold dependency
  split
  · simp_all
    grind
  · simp_all

private structure Cursor where
  inString : Bool := false
  escaped : Bool := false
  members : Nat := 0

/-- Json.parse retains the last occurrence of an object key. In a
well-formed document every object member has one colon outside strings,
so a duplicated member reduces the count during reserialization. -/
private def memberCount (s : String) : Nat :=
  let step := fun (c : Cursor) (ch : Char) =>
    if c.escaped then {c with escaped := false}
    else if c.inString && ch == '\\' then {c with escaped := true}
    else if ch == '"' then {c with inString := !c.inString}
    else if !c.inString && ch == ':' then {c with members := c.members + 1}
    else c
  (s.foldl step {}).members

private def primary? (table : CatalogTable) (raw : Json) : Option Primary := do
  let fields ← raw.getObj?.toOption
  guard (fields.toList.all fun (n,_) =>
    !n.startsWith "primaryKey" || ["primaryKey","primaryKeyDeferrable"].contains n)
  let key := table.primaryKey
  guard (decide key.Nodup && key.all fun n => table.columns.any (·.name == n))
  match (raw.getObjVal? "primaryKeyDeferrable").toOption with
  | none => return ⟨key,none⟩
  | some flag =>
    guard (!key.isEmpty && key.all fun n => table.columns.any fun c =>
      c.name == n && c.nullable == some false)
    return ⟨key,some (← flag.getBool?.toOption)⟩

/-- Match by the actual table reference, never by the alias or an
unqualified basename alone. The catalog supplied by the grouping
certificate comes from this exact schema in the same array order. -/
def resolve? (schema : String) (catalog : Catalog) (source : Advanced.From) : Option Primary := do
  let .table name _ [] ns := source | none
  let doc ← (Json.parse schema).toOption
  let rows ← (doc.getObjVal? "tables" >>= (·.getArr?)).toOption
  guard (rows.size == catalog.length && memberCount schema == memberCount doc.compress)
  let [(table,raw)] := (catalog.zip rows.toList).filter (fun (t,_) => t.matchesReference name ns)
    | none
  primary? table raw

def dependency? (schema : String) (catalog : Catalog) (source : Advanced.From)
    (keys : List Name) : Option Bool :=
  (resolve? schema catalog source).bind (·.dependency keys)

theorem dependency_iff (schema : String) (catalog : Catalog) (source : Advanced.From)
    (keys : List Name) :
    dependency? schema catalog source keys = some true ↔
      ∃ p, resolve? schema catalog source = some p ∧ p.columns ≠ [] ∧
        (∀ n ∈ p.columns, n ∈ keys) ∧ p.deferrable = some false := by
  simp [dependency?, Option.bind_eq_some_iff, Primary.dependency_iff]

end SQLean.VisibleScalar.KeyMetadata
