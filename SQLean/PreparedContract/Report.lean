import SQLean.PreparedContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Lean.Data.Json

namespace SQLean.PreparedContract
open Advanced SelectContract
open Lean (Json toJson)

private def entryJson (column : OutputColumn → Json) (source : String) (entry : Entry) : Json :=
  Json.mkObj [("sql", toJson source), ("parameterTypes", toJson (entry.definition.types.map DataType.toSql)),
    ("outputColumns", toJson (entry.output.map column)),
    ("outputCollations", toJson (entry.output.map (fun c => c.collation.map CollationId.label)))]

structure Snapshot where
  registry : Registry := []
  sources : List (Name × String) := []
  deriving Inhabited

private def badSnapshot (msg : String) := invalid "prepared_registry" msg

/-- The first explicit cast fixes the next and only missing parameter.
Further casts of that same int4 parameter in later targets are ordinary
explicit coercions. The extended declaration is checked as a whole. -/
def inferNext? (d : PreparedQuery) : Option DataType := do
  guard (d.writtenTypes.isEmpty && d.types.length < 65535)
  let .query ⟨.select ⟨(.expression (.cast (.parameter (.numbered n)) t) _ :: rest),none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := d.body | none
  guard (n == d.types.length + 1 && t.modifiers.isEmpty &&
    [.int,.bigInt,.bool,.text].contains t.name)
  guard (rest.isEmpty || (t.name == .int && rest.all (fun
    | .expression (.cast (.parameter (.numbered i)) ⟨ty,[]⟩) _ =>
      i == n && [TypeName.int,.text].contains ty
    | _ => false)))
  return t

/-- A single explicit cast at a later slot leaves the intervening
positions without any evidence for a type. This is the 42P18 check
after successful type resolution of the referenced position. -/
structure Gap (d : PreparedQuery) where
  used : Nat
  type : DataType
  alias : Option Name
  plain : d.types = [] ∧ d.writtenTypes = []
  validName : nameSupported d.name = true
  skipped : 1 < used ∧ used ≤ 128
  supported : type = ⟨.int,[]⟩
  shape : d.body = .query {body := .select {items :=
    [.expression (.cast (.parameter (.numbered used)) type) alias]}}

def gap? (d : PreparedQuery) : Option (Gap d) := do
  if plain : d.types = [] ∧ d.writtenTypes = [] then
    if valid : nameSupported d.name = true then
      match shape : d.body with
      | .query ⟨.select ⟨[.expression (.cast (.parameter (.numbered n)) ⟨.int,[]⟩) a],
          none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
        if skipped : 1 < n ∧ n ≤ 128 then return ⟨n,_,a,plain,valid,skipped,rfl,shape⟩
        none
      | _ => none
  none

def extend (d : PreparedQuery) (t : DataType) := {d with types := d.types ++ [t]}

structure Inferred (p : Profile) (catalog : Catalog) (d : PreparedQuery) where
  type : DataType
  position : inferNext? d = some type
  checked : Certificate p catalog [] (.prepare (extend d type))

def infer? (p : Profile) (catalog : Catalog) (d : PreparedQuery) (fuel : Nat) :
    Option (Inferred p catalog d) := do
  match eq : inferNext? d with
  | none => none
  | some t => return ⟨t,eq,← (check p catalog [] (.prepare (extend d t)) fuel).toOption⟩

/- A bare parameter in a column equality is resolved by operator lookup,
while a direct SET value is coerced by assignment. For these stock types
the two paths use the same OID except for varchar, whose equality operator
takes text. Typmods do not belong in the prepared input signature. -/
namespace ColumnInputs

abbrev Binding := Nat × DataType

private def binding? (table : CatalogTable) (assigned : Bool) (column : Name)
    (index : Nat) : Option Binding := do
  let [c] := table.columns.filter (·.name == column) | none
  let t := (← concreteType c.type).unmodified
  match t with
  | .smallInt | .int32 | .int64 | .numeric _ | .real | .doublePrecision
  | .bool | .text | .name | .date => return (index,t.dataType)
  | .varchar _ => return (index,if assigned then t.dataType else ScalarType.text.dataType)
  | _ => none

private def condition? (t : CatalogTable) : Advanced.Expr → Option (List Binding)
  | .binary .and a b => do return (← condition? t a) ++ (← condition? t b)
  | .binary .eq (.column none c none) (.parameter (.numbered i))
  | .binary .eq (.parameter (.numbered i)) (.column none c none) => do
      return [← binding? t false c i]
  | _ => none

private def target? (catalog : Catalog) (name : Name) (schema : Option Name) :
    Option CatalogTable := do
  let [t] := catalog.filter (·.matchesReference name schema) | none
  return t

private def mutationTarget? (catalog : Catalog) (target : MutationRelation) :
    Option CatalogTable := do
  guard target.alias.isNone
  let (n,s) ← MutationTreeContract.relationName target.path
  target? catalog n s

/-- Every expression position must be accounted for before inferring the
signature. A parameter inside an arbitrary target, subquery, FROM item
or RETURNING list could have been resolved in a different context. -/
def collect? (catalog : Catalog) : PreparedBody → Option (List Binding)
  | .query ⟨.select ⟨items,some (.table n none [] s),some e,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => do
    guard (items.all fun | .all .. | .expression (.column ..) _ => true | _ => false)
    condition? (← target? catalog n s) e
  | .mutation (.update target sets none pred []) => do
    let t ← mutationTarget? catalog target
    let filters ← match pred with
      | none => some []
      | some (.predicate e) => condition? t e
      | _ => none
    let values ← sets.mapM fun
      | .single ⟨c,[]⟩ (.parameter (.numbered i)) => binding? t true c i
      | _ => none
    return filters ++ values
  | .mutation (.delete target none (some (.predicate e)) []) => do
    condition? (← mutationTarget? catalog target) e
  | _ => none

private def distinct {α : Type} [DecidableEq α] (xs : List α) := xs.eraseDups

private theorem mem_distinct {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ distinct xs ↔ x ∈ xs := List.mem_eraseDups

/-- Equal uses of a slot agree by construction. Two different types for
one slot produce two entries, which cannot satisfy the position proof. -/
def ordered (uses : List Binding) : List Binding :=
  (distinct uses).mergeSort (fun a b => decide (a.1 ≤ b.1))

structure Signature (catalog : Catalog) (d : PreparedQuery) where
  omitted : d.types = [] ∧ d.writtenTypes = []
  uses : List Binding
  collected : collect? catalog d.body = some uses
  size : 0 < (ordered uses).length ∧ (ordered uses).length ≤ 65535
  slots : (ordered uses).map Prod.fst = List.range' 1 (ordered uses).length

def Signature.types (s : Signature catalog d) := (ordered s.uses).map Prod.snd

theorem Signature.positions (s : Signature catalog d) :
    (ordered s.uses).map Prod.fst = List.range' 1 s.types.length := by
  simpa [Signature.types] using s.slots

private theorem zip_columns (xs : List Binding) :
    (xs.map Prod.snd).zip (xs.map Prod.fst) = xs.map Prod.swap := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih, Prod.swap]

/-- Each inferred input has a use, and every use gets precisely its
column-derived OID at the corresponding one-based parameter number. -/
theorem Signature.binding_iff (s : Signature catalog d) (n : Nat) (t : DataType) :
    (n,t) ∈ s.uses ↔ 1 ≤ n ∧ s.types[n-1]? = some t := by
  rw [← List.mk_mem_zipIdx_iff_le_and_getElem?_sub, List.zipIdx_eq_zip_range', ← s.positions]
  change _ ↔ _ ∈ ((ordered s.uses).map Prod.snd).zip _
  rw [zip_columns]
  simp [ordered, mem_distinct, List.mem_map, Prod.swap]
  exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩, fun ⟨_,_,h,rfl,rfl⟩ => h⟩

def infer? (catalog : Catalog) (d : PreparedQuery) : Option (Signature catalog d) := do
  if omitted : d.types = [] ∧ d.writtenTypes = [] then
    match eq : collect? catalog d.body with
    | some uses =>
      let entries := ordered uses
      if size : 0 < entries.length ∧ entries.length ≤ 65535 then
        if slots : entries.map Prod.fst = List.range' 1 entries.length then
          return ⟨omitted,uses,eq,size,slots⟩
      none
    | none => none
  else none

end ColumnInputs

/-- The original command and catalog index the elaboration. Each implicit
input follows either from a written cast or from the bound column uses. -/
inductive Elaboration (catalog : Catalog) : PreparedCommand → PreparedCommand → Prop where
  | written : Elaboration catalog cmd cmd
  | inferred (position : inferNext? d = some t) :
      Elaboration catalog (.prepare d) (.prepare (extend d t))
  | columns (signature : ColumnInputs.Signature catalog d) :
      Elaboration catalog (.prepare d) (.prepare {d with types := signature.types})

structure SessionCertificate (p : Profile) (catalog : Catalog) (before : Registry)
    (cmd : PreparedCommand) where
  resolved : PreparedCommand
  elaboration : Elaboration catalog cmd resolved
  checked : Certificate p catalog before resolved

def checkSession (p : Profile) (catalog : Catalog) (before : Registry)
    (cmd : PreparedCommand) (inferInputs : Bool) (fuel : Nat) (stockAggregates : Bool := false) :
    Except Failure (SessionCertificate p catalog before cmd) := do
  if fuel = 0 then throw exhausted
  match form : cmd with
  | .prepare d =>
    if let some sig := ColumnInputs.infer? catalog d then
      let cert ← check p catalog before (.prepare {d with types := sig.types}) fuel stockAggregates
      return ⟨_,form.symm ▸ Elaboration.columns sig,cert⟩
    if inferInputs then
      match position : inferNext? d with
      | some t =>
        let cert ← check p catalog before (.prepare (extend d t)) fuel stockAggregates
        return ⟨_,form.symm ▸ Elaboration.inferred position,cert⟩
      | none =>
        if (gap? d).isSome then
          let _ ← checkEnvironment p catalog []
          -- Validate supplied entries and their uniqueness before relying on them.
          let _ ← checkRegistry p catalog before fuel stockAggregates
          throw (invalid "postgresql.42P18" "Could not determine data type of skipped parameter")
  | _ => pure ()
  return ⟨cmd,.written,← check p catalog before cmd fuel stockAggregates⟩

/-- Keep the exact SQL that created each entry. Re-parse it and verify its
parameter types and result descriptor before trusting any serialized metadata. -/
def decode (profile : Profile) (catalog : Catalog) (source : String) (fuel : Nat)
    (column : OutputColumn → Json) (stockAggregates : Bool := false) : Except Failure Snapshot := do
  let doc ← (Json.parse source).mapError badSnapshot
  let obj ← doc.getObj?.mapError badSnapshot
  unless obj.size == 1 do throw (badSnapshot "Expected an object with a statements array")
  let entries ← ((doc.getObjVal? "statements").bind Json.getArr?).mapError badSnapshot
  if entries.size > fuel then throw exhausted
  let mut reg := #[]
  let mut sources := #[]
  for item in entries do
    let sql ← ((item.getObjVal? "sql").bind Json.getStr?).mapError badSnapshot
    let .prepared (.prepare d) ← (Advanced.parse sql).mapError (badSnapshot ∘ toString)
      | throw (badSnapshot "Registry SQL must be a PREPARE definition")
    -- Derive the signature again from the SQL and current catalog.
    -- Neither the saved input types nor its descriptor are trusted.
    let d := match ColumnInputs.infer? catalog d with
      | some sig => {d with types := sig.types}
      | none => match inferNext? d with
        | some t => extend d t
        | none => d
    let out ← checkStoredDefinition profile catalog d fuel stockAggregates
    let entry : Entry := ⟨d, out.val⟩
    unless item == entryJson column sql entry do
      throw (badSnapshot s!"Saved parameter signature or result descriptor differs for '{d.name}'")
    reg := reg.push entry
    sources := sources.push (d.name, sql)
  return ⟨reg.toList, sources.toList⟩

def encode (reg : Registry) (sources : List (Name × String)) (column : OutputColumn → Json) :
    Except Failure Json := do
  let entries ← reg.mapM fun e => do
    let some (_, sql) := sources.find? (fun p => p.1 == e.definition.name)
      | throw (badSnapshot s!"Missing source for '{e.definition.name}'")
    pure (entryJson column sql e)
  return Json.mkObj [("statements", toJson entries)]

end SQLean.PreparedContract
