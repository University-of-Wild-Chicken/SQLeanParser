import SQLean.SelectContract.SearchProjection

/-! A compact table list alone does not settle whether a dictionary or
configuration exists. Construct an admissible binding for the required
names, and transport the SELECT judgment to any inventory resolving them.
The order in the application is preserved, including repeated lookups. -/
namespace SQLean.SelectContract.SearchProjection
open Advanced
open Lean (Json toJson)

def Plan.names (p : Plan q) (dictionary : Bool) : List Name :=
  (p.keys.filterMap fun k =>
    if k.dictionary == dictionary && !(SearchObject.stockNames dictionary).contains k.raw.toLower
    then some k.raw.toLower else none).eraseDups

def Plan.witness (p : Plan q) : TextSearchContract.State :=
  { database := "postgres", namespaces := ["public"], searchPath := ["public"]
    dictionaries := (p.names true).map fun n => ⟨("public",n),true,.simple,[]⟩
    configurations := (p.names false).map fun n => ⟨("public",n),true,[],[]⟩
    stopLists := [], synonymFiles := [] }

structure Binding (p : Plan q) : Prop where
  wellFormed : TextSearchContract.legal p.witness = true
  resolved : Analyzed p.witness q p.column

def Plan.binding? (p : Plan q) : Option (PLift (Binding p)) :=
  if h : TextSearchContract.legal p.witness = true ∧ p.keys.all (Key.present p.witness) = true then
    some ⟨⟨h.1,p.prepared.analysis_iff.mpr ⟨h.2,rfl⟩⟩⟩
  else none

/-- A completion can use other namespaces, templates and token mappings.
Only resolution of the actual inputs affects the type of this projection. -/
theorem Binding.transfer {p : Plan q} (c : Binding p)
    (agree : ∀ k ∈ p.keys, k.present p.witness = true → k.present s = true) :
    Analyzed s q col ↔ p.column = col := by
  have all := (p.prepared.analysis_iff.mp c.resolved).1
  rw [p.prepared.analysis_iff]
  exact and_iff_right (List.all_eq_true.mpr fun k mem => agree k mem (List.all_eq_true.mp all k mem))

theorem Binding.necessary {p : Plan q} (_ : Binding p)
    (used : k ∈ p.keys) (valid : Analyzed s q col) : k.Bound s :=
  (k.present_iff s).mp (List.all_eq_true.mp (p.prepared.analysis_iff.mp valid).1 k used)

def bindingConditions := conditions ++ [
  "Require every listed dictionary and configuration on the effective search path. The example inventory binds non-stock names in public. Other visible objects of the same kind and name suffice."]

def Plan.inventoryJson (p : Plan q) : Json :=
  let entry := fun (name : Name) => [("id",toJson ["public",name]),("owned",toJson true)]
  Json.mkObj [("database","postgres"),("namespaces",toJson ["public"]),("searchPath",toJson ["public"]),
    ("dictionaries",toJson ((p.names true).map fun n =>
      Json.mkObj (entry n ++ [("template",toJson "simple"),("options",Json.arr #[])]))),
    ("configurations",toJson ((p.names false).map fun n =>
      Json.mkObj (entry n ++ [("tokens",Json.arr #[]),("mappings",Json.arr #[])]))),
    ("stopLists",Json.arr #[]),("synonymFiles",Json.arr #[])]

end SQLean.SelectContract.SearchProjection
