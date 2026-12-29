import SQLean.DestinationPrerequisites
import SQLean.CopyContract.TargetLookup
import SQLean.ExplainContract.CommandSpec

/-! A compact inventory can rule out analysis of a query source, even
for a guarded creation or WITH NO DATA. REFRESH instead needs an existing
store. EXPLAIN REFRESH is deliberately separate because it does not open
the target. -/
namespace SQLean.DestinationSources
open Advanced SelectContract DestinationPrerequisites
open CopyContract.Required (Binds Read)
open CopyContract.TargetLookup (Covers Missing noBinding)
open Lean (Json toJson)

private theorem noSelect (m : Missing source (Read q))
    (covered : Covers m.lookup.tables ts m.schema) (valid : SelectValid p ts ps q out) : False := by
  cases valid with
  | certified _ _ _ step => exact noBinding m.lookup covered (m.requires ts (.query step))

open MaterializationContract in
private theorem binding {s : State} (hit : existing s ns n = some r) : Binds n ns (catalog s) := by
  unfold existing at hit
  cases h : ns <|> visible s n with
  | none => rw [h] at hit; contradiction
  | some k =>
    rw [h] at hit
    change lookup s ⟨k,n⟩ = some r at hit
    unfold lookup at hit
    have member := List.mem_of_find?_eq_some hit
    have found := List.find?_some hit
    change (r.id.schema == k && r.id.name == n) = true at found
    simp only [Bool.and_eq_true,beq_iff_eq] at found
    refine ⟨_,List.mem_map_of_mem member,?_⟩
    cases ns with
    | none =>
      change visible s n = some k at h
      simp [CatalogTable.matchesReference,found.1,found.2,h]
    | some a =>
      change some a = some k at h
      simp [CatalogTable.matchesReference,found.1,found.2,Option.some.inj h]

open MaterializationContract in
theorem noRefresh (lookup : ClosedAlter.Lookup source n)
    (covered : Covers lookup.tables (catalog s) ns)
    (valid : Valid p s (.refresh concurrently ns n data) after) : False := by
  cases valid with
  | refresh _ found => exact noBinding lookup covered (binding found)

open MaterializationContract in
theorem noCreate (m : Missing source (Read q))
    (covered : Covers m.lookup.tables (catalog s) m.schema)
    (valid : Valid p s (.create mv guarded ns n aliases q data) after) : False := by
  cases valid with
  | create _ _ typed | present _ _ typed => exact noSelect m covered typed

/-- Cover the relevant projection of every materialization state that
could complete the partial catalog. A missing table in a different
namespace is never used to exclude a visible table with the same name. -/
def Complete (ts : Catalog) (ns : Option Name) (st : Option MaterializationContract.State) :=
  ∀ s, st = some s → Covers ts (MaterializationContract.catalog s) ns

def Excluded (ts : Catalog) (ns : Option Name) (mode : QueryMaterialization.Mode) :
    Request → Prop
  | .materialization cmd =>
    (∀ p st, Complete ts ns st → ¬ Nonempty (MaterializationContract.Certificate p st cmd)) ∧
    (∀ i opts, QueryMaterialization.explainMode opts = mode →
      Complete ts ns i.materialization →
      ¬ Nonempty (ExplainContract.CommandCertificate i opts (.materialization cmd)))
  | .query cmd =>
    ∀ p st site, Complete ts ns st → ¬ Nonempty (QueryMaterialization.Certificate p st site cmd mode)
  | .into t q =>
    mode ≠ .create ∧ ∀ p st site, Complete ts ns st →
      ¬ Nonempty (QueryMaterialization.Certificate p st site (QueryMaterialization.selectCommand t q) mode)
  | .execute _ => False

theorem excludesCreate (m : Missing source (Read q)) :
    Excluded m.lookup.tables m.schema mode
      (.materialization (.create mv guarded ns n aliases q data)) := by
  constructor
  · rintro p st complete ⟨c⟩
    exact noCreate m (complete _ c.supplied) c.transition
  · rintro i opts _ complete ⟨⟨_,_,child⟩⟩
    cases child with
    | planCreate _ registered _ _ _ _ _ typed => exact noSelect m (complete _ registered) typed
    | runCreate _ _ cert => exact noCreate m (complete _ cert.supplied) cert.transition

theorem excludesRefresh (lookup : ClosedAlter.Lookup source n) :
    Excluded lookup.tables ns .create (.materialization (.refresh concurrently ns n data)) := by
  constructor
  · rintro p st complete ⟨c⟩
    exact noRefresh lookup (complete _ c.supplied) c.transition
  · intro i opts mode
    unfold QueryMaterialization.explainMode at mode
    split at mode <;> contradiction

theorem excludesQuery {cmd : QueryInto} (m : Missing source (Read cmd.query)) :
    Excluded m.lookup.tables m.schema mode (.query cmd) := by
  rintro p st site complete ⟨c⟩
  exact noSelect m (complete _ c.supplied) c.typed

structure Refutation (r : Report source stmt) where
  name : Name
  schema : Option Name
  lookup : ClosedAlter.Lookup source name
  excludes : Excluded lookup.tables schema r.plan.mode r.plan.request

/-- The diagnostic evidence is indexed by the parsed statement. These
eliminators recover exclusion of the corresponding public certificate,
without rechecking the source or fixing privileges and storage details. -/
theorem Refutation.materialization {r : Report source (.materialization cmd)}
    (e : Refutation r) (complete : Complete e.lookup.tables e.schema st) :
    ¬ Nonempty (MaterializationContract.Certificate p st cmd) := by
  have h := e.excludes
  rw [← Option.some.inj r.bound] at h
  exact h.1 p st complete

theorem Refutation.physical {r : Report source (.queryInto cmd)}
    (e : Refutation r) (complete : Complete e.lookup.tables e.schema st) :
    ¬ Nonempty (QueryMaterialization.Certificate p st site cmd .create) := by
  have h := e.excludes
  rw [← Option.some.inj r.bound] at h
  exact h p st site complete

theorem Refutation.explanation {r : Report source (.explainCommand opts child)}
    (e : Refutation r) (complete : Complete e.lookup.tables e.schema i.materialization) :
    ¬ Nonempty (ExplainContract.CommandCertificate i opts child) := by
  have h := e.excludes
  have bound := r.bound
  cases child <;> simp only [identify?,Option.some.injEq,reduceCtorEq] at bound <;>
    first | contradiction | rw [← bound] at h
  case materialization => exact h.2 i opts rfl complete
  case executeInto => exact False.elim h
  case queryInto =>
    rintro ⟨⟨_,_,child⟩⟩
    cases child with
    | queryInto _ cert => exact h _ _ _ complete ⟨cert⟩
  case selectInto =>
    rintro ⟨⟨_,_,child⟩⟩
    cases child with
    | selectInto _ cert => exact h.2 _ _ _ complete ⟨cert⟩

def exclude? (r : Report source stmt) (fuel : Nat) : Option (Refutation r) := do
  match h : r.plan.request with
  | .materialization (.create mv g ns n cols q data) =>
    let m ← CopyContract.TargetLookup.read? source fuel q
    return ⟨m.name,m.schema,m.lookup,by rw [h]; exact excludesCreate m⟩
  | .materialization (.refresh concurrent ns n data) =>
    if mode : r.plan.mode = .create then
      let l ← ClosedAlter.lookup? source ns n
      return ⟨n,ns,l,by rw [h,mode]; exact excludesRefresh l⟩
    none
  | .query cmd =>
    let m ← CopyContract.TargetLookup.read? source fuel cmd.query
    return ⟨m.name,m.schema,m.lookup,by rw [h]; exact excludesQuery m⟩
  | .into t q =>
    if mode : r.plan.mode ≠ .create then
      let m ← CopyContract.TargetLookup.read? source fuel q
      return ⟨m.name,m.schema,m.lookup,by
        rw [h]
        exact ⟨mode,excludesQuery (cmd := QueryMaterialization.selectCommand t q) m⟩⟩
    none
  | .execute _ => none

def conditions := [
  "The supplied tables, named key indexes and stock PostgreSQL 16.15 relations cover every relation in the searched namespace, including temporary objects, materialized views, partitions and foreign tables.",
  "Name resolution is stable during analysis. A missing source or refresh target precludes success. Permissions, schemas and earlier analysis failures can change the first SQLSTATE."]

def Refutation.json (r : Report source stmt) (refutation : Refutation r) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson "invalid"),("resolution",toJson "closed-relations"),
    ("missingRelation",toJson (refutation.schema.toList ++ [refutation.name])),
    ("obstruction",toJson "destination.missing_relation"),("obligations",Json.arr #[]),
    ("conditions",toJson conditions)]
  fields.foldl (fun o pair => o.setObjVal! pair.1 pair.2) r.json

end SQLean.DestinationSources
