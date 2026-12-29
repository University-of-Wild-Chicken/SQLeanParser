import SQLean.RoutineContract.SQLSignature
import SQLean.NominalContract.CastLookup

/-! A function signature needs every type that appears in it, including
OUT and RETURNS TABLE columns. A closed type namespace can exclude a
binding even when the first unresolved type remains open. -/
namespace SQLean.RoutineContract.SQLSignature.Inventory
open Advanced LanguageRoutineContract NominalContract.RequiredTypes
open Lean (Json toJson)

structure Compatible (snapshot : NominalContract.Snapshot) (tables : Catalog) (s : State) : Prop where
  search : s.searchPath = snapshot.searchPath
  closed : s.closedTypes = true
  names : Covers (fun id => ∃ t ∈ s.types, t.schema = id.schema ∧ t.name = id.name)
    snapshot NominalContract.CastLookup.stock tables

structure Missing (snapshot : NominalContract.Snapshot) (tables : Catalog) (k : Slot) : Prop where
  valid : ConversionContract.nameOk k.ref.name = true
  visible : k.ref.schema.all snapshot.searchPath.contains = true
  absent : Absent snapshot NominalContract.CastLookup.stock tables k.ref.schema k.ref.name

theorem Missing.failed (gap : Missing snapshot tables k) (facts : Compatible snapshot tables s) :
    typeOid s k.ref.written = .error (.sql "42704") := by
  refine typeOid_absent (ns := k.ref.schema) (n := k.ref.name) ?_ (facts.search.symm ▸ gap.visible)
    facts.closed gap.valid ?_
  · unfold Reference.written; split <;> rfl
  · rw [facts.search]
    have missing : ∀ ns ∈ path snapshot k.ref.schema, s.types.find?
        (fun ty => ty.schema == ns && ty.name == k.ref.name) = none := by
      intro ns visible
      have clear := of_decide_eq_true (List.all_eq_true.mp gap.absent.2.2 ns visible)
      apply List.find?_eq_none.mpr
      intro ty member
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨schema,name⟩
      rcases facts.names ⟨ns,k.ref.name⟩ ⟨ty,member,schema,name⟩ clear.1 with h | h | h | h | h
      · exact gap.absent.1 h
      · exact clear.2.1 h
      · exact clear.2.2.1 h
      · exact clear.2.2.2 h
      · exact gap.absent.2.1 h
    generalize pathEq : path snapshot k.ref.schema = xs at missing
    change (path snapshot k.ref.schema).findSome? _ = none
    rw [pathEq]
    clear pathEq
    induction xs with
    | nil => rfl
    | cons n ns ih =>
      rw [List.findSome?,missing n (List.mem_cons_self ..)]
      exact ih fun _ h => missing _ (List.mem_cons_of_mem _ h)

structure Refusal (env source : String) (r : Routine) where
  snapshot : NominalContract.Snapshot
  tables : Catalog
  decoded : NominalContract.decode? env = .ok (some snapshot)
  environment : NominalContract.WellFormed snapshot
  catalog : Advanced.decodeCatalogJson env = .ok tables
  request : Request source r
  slot : Slot
  selected : slot ∈ request.first :: request.rest
  gap : Missing snapshot tables slot

theorem Refusal.excludes (denied : Refusal env source r)
    (facts : Compatible denied.snapshot denied.tables s) : ¬ Nonempty (Binding denied.request s) := by
  rintro ⟨bound⟩
  have found := bound.lookedUp denied.slot denied.selected
  rw [denied.gap.failed facts] at found
  contradiction

private def locate (snapshot : NominalContract.Snapshot) (tables : Catalog) :
    (slots : List Slot) → Option {k : Slot // k ∈ slots ∧ Missing snapshot tables k}
  | [] => none
  | k :: rest => do
    if ok : ConversionContract.nameOk k.ref.name = true ∧
        k.ref.schema.all snapshot.searchPath.contains = true ∧
        Absent snapshot NominalContract.CastLookup.stock tables k.ref.schema k.ref.name then
      return ⟨k,List.mem_cons_self ..,ok.1,ok.2.1,ok.2.2⟩
    let ⟨item,mem,gap⟩ ← locate snapshot tables rest
    return ⟨item,List.mem_cons_of_mem _ mem,gap⟩

def check? (env source : String) (r : Routine) : Option (Refusal env source r) := do
  let fields ← (Json.parse env >>= Json.getObj?).toOption
  guard (fields.contains "tables" && fields.contains "typeCatalog" &&
    fields.toList.all (fun f => ["tables","typeCatalog","rawModeVariables"].contains f.1) &&
    (fields.get? "rawModeVariables").all (· == Json.arr #[]))
  match decoded : NominalContract.decode? env, catalog : Advanced.decodeCatalogJson env with
  | .ok (some s), .ok ts =>
    if wf : NominalContract.WellFormed s then
      let req ← certifyHeader? source r
      let ⟨slot,mem,gap⟩ ← locate s ts (req.first :: req.rest)
      return ⟨s,ts,decoded,wf,catalog,req,slot,mem,gap⟩
    else none
  | _,_ => none

def Refusal.report (proof : Refusal env source r) : Json :=
  Json.mkObj [("missingType",proof.slot.report),
    ("closedPath",toJson (path proof.snapshot proof.slot.ref.schema))]

def conditions := [
  "typeCatalog gives the effective type search path. Each consulted closed namespace includes every base type, including table row types, stock names and supplied identities.",
  "At least one required signature type cannot bind. Other creation rules may fail first. No invocation or body result follows from this exclusion."]

def diagnostic : SelectContract.Diagnostic :=
  ⟨"routine.missing_signature_type","A required routine signature type is absent in every searched namespace"⟩

end SQLean.RoutineContract.SQLSignature.Inventory
