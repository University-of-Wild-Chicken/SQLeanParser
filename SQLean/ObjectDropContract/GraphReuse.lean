import SQLean.ObjectDropContract.Lookup

/-! Both dedicated DROP inputs can represent the common deletion graph.
Use only explicitly closed object keys. The legacy routine-only convention
of complete routine visibility gives no evidence about other catalogs. -/
namespace SQLean.ObjectDropContract.GraphReuse
open Advanced

abbrev Graph := RoutineDropContract.State

private def single (source key : String) : Bool := Id.run do
  let some doc := (Lean.Json.parse source).toOption | return false
  let some fields := doc.getObj?.toOption | return false
  return fields.contains key && (doc.getObjVal? "tables").toOption == some (.arr #[]) &&
    fields.toList.all fun (k,v) =>
      k == key || k == "tables" || (k == "rawModeVariables" && v == Lean.Json.arr #[])

/-- The other command family may consult schema privileges, members
and overloaded signatures. Refuse ambiguous temporary namespace aliases. -/
def ready (g : Graph) : Bool :=
  let o := g.names.owners
  g.temporarySchema.isNone && o.closedNames?.isSome && Lookup.authority o &&
    o.searchPath.contains "pg_catalog" && o.searchPath.all (fun n =>
      n != "pg_temp" && !n.startsWith "pg_temp_" && !n.startsWith "pg_toast_temp_")

structure ForObjects (g : Graph) (c : ObjectRemoval) where
  keys : List (String × Name)
  closed : g.names.owners.closedNames? = some keys
  complete : ready g = true
  ordinary : concurrent? c = none
  other : needsEncoding g c = false
  valid : legal {graph := g, closedNames := keys} = true

def ForObjects.input (x : ForObjects g c) : State := {graph := g, closedNames := x.keys}

def fromRoutine? (g : Graph) (c : ObjectRemoval) : Option (ForObjects g c) := do
  let ⟨keys,registered⟩ ← g.names.owners.closedNames?.attach
  if h : ready g = true ∧ concurrent? c = none ∧ needsEncoding g c = false ∧
      legal {graph := g, closedNames := keys} = true then
    return ⟨keys,registered,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  none

/-- The same keys and dependency graph suffice for the entire projected
transition. Any values of the missing transaction and encoding fields
give the same first refusal, targets, deletions and surviving graph. -/
theorem ForObjects.agrees (x : ForObjects g c) (s : State) (graph : s.graph = g)
    (keys : s.closedNames = x.keys) :
    transition x.input c = (transition s c).map graphOutput := by
  have h : x.input = graphOnly s := by simp [input,graphOnly,graph,keys]
  rw [h]
  exact graphOnly_transition s c x.ordinary (graphOnly_names s c (graph.symm ▸ x.other))

theorem ForObjects.excludes (x : ForObjects g c) (s : State) (graph : s.graph = g)
    (keys : s.closedNames = x.keys) (bad : transition x.input c = .error (.sql code)) :
    ¬ Nonempty (Certificate (some s) c) := by
  rw [x.agrees s graph keys] at bad
  cases step : transition s c with
  | error => exact noCertificate step
  | ok => rw [step] at bad; contradiction

/-- Never carry a legacy implicit closure across input formats. Require
the explicit outer and nested key lists to close exactly the same names. -/
structure ForRoutines (s : State) : Prop where
  valid : legal s = true
  complete : ready s.graph = true
  closed : s.graph.names.owners.closedNames?.any (fun keys => keys.all s.closedNames.contains) = true

def fromObject? (s : State) : Option (PLift (ForRoutines s)) :=
  if h : legal s = true ∧ ready s.graph = true ∧
      s.graph.names.owners.closedNames?.any (fun keys => keys.all s.closedNames.contains) = true
  then some ⟨h.1,h.2.1,h.2.2⟩ else none

theorem ForRoutines.keys {keys : List (String × Name)} (h : ForRoutines s)
    (registered : s.graph.names.owners.closedNames? = some keys) :
    ∀ k, k ∈ s.closedNames ↔ k ∈ keys := by
  have ok := h.valid
  have covered := h.closed
  simp only [legal,Bool.and_eq_true,registered,Option.all_some] at ok
  simp only [registered,Option.any_some] at covered
  have left := ok.1.1.1.1.1.2
  intro k
  exact ⟨fun mem => List.contains_iff_mem.mp (List.all_eq_true.mp left _ mem),
         fun mem => List.contains_iff_mem.mp (List.all_eq_true.mp covered _ mem)⟩

def objects (source : String) (c : ObjectRemoval) : Except String (Option State) := do
  let existing ← decode source
  if existing.isSome || !single source "routineDropState" then return existing
  let .ok (some g) := RoutineDropContract.decode source | return none
  return (fromRoutine? g c).map ForObjects.input

def routines (source : String) : Except String (Option Graph) := do
  let existing ← decodeRoutine source
  if existing.isSome || !single source "objectDropState" then return existing
  let .ok (some s) := decode source | return none
  let some _ := fromObject? s | return none
  return some s.graph

end SQLean.ObjectDropContract.GraphReuse
