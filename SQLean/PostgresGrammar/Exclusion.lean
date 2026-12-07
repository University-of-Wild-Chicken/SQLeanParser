import SQLean.PostgresGrammar.Spec

/-! A checked negative witness for a complete token sequence. The chart can
overapproximate the grammar: closure under every production suffices. Neither
its construction nor the proof uses a Bison state, lookahead action or goto. -/
namespace SQLean.PostgresGrammar.Exclusion
open SQLean.PostgresGrammar

abbrev Chart := Std.HashSet (Nat × Nat × Nat)

def suffixes : List Token → List (List Token)
  | [] => [[]]
  | t :: ts => (t :: ts) :: suffixes ts

private theorem suffix_mem (pre rest : List Token) : rest ∈ suffixes (pre ++ rest) := by
  induction pre with
  | nil => cases rest <;> simp [suffixes]
  | cons x xs ih => exact List.mem_cons_of_mem _ ih

private def advance (points : List (List Token)) (chart : Chart) : Symbol → List Token → List (List Token)
  | .nonterminal n, xs => points.filter (fun ys => chart.contains (n, xs.length, ys.length))
  | .terminal k, t :: ts => if t.kind == k then [ts] else []
  | .terminal _, [] => []

private def walk (u : List (List Token)) (c : Chart) : List Symbol → List Token → List (List Token)
  | [], xs => [xs]
  | s :: ss, xs => (advance u c s xs).flatMap (walk u c ss)

def closed (g : Grammar) (input : List Token) (c : Chart) : Bool :=
  let u := suffixes input
  g.productions.toList.all fun prod => u.all fun xs =>
    (walk u c prod.rhs xs).all fun ys => (advance u c (.nonterminal prod.lhs) xs).any (fun endpoint => decide (endpoint = ys))

private theorem sound {g : Grammar} {input : List Token} {c : Chart} (closure : closed g input c = true)
    (valid : Derives g sym tokens tree) :
    ∀ pre rest, input = pre ++ tokens ++ rest → rest ∈ advance (suffixes input) c sym (tokens ++ rest) := by
  induction valid using Derives.rec
    (motive_2 := fun syms ts _ _ => ∀ (pre rest : List Token), input = pre ++ ts ++ rest →
      rest ∈ walk (suffixes input) c syms (ts ++ rest)) with
  | terminal t => intro _ rest _; simp [advance]
  | @rule ts _ _ prod member _ ih =>
    intro pre rest eq
    have p := List.all_eq_true.mp closure prod (Array.mem_toList_iff.mpr (Array.mem_of_getElem? member))
    have start : ts ++ rest ∈ suffixes input := by
      rw [eq, List.append_assoc]; exact suffix_mem pre (_ ++ rest)
    obtain ⟨endpoint, member, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp p _ start) _ (ih pre rest eq))
    exact (of_decide_eq_true heq) ▸ member
  | nil => simp [walk]
  | cons _ _ ih1 ih2 =>
    rename_i pre rest eq
    simp only [List.append_assoc] at eq ⊢
    exact List.mem_flatMap.mpr ⟨_,ih1 pre _ (by simpa [List.append_assoc] using eq),
      ih2 (pre ++ _) rest (by simpa [List.append_assoc] using eq)⟩

structure Certificate (g : Grammar) (input : List Token) where
  chart : Chart
  closure : closed g input chart = true
  absent : chart.contains (g.startSymbol,input.length,0) = false

theorem Certificate.excludes (cert : Certificate g input) (tree : GrammarTree) :
    ¬ Derives g (.nonterminal g.startSymbol) input tree := by
  intro derivation
  have finish := sound cert.closure derivation [] [] (by simp)
  simp [advance,cert.absent] at finish

/-- Add the consequences of one derivation depth. The checked closure test
makes a search limit affect only which certificates can be discovered. -/
private def step (g : Grammar) (u : List (List Token)) (c : Chart) : Chart := Id.run do
  let mut next := c
  for p in g.productions do
    for xs in u do
      for ys in walk u c p.rhs xs do
        next := next.insert (p.lhs, xs.length, ys.length)
  return next

def check (g : Grammar) (input : List Token) (fuel : Nat := 64) : Option (Certificate g input) :=
  let rec search : Nat → Chart → Option (Certificate g input)
    | 0, _ => none
    | n+1, chart =>
      if chart.contains (g.startSymbol,input.length,0) then none else
      let out := step g (suffixes input) chart
      if out.size != chart.size then search n out else
        if closure : closed g input chart then
          if absent : chart.contains (g.startSymbol,input.length,0) = false then some ⟨chart,closure,absent⟩ else none
        else none
  search fuel ∅

end SQLean.PostgresGrammar.Exclusion
