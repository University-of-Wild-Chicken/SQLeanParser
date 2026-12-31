import SQLean.CursorContract.Spec
import SQLean.CopyContract.Spec

/-! A declaration must resolve its physical range sources before it can
open a portal. A WITH clause introduces a separate binding environment. -/
namespace SQLean.CursorContract.Dependencies
open Advanced SelectContract CopyContract.Required

/-- Top-level derived inputs have additional grouped and window rules. -/
def physical : Option Advanced.From → Bool
  | some (.table ..) | some (.join ..) | some (.decorated ..) => true
  | _ => false

inductive Top (f : Option Advanced.From) : Advanced.Query → Prop where
  | select (same : s.source = f) (ok : physical f = true) :
      Top f ⟨.select s,[],false,ord,lim,off,locks,first⟩
  | ties (same : s.source = f) (ok : physical f = true) :
      Top f {body := .fetchWithTies ⟨.select s,[],false,ord,lim,off,locks,first⟩}

theorem ordinary (top : Top f q) (read : Read q ts) : Source f ts := by
  cases top with
  | select same => subst f; exact select read
  | ties same =>
    subst f
    cases read with
    | query h =>
      cases h with
      | fetchTies _ _ _ _ prior => exact select (.query prior)
      | recursiveWith ne => exact False.elim (ne rfl)
    | operand h =>
      cases h with
      | fetchTies _ _ _ _ prior => exact select (.operand prior)
      | recursiveWith ne => exact False.elim (ne rfl)
    | projection h => cases h

private theorem simple (top : Top f q) (proof : SelectValid p ts ps q out) : Source f ts := by
  cases proof with
  | certified _ _ _ child => exact ordinary top (.query child)

private theorem groupedInput (ok : physical f = true)
    (input : AggregateContract.Input p ts ps f scope uses) : Source f ts := by
  cases input with
  | base h => exact ⟨_,_,_,_,h⟩
  | _ => contradiction

theorem aggregate (top : Top f q) (proof : AggregateContract.Derivation p ts ps q out uses) :
    Source f ts := by
  cases proof with
  | plain _ _ _ _ input =>
    cases top with
    | select same ok => subst f; exact groupedInput ok input

theorem nested (top : Top f q) (proof : NestedAggregateContract.Derivation p ts ps [] [] q out uses) :
    Source f ts := by
  cases proof with
  | select input =>
    cases top with
    | select same ok =>
      subst f
      cases input with
      | base _ h => exact ⟨_,_,_,_,h⟩
      | derived => contradiction

theorem correlated (top : Top f q) (proof : CorrelatedContract.Derivation p ts ps q out uses) :
    Source f ts := by
  cases proof with
  | select _ _ _ input =>
    cases top with
    | select same => subst f; exact ⟨_,_,_,_,input⟩


open WindowContract

private theorem binding (top : Top f q) (h : resolvedQueries q = .ok (child,probes)) :
    Top f child := by
  cases top with
  | select same ok =>
    simp only [resolvedQueries,Bind.bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact .select same ok
  | ties => contradiction

private theorem ordering (top : Top f q) (h : orderedProjection? q = some (s,child)) :
    s.source = f := by
  cases top with
  | select same ok =>
    unfold orderedProjection? at h
    split at h <;> try contradiction
    rename_i heq
    cases heq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,e⟩ := h
    cases e
    exact same
  | ties => contradiction

private theorem rank (top : Top f q) (h : rankingProjection? q = some form) :
    form.source = f := by
  simp only [rankingProjection?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨input,shape,_,_,rfl⟩ := h
  cases top with
  | select same ok =>
    unfold rankingParts? at shape
    split at shape <;> try contradiction
    rename_i heq
    cases heq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at shape
    obtain ⟨_,_,_,_,_,_,_,_,e⟩ := shape
    cases e
    exact same
  | ties => contradiction

private theorem grouped (top : Top f q) (h : groupedParts? q = some (key,aggs,ranking)) :
    Top f key := by
  cases top with
  | select same ok =>
    unfold groupedParts? at h
    split at h <;> try contradiction
    rename_i heq
    cases heq
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,e⟩ := h
    split at e <;> try contradiction
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨_,_,eq⟩ := e
    cases eq
    exact .select same ok
  | ties => contradiction

private theorem noDerived (top : Top f q) (h : windowSource? q = some source) : False := by
  cases top with
  | select same ok =>
    unfold windowSource? at h
    split at h <;> try contradiction
    rename_i heq
    cases heq
    subst f
    contradiction
  | ties => contradiction

private theorem noTemporal (top : Top f q) (h : temporalSeries? q = some form) : False := by
  cases top with
  | select same ok =>
    simp only [temporalSeries?] at h
    subst f
    split at h <;> try contradiction
    rename_i heq
    rw [heq] at ok
    contradiction
  | ties => contradiction

theorem window (top : Top f q) (proof : WindowContract.Valid p ts ps q out) :
    Source f ts := by
  induction proof with
  | plain _ _ _ _ src =>
    cases top with
    | select same => subst f; exact ⟨_,_,_,_,src⟩
  | named h _ _ _ _ ih _ => exact ih (binding top h)
  | plainNamed h plain => exact simple (binding top h) plain
  | ordered h _ _ src => rw [← ordering top h]; exact ⟨_,_,_,_,src⟩
  | derived h => exact (noDerived top h).elim
  | ranking h src => rw [← rank top h]; exact ⟨_,_,_,_,src⟩
  | singleCte h => cases top <;> contradiction
  | grouped h _ key => exact simple (grouped top h) key
  | temporal h => exact (noTemporal top h).elim

private theorem groupedArm (top : Top f q) (h : aggregateInput? q = some (base,distinct)) :
    Top f base := by
  cases top with
  | select same ok =>
    simp only [aggregateInput?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,_,e⟩ := h
    cases e
    exact .select same ok
  | ties => contradiction

/-- Ordinary set arms remain queries with pending literals. A grouped
arm normalizes DISTINCT and preserves the range table. -/
theorem operand (top : Top f q) (proof : Arm p ts q pending) : Source f ts := by
  cases proof with
  | ordinary h => exact ordinary top (.operand h)
  | grouped h data =>
    obtain ⟨_,valid,_⟩ := data
    exact aggregate (groupedArm top h) valid
  | combine => cases top

theorem descriptor (top : Top f q) (valid : Descriptor.Valid p ts ps q out) : Source f ts := by
  cases valid with
  | select h => exact simple top h
  | aggregate c =>
    obtain ⟨_,proof,_⟩ := c.valid
    exact aggregate top proof
  | nestedAggregate c => exact nested top c.valid
  | window c => exact window top c.valid
  | correlated c => exact correlated top c.valid
  | projectSet c => exact ordinary top (.projection c.analysis)

/-- Every cursor child must resolve an ordinary source, including
aggregate, specialized utility and numbered-parameter derivations. -/
theorem child (top : Top f q) (valid : Child p ts ps q out) : Source f ts := by
  cases valid with
  | select h => exact ordinary top (.query h)
  | aggregate h => exact aggregate top h
  | composed _ h => exact operand top h
  | embedded _ h => exact descriptor top h

/-- Set operations require both children even if one arm can contribute no rows. -/
inductive Readable (q : Advanced.Query) (ts : Catalog) : Prop where
  | ordinary (read : Read q ts)
  | arm (read : Arm p ts q pending)
  | cursor (read : Child p ts ps q out)

theorem source (top : Top f q) (ok : Readable q ts) : Source f ts := by
  cases ok with
  | ordinary h => exact ordinary top h
  | arm h => exact operand top h
  | cursor h => exact child top h

theorem branches {l r : Advanced.Query}
    (h : Readable ⟨.set op all l r,[],false,ord,lim,off,locks,first⟩ ts) :
    Readable l ts ∧ Readable r ts := by
  have base (ok : Read ⟨.set op all l r,[],false,ord,lim,off,locks,first⟩ ts) :=
    And.intro (Readable.ordinary (set ok).1) (Readable.ordinary (set ok).2)
  have arms {p : Profile} (pending) (ok : Arm p ts ⟨.set op all l r,[],false,ord,lim,off,locks,first⟩ pending) :
      Readable l ts ∧ Readable r ts := by
    cases ok with
    | ordinary h => exact base (.operand h)
    | grouped h => contradiction
    | combine lhs rhs => exact ⟨.arm lhs,.arm rhs⟩
  cases h with
  | ordinary h => exact base h
  | arm h => exact arms _ h
  | cursor c =>
    cases c with
    | select h => exact base (.query h)
    | aggregate h => cases h
    | composed _ h => exact arms _ h
    | embedded _ h =>
      cases h with
      | select cert =>
        cases cert with
        | certified _ _ _ q => exact base (.query q)
      | aggregate c => obtain ⟨_,valid,_⟩ := c.valid; cases valid
      | nestedAggregate c | correlated c => cases c.valid
      | window c => obtain ⟨cols,valid⟩ := c; cases valid <;> contradiction
      | projectSet c => cases c.analysis

/-- A sampling clause or alias leaves the required physical source
unchanged. The ordinary rules can also expose the inputs of a USING alias. -/
def underlying : Option Advanced.From → Option Advanced.From
  | some (.decorated base (.sample ..) _) | some (.decorated base (.alias ..) []) => some base
  | some (.decorated (.join k l r (.using cols)) (.usingAlias _) []) => some (.join k l r (.using cols))
  | f => f

theorem original (ok : Source f ts) : Source (underlying f) ts := by
  obtain ⟨p,ps,scope,uses,src⟩ := ok
  have same : underlying f = f ∨ Source (underlying f) ts := by
    cases src with
    | usingAlias raw | joinAlias raw => exact .inr ⟨_,_,_,_,raw⟩
    | _ => exact .inl rfl
  rcases same with eq | h
  · rw [eq]; exact ⟨_,_,_,_,src⟩
  · exact h

theorem required (step : Transition p ts ps before (.declare d) after out) :
    Readable d.query ts := by
  cases step with
  | declare h => exact .cursor h.child

end SQLean.CursorContract.Dependencies
