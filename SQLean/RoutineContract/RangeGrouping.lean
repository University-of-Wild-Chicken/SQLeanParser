import SQLean.RoutineContract.RangeDistinctOn

/-! Flat grouping over one installed polymorphic function. All three
lists share the projected targets. GROUP BY has input-name priority,
unlike ORDER BY and DISTINCT ON. HAVING sees only the input namespace. -/
namespace SQLean.RoutineContract.RangeGrouping
open Advanced SelectContract RangeProjection RangeOrder
open Lean (Json toJson)

structure Request where
  groups : List Advanced.Expr
  having : Option Advanced.Expr
  order : List Advanced.OrderBy
  onKeys : List Advanced.Expr

def written? (tree : Advanced.Statement) : Option Request := do
  let q ← NamedArguments.rangeQuery? tree
  let .select s := q.body | none
  guard (!s.groupBy.isEmpty || s.having.isSome)
  guard (q.orderBy.all (·.direction.stock))
  return ⟨← NamedArguments.flatGroup? s.groupBy,s.having,q.orderBy,s.distinctOn⟩

/-- Suppress the SQL92 label search exactly when a bare GROUP BY name
occurs in the input. An ambiguous input then remains ambiguous even if
a single output column has that label. -/
def lookup (c : Context) (e : Advanced.Expr) : Context :=
  match e with
  | .column none n none =>
    if c.scope.namespace_.output.any (·.name == n) then
      {c with output := [],origins := [],aligned := rfl}
    else c
  | _ => c

theorem input_wins (present : c.scope.namespace_.output.any (·.name == n) = true)
    (h : Bound (lookup c (.column none n)) seen (.column none n) k) :
    k.site = .input ∧ k.index = none := by
  cases h.found with
  | input => exact ⟨rfl,rfl⟩
  | output r => simp [lookup,present,request?,sortSyntax] at r

theorem label_fallback (absent : c.scope.namespace_.output.any (·.name == n) = false)
    (label : c.output.zipIdx.filter (fun p => p.1.name == n) = [(col,i)])
    (h : Bound (lookup c (.column none n)) seen (.column none n) k) :
    k.site = .label ∧ k.index = some i ∧ k.column = col := by
  simp only [lookup,absent,Bool.false_eq_true,↓reduceIte] at h
  exact h.found.shadow label

/-- Like sorting, each grouping reference to a bare NULL can change its
type to text before the next lookup. -/
inductive Groups (c : Context) : History → List Advanced.Expr → List Key → Prop where
  | nil : Groups c seen [] []
  | cons (head : Bound (lookup c e) seen e k) (tail : Groups c (k.advance seen) es ks) :
      Groups c seen (e :: es) (k :: ks)

theorem Groups.unique (a : Groups c h es ks) (b : Groups c h es ys) : ks = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons head _ ih =>
    cases b with
    | cons other rest =>
      cases head.found.unique other.found
      rw [ih rest]

inductive BadGroup (c : Context) : History → List Advanced.Expr → Nat → String → Prop where
  | here (bad : Denied (lookup c e) seen e code) : BadGroup c seen (e :: es) 0 code
  | later (head : Bound (lookup c e) seen e k) (tail : BadGroup c (k.advance seen) es i code) :
      BadGroup c seen (e :: es) (i+1) code

theorem BadGroup.excludes (bad : BadGroup c h es i code) : ¬ Groups c h es ks := by
  intro bound
  induction bad generalizing ks with
  | here err => cases bound with | cons ok _ => exact err.excludes ok.found
  | later prev _ ih =>
    cases bound with
    | cons head tail =>
      cases prev.found.unique head.found
      exact ih tail

theorem BadGroup.first (a : BadGroup c h es i code) (b : BadGroup c h es j state) :
    i = j ∧ code = state := by
  induction a generalizing j with
  | here err =>
    cases b with
    | here other => exact ⟨rfl,err.unique other⟩
    | later ok _ => exact False.elim (err.excludes ok.found)
  | later head _ ih =>
    cases b with
    | here err => exact False.elim (err.excludes head.found)
    | later other tail =>
      cases head.found.unique other.found
      exact ⟨congrArg Nat.succ (ih tail).1,(ih tail).2⟩

inductive Binding (c : Context) (seen : History) (es : List Advanced.Expr) where
  | ok (ks : List Key) (bound : Groups c seen es ks)
  | error (i : Nat) (code : String) (bad : BadGroup c seen es i code)

def bindGroups? (c : Context) (seen : History) : (es : List Advanced.Expr) → Option (Binding c seen es)
  | [] => some (.ok [] .nil)
  | e :: es => do
    match ← RangeOrder.decide? (lookup c e) seen e with
    | .no code bad => return .error 0 code (.here bad)
    | .yes k ok =>
      match ← bindGroups? c (k.advance seen) es with
      | .ok ks tail => return .ok (k :: ks) (.cons ok tail)
      | .error i code bad => return .error (i+1) code (.later ok bad)

/-- A grouping expression protects an entire matching subtree. A
variable inside the expression is not thereby grouped on its own.
Constants are always admissible. There are no base-table primary-key
dependencies in the namespace of a function scan. -/
inductive Covered (gs : List Origin) : Origin → Prop where
  | key (eq : e ∈ gs) : Covered gs e
  | truth : Covered gs (.truth b)
  | null : Covered gs (.nullValue resolved)
  | unary (child : Covered gs e) : Covered gs (.unary op e)

def covered (gs : List Origin) : Origin → Bool
  | .truth _ | .nullValue _ => true
  | .unary op e => gs.contains (.unary op e) || covered gs e
  | other => gs.contains other

theorem covered_iff (gs : List Origin) (e : Origin) : covered gs e = true ↔ Covered gs e := by
  constructor
  · induction e with
    | truth => exact fun _ => .truth
    | nullValue => exact fun _ => .null
    | unary op e ih =>
      simp only [covered,Bool.or_eq_true,List.contains_iff_mem]
      exact fun h => h.elim Covered.key (fun child => .unary (ih child))
    | field | whole | «opaque» => simp only [covered,List.contains_iff_mem]; exact Covered.key
  · intro h
    induction h with
    | @key e eq => cases e <;> simp [covered,eq]
    | truth | null => rfl
    | unary _ ih => simp [covered,ih]

theorem grouped_field (gs : List Origin) (i : Nat) :
    Covered gs (.field i) ↔ Origin.field i ∈ gs := by
  rw [← covered_iff]
  simp [covered]

/-- HAVING is type-checked before sorting. Its grouping restrictions
are checked only after all keys and the page bounds have bound. -/
inductive Having (s : Source) : Option Advanced.Expr → Prop where
  | absent : Having s none
  | accepted (parsed : readTerm? e = some t) (ok : RangeFilters.Accepted s t.val) :
      Having s (some e)

inductive BadHaving (s : Source) : Option Advanced.Expr → String → Prop where
  | failed (parsed : readTerm? e = some t) (bad : RangeFilters.Refused s t.val code) :
      BadHaving s (some e) code

theorem BadHaving.excludes (bad : BadHaving s e code) : ¬ Having s e := by
  intro ok
  cases bad with
  | failed read fail =>
    cases ok with
    | accepted parsed valid =>
      cases Option.some.inj (read.symm.trans parsed)
      exact fail.excludes valid

theorem BadHaving.unique (a : BadHaving s e code) (b : BadHaving s e other) : code = other := by
  cases a with
  | failed read fail =>
    cases b with
    | failed parsed next =>
      cases Option.some.inj (read.symm.trans parsed)
      exact fail.unique next

inductive Predicate (s : Source) (e : Option Advanced.Expr) where
  | ok (h : Having s e)
  | error (code : String) (h : BadHaving s e code)

def checkHaving? (s : Source) : (e : Option Advanced.Expr) → Option (Predicate s e)
  | none => some (.ok .absent)
  | some e => do
    let some ⟨term,read⟩ := (readTerm? e).attach | none
    match ← RangeFilters.decide? s term.val with
    | .no code bad => return .error code (.failed read bad)
    | .yes ok => return .ok (.accepted read ok)

open RangeDistinctOn (history targets ref matchesOrder Initial Selects)

structure BoundLists (c : Context) (q : Request) (sort groups onKeys : List Key) : Prop where
  having : Having c.scope q.having
  ordered : Orders c [] q.order sort
  grouped : Groups c (history sort) q.groups groups
  selected : Selects c (history (sort ++ groups)) q.onKeys onKeys
  known : ∀ k ∈ sort ++ (groups ++ onKeys), k.identity ≠ .opaque
  expressions : .opaque ∉ targets c sort (groups ++ onKeys) ++ (q.having.map (origin c.scope)).toList
  equality : c.distinct = true → c.output.all (sortable c) = true

theorem BoundLists.unique (a : BoundLists c q s g d) (b : BoundLists c q x y z) :
    s = x ∧ g = y ∧ d = z := by
  cases a.ordered.unique b.ordered
  cases a.grouped.unique b.grouped
  exact ⟨rfl,rfl,a.selected.unique b.selected⟩

structure Layout where
  projected : List Origin
  predicate : Option Origin
  grouped : List Origin
  sorted : List Nat
  groupRefs : List Nat
  wanted : List Nat
  allVisible : Bool

def layout (c : Context) (q : Request) (sort groups onKeys : List Key) : Layout :=
  let allTargets := targets c sort (groups ++ onKeys)
  ⟨allTargets,q.having.map (origin c.scope),groups.map (·.identity),
    sort.map (ref allTargets),groups.map (ref allTargets),onKeys.map (ref allTargets),
    !(c.distinct && hidden c sort != 0)⟩

private def Position (c : Context) (k : Key) : Prop :=
  match k.index with
  | some i => i < c.output.length
  | none => k.site = .input

private theorem groupPosition (h : Bound (lookup c e) seen e k) : Position c k := by
  have limit : (lookup c e).output.length ≤ c.output.length := by
    unfold lookup
    split
    · split <;> simp
    · exact Nat.le_refl _
  have pos := h.found.position
  unfold Position
  cases eq : k.index <;> rw [eq] at pos
  · exact pos
  · exact Nat.lt_of_lt_of_le pos limit

private theorem positions (b : BoundLists c q s g d) :
    ∀ k ∈ s ++ (g ++ d), Position c k := by
  simp only [List.mem_append]
  have os {seen es ks} (order : Orders c seen es ks) : ∀ k ∈ ks, Position c k := by
    induction order with
    | nil => simp
    | cons head _ ih =>
      intro k mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact head.found.position
      · exact ih k m
  have gs {seen es ks} (grouped : Groups c seen es ks) : ∀ k ∈ ks, Position c k := by
    induction grouped with
    | nil => simp
    | cons head _ ih =>
      intro k mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact groupPosition head
      · exact ih k m
  have ds {seen es ks} (selected : Selects c seen es ks) : ∀ k ∈ ks, Position c k := by
    induction selected with
    | nil => simp
    | cons head _ ih =>
      intro k mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact head.found.position
      · exact ih k m
  rintro k (m|m|m)
  · exact os b.ordered k m
  · exact gs b.grouped k m
  · exact ds b.selected k m

/-- Every reported key points into the shared target list. This also
covers input references that bypass a colliding output label. -/
theorem BoundLists.ref_in_bounds (b : BoundLists c q s g d) (m : k ∈ s ++ (g ++ d)) :
    ref (layout c q s g d).projected k < (layout c q s g d).projected.length := by
  have pos := positions b k m
  unfold Position at pos
  simp only [layout,ref]
  cases eq : k.index with
  | some i =>
    rw [eq] at pos
    simp only [Option.getD_some,RangeDistinctOn.width]
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  | none =>
    rw [eq] at pos
    change k.site = .input at pos
    simp only [Option.getD_none,List.idxOf_lt_length_iff,targets,List.mem_append]
    by_cases visible : k.identity ∈ c.origins
    · exact .inl visible
    · right
      rw [hiddenOrigins,List.mem_eraseDups,List.mem_filterMap]
      exact ⟨k,m,by simp [pos,b.known k m,visible]; rfl⟩

/-- The full target list includes hidden keys for sorting, grouping and
DISTINCT ON. Checking them catches an ungrouped hidden sort column. -/
def Layout.Valid (l : Layout) : Prop :=
  l.allVisible = true ∧ Initial l.wanted l.sorted.eraseDups ∧
  (∀ e ∈ l.projected ++ l.predicate.toList, Covered l.grouped e) ∧ l.projected.length ≤ 1664

inductive Stage where
  | having | order | groupKey | distinctKey | prefix | ungrouped | width | bound
  deriving DecidableEq, BEq

structure Outcome where
  stage : Stage
  state : Option String
  idx : Option Nat := none
  deriving DecidableEq

def Layout.outcome (l : Layout) : Outcome :=
  if !l.allVisible || !matchesOrder l.wanted l.sorted.eraseDups then ⟨.prefix,some "42P10",none⟩
  else if !(l.projected ++ l.predicate.toList).all (covered l.grouped) then
    ⟨.ungrouped,some "42803",none⟩
  else if l.projected.length > 1664 then ⟨.width,some "54011",none⟩
  else ⟨.bound,none,none⟩

theorem Layout.correct (l : Layout) : l.outcome.state = none ↔ l.Valid := by
  simp only [Valid,← RangeDistinctOn.matchesOrder_iff,← covered_iff,← List.all_eq_true]
  unfold outcome
  split <;> rename_i h
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at h
    rcases h with h|h <;> simp [h]
  simp only [Bool.or_eq_true,Bool.not_eq_true',not_or, Bool.not_eq_false] at h
  split <;> rename_i g
  · simp only [Bool.not_eq_true'] at g
    simp only [g, Bool.false_eq_true, false_and, and_false, reduceCtorEq]
  split <;> simp_all

inductive Result (c : Context) (q : Request) where
  | badHaving (code : String) (error : BadHaving c.scope q.having code)
  | badOrder (having : Having c.scope q.having) (i : Nat) (code : String) (error : Refused c [] q.order i code)
  | badGroup (having : Having c.scope q.having) (sort : List Key) (ordered : Orders c [] q.order sort)
      (i : Nat) (code : String) (error : BadGroup c (history sort) q.groups i code)
  | badDistinct (having : Having c.scope q.having) (sort groups : List Key) (ordered : Orders c [] q.order sort)
      (bound : Groups c (history sort) q.groups groups)
      (i : Nat) (code : String) (error : RangeDistinctOn.Invalid c (history (sort ++ groups)) q.onKeys i code)
  | resolved (sort groups onKeys : List Key) (proof : BoundLists c q sort groups onKeys)

def Result.outcome : Result c q → Outcome
  | .badHaving code _ => ⟨.having,some code,none⟩
  | .badOrder _ i code _ => ⟨.order,some code,some i⟩
  | .badGroup _ _ _ i code _ => ⟨.groupKey,some code,some i⟩
  | .badDistinct _ _ _ _ _ i code _ => ⟨.distinctKey,some code,some i⟩
  | .resolved s g d _ => (layout c q s g d).outcome

theorem Result.correct (r : Result c q) :
    r.outcome.state = none ↔ ∃ s g d, BoundLists c q s g d ∧ (layout c q s g d).Valid := by
  cases r with
  | badHaving _ bad =>
    refine iff_of_false (by simp [outcome]) ?_
    rintro ⟨_,_,_,ok,_⟩; exact bad.excludes ok.having
  | badOrder _ _ _ bad =>
    refine iff_of_false (by simp [outcome]) ?_
    rintro ⟨_,_,_,ok,_⟩; exact bad.excludes ok.ordered
  | badGroup _ _ order _ _ bad =>
    refine iff_of_false (by simp [outcome]) ?_
    rintro ⟨_,_,_,ok,_⟩
    cases order.unique ok.ordered
    exact bad.excludes ok.grouped
  | badDistinct _ _ _ order groups _ _ bad =>
    refine iff_of_false (by simp [outcome]) ?_
    rintro ⟨_,_,_,ok,_⟩
    cases order.unique ok.ordered
    cases groups.unique ok.grouped
    exact bad.excludes ok.selected
  | resolved s g d proof =>
    rw [outcome,Layout.correct]
    refine ⟨fun h => ⟨s,g,d,proof,h⟩,?_⟩
    rintro ⟨_,_,_,ok,good⟩
    obtain ⟨rfl,rfl,rfl⟩ := proof.unique ok
    exact good

/-- The stage, first failing position and SQLSTATE are independent of
the derivation, including when errors compete across clauses. -/
theorem Result.agree (a b : Result c q) : a.outcome = b.outcome := by
  cases a with
  | badHaving _ bad =>
    cases b with
    | badHaving _ other => cases bad.unique other; rfl
    | badOrder ok _ _ _ | badGroup ok _ _ _ _ _ | badDistinct ok _ _ _ _ _ _ _ => exact False.elim (bad.excludes ok)
    | resolved _ _ _ ok => exact False.elim (bad.excludes ok.having)
  | badOrder ok _ _ bad =>
    cases b with
    | badHaving _ fail => exact False.elim (fail.excludes ok)
    | badOrder _ _ _ other => obtain ⟨rfl,rfl⟩ := bad.first other; rfl
    | badGroup _ _ order _ _ _ | badDistinct _ _ _ order _ _ _ _ => exact False.elim (bad.excludes order)
    | resolved _ _ _ proof => exact False.elim (bad.excludes proof.ordered)
  | badGroup ok _ order _ _ bad =>
    cases b with
    | badHaving _ fail => exact False.elim (fail.excludes ok)
    | badOrder _ _ _ fail => exact False.elim (fail.excludes order)
    | badGroup _ _ other _ _ fail =>
      cases order.unique other
      obtain ⟨rfl,rfl⟩ := bad.first fail
      rfl
    | badDistinct _ _ _ other groups _ _ _ =>
      cases order.unique other
      exact False.elim (bad.excludes groups)
    | resolved _ _ _ proof =>
      cases order.unique proof.ordered
      exact False.elim (bad.excludes proof.grouped)
  | badDistinct ok _ _ order groups _ _ bad =>
    cases b with
    | badHaving _ fail => exact False.elim (fail.excludes ok)
    | badOrder _ _ _ fail => exact False.elim (fail.excludes order)
    | badGroup _ _ other _ _ fail =>
      cases order.unique other
      exact False.elim (fail.excludes groups)
    | badDistinct _ _ _ other grouped _ _ fail =>
      cases order.unique other
      cases groups.unique grouped
      obtain ⟨rfl,rfl⟩ := bad.first fail
      rfl
    | resolved _ _ _ proof =>
      cases order.unique proof.ordered
      cases groups.unique proof.grouped
      exact False.elim (bad.excludes proof.selected)
  | resolved _ _ _ proof =>
    cases b with
    | badHaving _ fail => exact False.elim (fail.excludes proof.having)
    | badOrder _ _ _ fail => exact False.elim (fail.excludes proof.ordered)
    | badGroup _ _ order _ _ fail =>
      cases order.unique proof.ordered
      exact False.elim (fail.excludes proof.grouped)
    | badDistinct _ _ _ order groups _ _ fail =>
      cases order.unique proof.ordered
      cases groups.unique proof.grouped
      exact False.elim (fail.excludes proof.selected)
    | resolved _ _ _ other =>
      obtain ⟨rfl,rfl,rfl⟩ := proof.unique other
      rfl

def decide? (c : Context) (q : Request) : Option (Result c q) := do
  match ← checkHaving? c.scope q.having with
  | .error code err => return .badHaving code err
  | .ok h =>
    match ← RangeOrder.bind? c [] q.order with
    | .error i code bad => return .badOrder h i code bad
    | .ok sort order =>
      match ← bindGroups? c (history sort) q.groups with
      | .error i code bad => return .badGroup h sort order i code bad
      | .ok groups grouped =>
        match ← RangeDistinctOn.bindOn? c (history (sort ++ groups)) q.onKeys with
        | .error i code bad => return .badDistinct h sort groups order grouped i code bad
        | .ok onKeys selected =>
          let l := layout c q sort groups onKeys
          if e : !c.distinct || c.output.all (sortable c) then
            if p : !(l.projected ++ l.predicate.toList).contains .opaque then
              if k : (sort ++ (groups ++ onKeys)).all (·.identity != .opaque) then
                return .resolved sort groups onKeys ⟨h,order,grouped,selected,
                  by simpa only [List.all_eq_true,bne_iff_ne] using k,by simpa [l,layout] using p,by
                    intro d
                    simpa [d] using e⟩
          none

structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  projection : RangeProjection.Certificate tree visible
  cols : List OutputColumn
  proof : Projects projection.scope projection.items cols
  request : Request
  written : written? tree = some request
  result : Result (context tree proof) request

def check? (p : RangeProjection.Certificate tree visible) : Option (Certificate tree visible) := do
  let .bound cols proof := p.result | none
  let some ⟨q,written⟩ := (written? tree).attach | none
  return ⟨p,cols,proof,q,written,← decide? (context tree proof) q⟩

private theorem sameResult (a : Result c q) (b : Result d r) (h : c = d) (k : q = r) :
    a.outcome = b.outcome := by
  subst d r
  exact a.agree b

theorem Certificate.agree (a b : Certificate tree visible) :
    a.result.outcome = b.result.outcome :=
  sameResult a.result b.result (RangeOrder.context_eq tree a.proof b.proof
    (Option.some.inj (a.projection.seen.symm.trans b.projection.seen))
    (Option.some.inj (a.projection.written.symm.trans b.projection.written)))
    (Option.some.inj (a.written.symm.trans b.written))

def Certificate.issue (cert : Certificate tree visible) : Option Diagnostic :=
  cert.result.outcome.state.map fun code => ⟨"postgresql." ++ code,match code with
    | "42803" => "A column used outside an aggregate must be grouped"
    | "54011" => "Too many targets including hidden grouping keys"
    | _ => "Invalid grouping, HAVING or ordering in a function range"⟩

def Certificate.late (cert : Certificate tree visible) :=
  cert.result.outcome.stage == .ungrouped || cert.result.outcome.stage == .width

/-- An empty grouping set or a HAVING condition may change demand
for rows. Defer conflicting body failures unless a prior clause has
already established suppression or a binding failure. -/
def Certificate.conditional (cert : Certificate tree visible) :=
  cert.request.groups.isEmpty || cert.request.having.isSome

private def stageName : Stage → String
  | .having => "having"
  | .order => "order"
  | .groupKey => "group"
  | .distinctKey => "distinct"
  | .prefix => "prefix"
  | .ungrouped => "ungrouped"
  | .width => "width"
  | .bound => "bound"

def Certificate.report (cert : Certificate tree visible) : Json :=
  let o := cert.result.outcome
  let refs := match cert.result with
    | .resolved s g d _ =>
      let l := layout (context tree cert.proof) cert.request s g d
      [("width",toJson l.projected.length),("orderTargets",toJson l.sorted),
       ("groupTargets",toJson l.groupRefs),("distinctTargets",toJson l.wanted)]
    | _ => []
  Json.mkObj ([("stage",toJson (stageName o.stage)),("having",toJson cert.request.having.isSome)] ++
    o.idx.toList.map (fun i => ("keyIndex",toJson i)) ++
    o.state.toList.map (fun code => ("sqlstate",toJson code)) ++ refs)

def conditions := [
  "Flat grouping and HAVING use stock PostgreSQL equality and ordering operators and compatible collations. The certificate describes binding and grouping legality. Row values and the order of ties remain external."]

end SQLean.RoutineContract.RangeGrouping
