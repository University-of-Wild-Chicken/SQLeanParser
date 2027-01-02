import SQLean.SelectContract.Descriptor.Spec

/-! Cardinality evidence for movement through a cursor. A plan describes
only the multiplicities relevant to a completed SELECT. Its observations
forget row values, ordering, predicate outcomes and duplicate classes. -/
namespace SQLean.CursorContract.Cardinality
open Advanced

inductive Plan where
  | unknown
  | rows (count : Nat)
  | filter (input : Plan)
  | distinct (input : Plan)
  | unionAll (left right : Plan)
  | intersect (left right : Plan)
  | cross (left right : Plan)
  | outer (left right : Plan)
  | skip (input : Plan) (count : Nat)
  | take (input : Plan) (count : Nat) (ties : Bool)

/-- Multiplicity laws. A nonempty bag has at least one group. A peer
group may extend a page but never past its input. An outer join can
produce both matches and null-extended rows from either side. -/
inductive Rows : Plan → Nat → Prop where
  | unknown : Rows .unknown n
  | rows : Rows (.rows n) n
  | filter (input : Rows p n) (kept : k ≤ n) : Rows (.filter p) k
  | distinct (input : Rows p n) (groups : k ≤ n) (survives : n ≠ 0 → k ≠ 0) : Rows (.distinct p) k
  | unionAll (left : Rows p n) (right : Rows q m) : Rows (.unionAll p q) (n + m)
  | intersect (left : Rows p n) (right : Rows q m) (lhs : k ≤ n) (rhs : k ≤ m) : Rows (.intersect p q) k
  | cross (left : Rows p n) (right : Rows q m) : Rows (.cross p q) (n * m)
  | outer (left : Rows p n) (right : Rows q m) (paired : k ≤ n * m)
      (unmatchedLeft : a ≤ n) (unmatchedRight : b ≤ m) : Rows (.outer p q) (k + a + b)
  | skip (input : Rows p n) : Rows (.skip p k) (n - k)
  | take (input : Rows p n) : Rows (.take p k false) (min n k)
  | ties (input : Rows p n) (atLeast : min n k ≤ m) (atMost : m ≤ n)
      (zero : k = 0 → m = 0) : Rows (.take p k true) m

def Plan.lower : Plan → Nat
  | .rows n => n
  | .distinct p => min 1 p.lower
  | .unionAll p q => p.lower + q.lower
  | .cross p q => p.lower * q.lower
  | .skip p k => p.lower - k
  | .take p k _ => min p.lower k
  | _ => 0

private def smaller : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | none, x | x, none => x

def Plan.upper : Plan → Option Nat
  | .unknown => none
  | .rows n => some n
  | .distinct p | .filter p => p.upper
  | .unionAll p q => do return (← p.upper) + (← q.upper)
  | .intersect p q => smaller p.upper q.upper
  | .cross p q => do return (← p.upper) * (← q.upper)
  | .outer p q => do
    let a ← p.upper
    let b ← q.upper
    return a * b + a + b
  | .skip p k => p.upper.map (· - k)
  | .take p k ties => if ties && k != 0 then p.upper else smaller p.upper (some k)

theorem Rows.lower (r : Rows p n) : p.lower ≤ n := by
  induction r with
  | cross _ _ a b => exact Nat.mul_le_mul a b
  | _ => simp only [Plan.lower] <;> omega

private theorem smaller_bound (a b : Option Nat) (ha : ∀ k, a = some k → n ≤ k)
    (hb : ∀ k, b = some k → n ≤ k) : ∀ k, smaller a b = some k → n ≤ k := by
  cases a <;> cases b <;> simp_all [smaller] <;> omega

theorem Rows.upper (r : Rows p n) : ∀ k, p.upper = some k → n ≤ k := by
  induction r with
  | unknown => simp [Plan.upper]
  | rows => simp [Plan.upper]
  | filter _ h ih | distinct _ h _ ih => exact fun _ cap => Nat.le_trans h (ih _ cap)
  | unionAll _ _ a b | cross _ _ a b =>
    simp only [Plan.upper,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,forall_exists_index,and_imp]
    all_goals
      intro _ l hl u hu eq
      subst_vars
      first | exact Nat.add_le_add (a l hl) (b u hu) | exact Nat.mul_le_mul (a l hl) (b u hu)
  | outer _ _ h e f a b =>
    simp only [Plan.upper,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,forall_exists_index,and_imp]
    intro _ l hl u hu eq
    subst_vars
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans h (Nat.mul_le_mul (a l hl) (b u hu)))
      (Nat.le_trans e (a l hl))) (Nat.le_trans f (b u hu))
  | intersect _ _ h g a b =>
    exact smaller_bound _ _ (fun _ cap => Nat.le_trans h (a _ cap)) (fun _ cap => Nat.le_trans g (b _ cap))
  | skip _ ih =>
    simp only [Plan.upper,Option.map_eq_some_iff,forall_exists_index,and_imp]
    intro _ _ h eq
    subst_vars
    exact Nat.sub_le_sub_right (ih _ h) _
  | take _ ih =>
    apply smaller_bound
    · exact fun _ cap => Nat.le_trans (Nat.min_le_left _ _) (ih _ cap)
    · simp; omega
  | @ties _ _ k _ _ _ hi zero ih =>
    by_cases h : k = 0
    · intro _ _; rw [zero h]; omega
    · simp [Plan.upper,h]
      exact fun _ cap => Nat.le_trans hi (ih _ cap)

def Plan.exact? (p : Plan) : Option Nat :=
  p.upper.filter (· == p.lower)

theorem Rows.exact (r : Rows p n) (h : p.exact? = some k) : n = k := by
  obtain ⟨cap,same⟩ := Option.filter_eq_some_iff.mp h
  have := r.lower
  have := r.upper _ cap
  have : k = p.lower := eq_of_beq same
  omega

/-- These expressions neither introduce an implicit grouping nor expand
one input row into a set of output rows. A computed sort key can contain
a set-returning function even when none of the targets do. -/
private def scalar : Advanced.Expr → Bool
  | .literal .. | .null | .column .. | .parameter .. | .decimal .. | .contextValue .. => true
  | .cast e _ | .collate e _ | .unary _ e | .isNull e _ => scalar e
  | _ => false

private def restrict (p : Plan) : Option Advanced.Expr → Plan
  | none | some (.literal (.bool true)) => p
  | some .null | some (.literal (.bool false)) => .rows 0
  | _ => .filter p

private def project (s : Advanced.Select) (source : Plan) : Plan := Id.run do
  unless s.groupBy.all scalar && s.distinctOn.all scalar && s.items.all (fun
      | .all .. => true
      | .expression .countAll _ | .expression (.aggregate ..) _ | .expression (.filteredAggregate ..) _ => true
      | .expression e _ => scalar e) do return .unknown
  let input := restrict source s.whereClause
  let grouped := if !s.groupBy.isEmpty then Plan.distinct input
    else if s.items.any AggregateContract.direct || s.having.isSome then .rows 1 else input
  let kept := restrict grouped s.having
  return if s.distinct || !s.distinctOn.isEmpty then .distinct kept else kept

private def page (q : Advanced.Query) (ties : Bool) (base : Plan) : Plan :=
  let input := if !q.orderBy.all (fun o => scalar o.expr) then Plan.unknown
    else if q.locking.isEmpty then base else .filter base
  let rest := match q.offset with
    | none | some .null => input
    | some (.literal (.int k)) => Plan.skip input k
    | _ => .filter input
  match q.limit with
  | none | some .null => rest
  | some (.literal (.int k)) => .take rest k ties
  | _ => .filter rest

/- Fuel exhaustion forgets only the child. A parent page or INTERSECT
can still give a bound when one input is unknown. -/
mutual
  def query : Nat → Advanced.Query → Bool → Plan
    | 0, _, _ => .unknown
    | fuel + 1, q, ties =>
      let body := match q.body with
        | .values rows => if rows.all (·.all scalar) then Plan.rows rows.length else .unknown
        | .select s =>
          project s (match s.source with | none => .rows 1 | some f => relation fuel f)
        | .fetchWithTies inner => query fuel inner true
        | .set op all l r =>
          let left := query fuel l false
          let right := query fuel r false
          match op with
          | .union => if all then .unionAll left right else .distinct (.unionAll left right)
          | .intersect => .intersect left right
          | .except => .filter left
        | .namedWindows .. => .unknown
      page q ties body

  def relation : Nat → Advanced.From → Plan
    | 0, _ => .unknown
    | fuel + 1, .derived q _ _ false | fuel + 1, .derivedAnonymous q false => query fuel q false
    | fuel + 1, .join kind l r _ =>
      let left := relation fuel l
      let right := relation fuel r
      match kind with
      | .cross => .cross left right
      | .inner => .filter (.cross left right)
      | .left | .right | .full => .outer left right
    | _, _ => .unknown
end

def plan (q : Advanced.Query) : Plan := query 64 q false

end SQLean.CursorContract.Cardinality

namespace SQLean.CursorContract
open Advanced SelectContract

def profileName := "sqlean-pg16-cursor-v0.1"

inductive Phase where | idle | active | failed deriving Repr, BEq, DecidableEq
inductive Position where | before | onRow | after | unknown deriving Repr, BEq, DecidableEq

structure Entry where
  declaration : CursorDeclaration
  parameters : SelectContract.ParameterEnv
  output : List OutputColumn
  position : Position
  scrollable : Option Bool
  committed : Bool
  rowCount : Option Nat := none
  rowNumber : Option Nat := none
  positionLimit : Option Nat := none
  deriving Repr, BEq

structure State where
  transaction : Phase
  readOnly : Bool
  cursors : List Entry
  deriving Repr, BEq

def named (s : State) (name : Name) := s.cursors.filter (fun e => e.declaration.name == name)

def held (d : CursorDeclaration) := d.hold.getD false

/-- A top-level locking clause only marks real relations. In particular,
SELECT 1 FOR UPDATE has no row mark. Complex lock-target propagation
requires a richer account of range-table entries. -/
def topRowLock? (q : Advanced.Query) : Option Bool :=
  if q.locking.isEmpty then some false else
  match q.body with
  | .select s => match s.source with
    | none => some false
    | some (.table _ _ _ schema) => if schema.isSome || q.ctes.isEmpty then some true else none
    | _ => none
  | _ => none

private def plainExpr : Advanced.Expr → Bool
  | .literal .. | .null | .column .. | .parameter .. | .decimal .. | .contextValue .. | .countAll => true
  | .cast a _ | .collate a _ | .unary _ a | .extract _ a | .isNull a _ | .aggregate _ a _ => plainExpr a
  | .binary _ a b | .pattern a b _ | .regex a b .. | .concat a b | .overlap a b
  | .jsonAccess _ a b | .containment a b _ | .distinctFrom a b _ | .nullIf a b => plainExpr a && plainExpr b
  | _ => false

/-- A USING key list contributes no expressions. Both inputs must be
ordinary tables, so neither can hide a nested query or a row lock. -/
def tableUsing : Advanced.From → Advanced.From → Advanced.JoinCondition → Bool
  | .table .., .table .., .using _ => true
  | _, _, _ => false

private def plainSource (q : Advanced.Query) : Advanced.From → Bool
  | .table .. => true
  | .join _ l r c => q.locking.isEmpty && tableUsing l r c
  | _ => false

/-- Query-free expressions are required in every clause, including the
sort keys and pagination expressions of the ordered query. -/
def readOnlyBase (q : Advanced.Query) : Bool :=
  (q.ctes.isEmpty && q.orderBy.all (fun o => plainExpr o.expr) && q.limit.all plainExpr && q.offset.all plainExpr) &&
  match q.body with
  | .select s => s.source.all (plainSource q) &&
      (s.items.all (fun | .all .. => true | .expression e _ => plainExpr e) &&
       s.whereClause.all plainExpr && s.having.all plainExpr && s.groupBy.all plainExpr && s.distinctOn.all plainExpr)
  | .values rows => rows.all (·.all plainExpr)
  | .namedWindows .. | .fetchWithTies _ | .set .. => false

theorem readOnlyBase.join_tables {q : Advanced.Query} {s : Advanced.Select}
    (body : q.body = .select s) (src : s.source = some (.join k l r c))
    (safe : readOnlyBase q = true) : q.locking = [] ∧ tableUsing l r c = true := by
  simp only [readOnlyBase,body,src,Option.all_some,plainSource,Bool.and_eq_true,List.isEmpty_iff] at safe
  exact safe.2.1

/-- FETCH WITH TIES wraps the ordered query, including its locking
clauses. Only the bare wrapper may delegate to a lock-free base. -/
def readOnlyShape (q : Advanced.Query) : Bool :=
  match q.body with
  | .fetchWithTies inner =>
      (q.ctes.isEmpty && !q.recursive && q.orderBy.isEmpty && q.limit.isNone && q.offset.isNone && !q.offsetFirst) &&
      ((q.locking.isEmpty && inner.locking.isEmpty) && readOnlyBase inner)
  | _ => readOnlyBase q

theorem readOnlyShape.ties_unlocked {q inner : Advanced.Query}
    (body : q.body = .fetchWithTies inner) (safe : readOnlyShape q = true) :
    (q.locking = [] ∧ inner.locking = []) ∧ readOnlyBase inner = true := by
  simp only [readOnlyShape,body,Bool.and_eq_true,List.isEmpty_iff] at safe
  exact safe.2

def declaredScroll (d : CursorDeclaration) : Option Bool :=
  if d.options.contains .noScroll || topRowLock? d.query == some true then some false
  else if d.options.contains .scroll then some true else none

def optionsValid (d : CursorDeclaration) : Bool :=
  !(d.options.contains .scroll && d.options.contains .noScroll) &&
    !(d.options.contains .insensitive && d.options.contains .asensitive) &&
    (topRowLock? d.query != some true || (!held d && !d.options.contains .scroll && !d.options.contains .insensitive))

def nameValid (n : Name) := !n.isEmpty && n.utf8ByteSize ≤ 63 && !n.contains (Char.ofNat 0)

/-- Only fully typed aggregate outputs can become known set inputs.
Plain operands keep pending literals for set-level coercion. A DISTINCT
aggregate without ORDER BY has no extra sort targets to resolve. -/
def aggregateInput? (q : Advanced.Query) : Option (Advanced.Query × Bool) := do
  let .select s := q.body | none
  guard ((s.items.any AggregateContract.direct || !s.groupBy.isEmpty) &&
    s.distinctOn.isEmpty && (!s.distinct || q.orderBy.isEmpty) &&
    s.items.all fun
      | .expression .countAll _ | .expression (.aggregate ..) _ | .expression (.filteredAggregate ..) _
      | .expression (.column ..) _ | .expression (.cast ..) _ => true
      | _ => false)
  return ({q with body := .select {s with distinct := false}},s.distinct)

inductive Arm (profile : Profile) (catalog : Catalog) : Advanced.Query → List PendingColumn → Prop where
  | ordinary (valid : SetOperandValid profile catalog [] [] q inputs uses) :
      Arm profile catalog q inputs
  | grouped (shape : aggregateInput? q = some (base,distinct))
      (query : AggregateContract.Valid profile catalog [] base output)
      (equality : DistinctAllowed distinct output)
      (collations : DistinctCollations distinct (knownColumns output)) :
      Arm profile catalog q (knownColumns output)
  | combine (left : Arm profile catalog l a) (right : Arm profile catalog r b)
      (lhs : l.locking = []) (rhs : r.locking = []) (columns : SetColumnsValid op all a b output) :
      Arm profile catalog ⟨.set op all l r, [], false, [], none, none, [], first⟩ (knownColumns output)


/-- The ordinary cursor query keeps its use list. Specialized utility
descriptors are also admissible in the empty parameter environment.
Numbered grouped queries supply their explicit aggregate derivation. -/
inductive Child (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (output : List OutputColumn) : Prop where
  | select (query : QueryValid profile catalog params [] q output uses)
      (numbered : ∀ p ∈ uses, ∃ n > 0, p = Parameter.numbered n)
  | aggregate (query : AggregateContract.Derivation profile catalog params q output uses)
      (numbered : ∀ p ∈ uses, ∃ n > 0, p = Parameter.numbered n)
  | composed (closed : params = []) (proof : Arm profile catalog q (knownColumns output))
  | embedded (closed : params = []) (query : Descriptor.Valid profile catalog params q output)

structure DefinitionValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (d : CursorDeclaration) (output : List OutputColumn) : Prop where
  name : nameValid d.name = true
  noInto : d.into = none
  resolvedLocks : (topRowLock? d.query).isSome = true
  options : optionsValid d = true
  environment : WellFormedEnvironment catalog params
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog params
  child : Child profile catalog params d.query output

/-- WITH TIES can return additional rows from the last peer group. -/
def rowLimit (q : Advanced.Query) : Option Nat := do
  if q.body matches .fetchWithTies .. then none
  else
    let some (.literal (.int n)) := q.limit | none
    return n

def knownRows (q : Advanced.Query) := (Cardinality.plan q).exact?

def maximumRows (q : Advanced.Query) := (Cardinality.plan q).upper

def Entry.size? (e : Entry) := knownRows e.declaration.query <|> e.rowCount

/-- Bounds from the query apply without observing the actual row count. -/
def Entry.ceiling (e : Entry) := e.size? <|> maximumRows e.declaration.query

def Entry.consistent (e : Entry) : Bool :=
  let plan := Cardinality.plan e.declaration.query
  plan.upper.all (fun cap => e.rowCount.all (· ≤ cap)) && e.rowCount.all (plan.lower ≤ ·) &&
  e.rowCount.all (fun n => n ≤ 9223372036854775807 && (knownRows e.declaration.query).all (· == n)) &&
    (e.position != .onRow || e.ceiling != some 0) &&
    e.positionLimit.all (fun cap => 0 < cap && e.position != .before &&
      e.rowNumber.all (· ≤ cap) && (e.position != .after || plan.lower < cap && e.size?.all (· < cap))) &&
    e.rowNumber.all (fun k => e.position == .onRow && 0 < k && k ≤ 9223372036854775807 && e.ceiling.all (k ≤ ·))

/-- One-based position with the two end markers 0 and size + 1. -/
def Entry.ordinal? (e : Entry) : Option Nat :=
  match e.position with
  | .before => some 0
  | .onRow => e.rowNumber <|> (if e.ceiling == some 1 then some 1 else none)
  | .after => e.size?.map (· + 1)
  | .unknown => none

def entryStateValid (phase : Phase) (e : Entry) : Bool :=
  e.consistent && (!e.committed || held e.declaration) && (phase != .idle || e.committed) &&
    (declaredScroll e.declaration).all (fun b => e.scrollable == some b)

structure StateValid (profile : Profile) (catalog : Catalog) (state : State) : Prop where
  distinct : (state.cursors.map (·.declaration.name)).Nodup
  cursors : ∀ e ∈ state.cursors, DefinitionValid profile catalog e.parameters e.declaration e.output ∧
    entryStateValid state.transaction e = true

/-- A forward-only portal may still perform a repositioning operation whose
implementation only moves forward. Unknown position or planner scrollability
is kept as an explicit proof boundary. -/
inductive BackwardScan where | no | yes | positionDependent deriving Repr, BEq, DecidableEq

private def rewindNeeds : Position → BackwardScan
  | .before => .no | .unknown => .positionDependent | _ => .yes

def backwardScan (move : Bool) (p : Position) : CursorDirection → BackwardScan
  | .forward none => .no
  | .backward none => if move then rewindNeeds p else .yes
  | .absolute n =>
    -- From a current row or the end of the portal, even ABSOLUTE 1
    -- requires a rewind. For later rows the exact position matters.
    if n < 0 then .yes else if n == 0 || n == 1 then rewindNeeds p
    else if p == .before then .no else .positionDependent
  | .relative n | .forward (some n) =>
    if n > 0 then .no else if n < 0 then .yes else
    if move || p == .before || p == .after then .no else if p == .onRow then .yes else .positionDependent
  | .backward (some n) => if n < 0 || (n == 0 && move) then .no else .yes

/-- PostgreSQL 16 DoPortalRunFetch can rewind if the offset is at
most half of portalPos. Otherwise it scans backward when the desired
row is at or before the current one, counting the end marker. -/
def rewindsOrBacksUp (rowsRead target : Nat) (atEnd : Bool) : Prop :=
  (rowsRead ≠ 0 ∨ atEnd = true) ∧
    (target - 1 ≤ rowsRead / 2 ∨ rowsRead ≥ 9223372036854775807 ∨
     target ≤ rowsRead + if atEnd then 1 else 0)

theorem absolute_threshold (read target : Nat) (atEnd : Bool)
    (positive : 0 < target) (representable : target ≤ 2147483647) :
    rewindsOrBacksUp read target atEnd ↔ target ≤ read + if atEnd then 1 else 0 := by
  cases atEnd <;> simp [rewindsOrBacksUp] <;> omega

def absoluteNeed (k target : Nat) : BackwardScan := if target ≤ k then .yes else .no

theorem absoluteNeed_correct (read target : Nat) (atEnd : Bool)
    (positive : 0 < target) (representable : target ≤ 2147483647) :
    absoluteNeed (read + if atEnd then 1 else 0) target = .yes ↔
      rewindsOrBacksUp read target atEnd := by
  rw [absolute_threshold read target atEnd positive representable]
  simp [absoluteNeed]

/-- A bounded result limits the current ordinal, even at the end
marker. On a row, the marker itself can be excluded. -/
theorem above_ceiling (size cap k target : Nat) (onRow : Bool) (limited : size ≤ cap)
    (located : k ≤ size + if onRow then 0 else 1)
    (beyond : cap + (if onRow then 0 else 1) < target) :
    absoluteNeed k target = .no := by
  unfold absoluteNeed
  split <;> first | rfl | omega

/-- An end marker is at least one past the guaranteed minimum. In
particular, any nonempty result forces ABSOLUTE 2 to back up from there. -/
theorem end_rewind (h : Cardinality.Rows p size) (small : target ≤ p.lower + 1) :
    absoluteNeed (size + 1) target = .yes := by
  have := h.lower
  simp only [absoluteNeed]
  split <;> first | rfl | omega

theorem above_query {onRow : Bool} (h : Cardinality.Rows p size) (bound : p.upper = some cap)
    (located : k ≤ size + if onRow then 0 else 1)
    (beyond : cap + (if onRow then 0 else 1) < target) :
    absoluteNeed k target = .no :=
  above_ceiling size cap k target onRow (h.upper _ bound) located beyond

def Entry.scan (e : Entry) (move : Bool) (dir : CursorDirection) : BackwardScan :=
  match dir with
  | .absolute n =>
    if n > 0 then
      match e.ordinal? with
      | some k => absoluteNeed k n.toNat
      | none =>
        if e.positionLimit.any (· < n.toNat) then .no
        else if n == 1 && e.positionLimit.isSome then .yes
        else if e.ceiling.any (fun rows => rows + (if e.position == .onRow then 0 else 1) < n.toNat) then .no
        else if e.position == .after && n.toNat ≤ (Cardinality.plan e.declaration.query).lower + 1 then .yes
        else backwardScan move e.position dir
    else if n == 0 && e.positionLimit.isSome then .yes else backwardScan move e.position dir
  | .backward none => if e.positionLimit.isSome then .yes else backwardScan move e.position dir
  | _ => backwardScan move e.position dir

/-- For a positive count in the grammar's range, the scan requirement
computed from the observed ordinal agrees with DoPortalRunFetch. -/
theorem Entry.absolute_scan_iff (e : Entry) (move : Bool) (target read : Nat) (atEnd : Bool)
    (positive : 0 < target) (representable : target ≤ 2147483647)
    (rank : e.ordinal? = some (read + if atEnd then 1 else 0)) :
    e.scan move (.absolute target) = .yes ↔ rewindsOrBacksUp read target atEnd := by
  simpa [scan,rank,positive] using absoluteNeed_correct read target atEnd positive representable

def nextPosition (move : Bool) (p : Position) : CursorDirection → Position
  | .forward none => .after
  | .backward none => if move then .before else if p == .before then .before else .unknown
  | .absolute n => if n == 0 then .before else .unknown
  | .forward (some n) | .relative n =>
    if n == 0 || (n > 0 && p == .after) || (n < 0 && p == .before) then p else .unknown
  | .backward (some n) =>
    if n == 0 || (n < 0 && p == .after) || (n > 0 && p == .before) then p else .unknown

/-- Walking beyond either end stops there. An empty portal already
scanned to its end also has atStart set. A backward scan leaves it
there, whereas an explicit rewind resets the end flag. -/
def shiftOrdinal (size pos : Nat) (delta : Int) : Nat :=
  if size == 0 && pos != 0 then 1 else min (size + 1) ((pos : Int) + delta).toNat

def destination (size pos : Nat) (move : Bool) : CursorDirection → Nat
  | .forward none => size + 1
  | .backward none => if move then 0 else shiftOrdinal size pos (-Int.ofNat (size + 1))
  | .forward (some n) | .relative n => shiftOrdinal size pos n
  | .backward (some n) => shiftOrdinal size pos (-n)
  | .absolute n => if n < 0 then shiftOrdinal size (size + 1) n else min (size + 1) n.toNat

theorem destination_bounded (size pos : Nat) (move : Bool) (dir : CursorDirection) :
    destination size pos move dir ≤ size + 1 := by
  have shift (k : Nat) (n : Int) : shiftOrdinal size k n ≤ size + 1 := by
    unfold shiftOrdinal
    split
    · omega
    · exact Nat.min_le_left _ _
  match dir with
  | .forward none => exact Nat.le_refl _
  | .backward none =>
    simp only [destination]
    split
    · omega
    · apply shift
  | .forward (some _) | .relative _ | .backward (some _) => apply shift
  | .absolute _ =>
    simp only [destination]
    split
    · apply shift
    · exact Nat.min_le_left _ _

def Entry.atOrdinal (e : Entry) (size k : Nat) : Entry :=
  if k = 0 then {e with positionLimit := none, position := .before, rowNumber := none}
  else if k ≤ size then {e with positionLimit := none, position := .onRow, rowNumber := some k}
  else {e with positionLimit := none, position := .after, rowNumber := none}

theorem Entry.atOrdinal_exact (e : Entry) (count : e.size? = some size) (bound : k ≤ size + 1) :
    (e.atOrdinal size k).ordinal? = some k := by
  unfold atOrdinal
  split
  · subst k; rfl
  split
  · rfl
  · have last : k = size + 1 := by omega
    change e.size?.map (· + 1) = some k
    rw [count,last]
    rfl

/-- With unknown cardinality a positive absolute fetch either reaches
its target or stops at an earlier end marker. A positive forward scan
adds at most its count to the previous upper bound. -/
def Entry.limitAfter (e : Entry) (dir : CursorDirection) : Option Nat :=
  let shifted := fun (delta : Int) =>
    if delta > 0 then (e.ordinal? <|> e.positionLimit).map (· + delta.toNat)
    else if delta == 0 then e.positionLimit else none
  match dir with
  | .absolute n => if n > 0 then some n.toNat else none
  | .relative n | .forward (some n) => shifted n
  | .backward (some n) => shifted (-n)
  | _ => none

theorem forward_bound (size pos cap : Nat) (delta : Int) (h : pos ≤ cap) (positive : delta > 0) :
    0 < shiftOrdinal size pos delta ∧ shiftOrdinal size pos delta ≤ cap + delta.toNat := by
  unfold shiftOrdinal
  split <;> omega

theorem absolute_bound (size pos : Nat) (move : Bool) (n : Int) (positive : n > 0) :
    0 < destination size pos move (.absolute n) ∧ destination size pos move (.absolute n) ≤ n.toNat := by
  simp only [destination]
  split <;> omega

theorem bounded_scan (k cap target : Nat) (lower : 0 < k) (upper : k ≤ cap) :
    (cap < target → absoluteNeed k target = .no) ∧ (target = 1 → absoluteNeed k target = .yes) := by
  simp only [absoluteNeed]
  split <;> simp_all <;> omega

theorem beyond_end (size cap pos : Nat) (move : Bool) (n : Int)
    (limited : size ≤ cap) (beyond : cap < n.toNat) :
    destination size pos move (.absolute n) = size + 1 := by
  simp only [destination]
  split <;> omega

def Entry.advance (e : Entry) (move : Bool) (dir : CursorDirection) : Entry := Id.run do
  if let some rows := e.size? then
    if let some k := e.ordinal? then return e.atOrdinal rows (destination rows k move dir)
    if let .absolute n := dir then return e.atOrdinal rows (destination rows 0 move (.absolute n))
  if let .absolute n := dir then
    if (maximumRows e.declaration.query).any (· < n.toNat) then
      return {e with position := .after, rowNumber := none, positionLimit := none}
  let p := nextPosition move e.position dir
  return {e with
    position := p
    rowNumber := if p == .onRow then e.rowNumber else none
    positionLimit := if p == .unknown then e.limitAfter dir else none}

theorem Entry.advance_exact (e : Entry) (count : e.size? = some size) (start : e.ordinal? = some k)
    (move : Bool) (dir : CursorDirection) :
    (e.advance move dir).ordinal? = some (destination size k move dir) := by
  simpa [advance,count,start] using e.atOrdinal_exact count (destination_bounded size k move dir)

/-- An unmeasured portal retains enough evidence after absolute
positioning to decide a later strictly increasing absolute request. -/
theorem Entry.increasing_forward (e : Entry) (unknown : e.size? = none)
    (move nextMove : Bool) (a b : Nat) (pos : 0 < a) (larger : a < b) :
    (e.advance move (.absolute a)).scan nextMove (.absolute b) = .no := by
  have same : (Position.unknown == Position.unknown) = true := rfl
  by_cases past : (maximumRows e.declaration.query).any (· < a) = true
  · obtain ⟨cap,h,lt⟩ : ∃ k, maximumRows e.declaration.query = some k ∧ k < a := by
      cases h : maximumRows e.declaration.query <;> simp_all
    have bound : cap + 1 < b := by omega
    unfold size? at unknown
    simp [advance,size?,unknown,scan,ordinal?,ceiling,h,lt,bound,Nat.lt_trans pos larger,
      show (Position.after == Position.onRow) = false from rfl]
  · simp [same,advance,unknown,nextPosition,limitAfter,scan,ordinal?,pos, Nat.ne_of_gt pos,
      Nat.lt_trans pos larger, larger,past]

def countValid : CursorDirection → Bool
  | .forward none | .backward none => true
  | .forward (some n) | .backward (some n) | .absolute n | .relative n => n.natAbs ≤ 2147483647

theorem selectIntoExcluded (h : d.into = some target) :
    ¬ DefinitionValid profile catalog params d output := fun valid => by simp_all [valid.noInto]

def opened (s : State) (d : CursorDeclaration) (params : SelectContract.ParameterEnv) (output : List OutputColumn) : State :=
  {s with cursors := ⟨d, params, output, .before, declaredScroll d, s.transaction == .idle, none, none, none⟩ :: s.cursors}

def advanced (s : State) (e : Entry) (move : Bool) (d : CursorDirection) : State :=
  {s with cursors := s.cursors.map fun x => if x.declaration.name == e.declaration.name then
    x.advance move d else x}

def closed (s : State) (name : Option Name) : State :=
  {s with cursors := match name with
    | none => []
    | some n => s.cursors.filter (fun e => e.declaration.name != n)}

/-- Model the ordinary end of a top-level transaction. Earlier committed
holdable cursors survive rollback; a new WITH HOLD cursor survives commit. -/
def finishTransaction (s : State) (commit : Bool) (defaultReadOnly : Bool := false) : State :=
  {transaction := .idle, readOnly := defaultReadOnly, cursors := s.cursors.filterMap fun e =>
    if e.committed || (commit && s.transaction == .active && held e.declaration) then some {e with committed := true} else none}

inductive Transition (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (s : State) :
    CursorCommand → State → List OutputColumn → Prop where
  | declare (query : DefinitionValid profile catalog params d output) (fresh : named s d.name = [])
      (transaction : s.transaction = .active ∨ held d = true)
      (locking : s.readOnly = false ∨ (topRowLock? d.query = some false ∧ readOnlyShape d.query = true)) :
      Transition profile catalog params s (.declare d) (opened s d params output) []
  | fetch (binding : named s n = [e]) (count : countValid d = true)
      (scan : e.scan move d = .no ∨ e.scrollable = some true) :
      Transition profile catalog params s (.fetch move d n) (advanced s e move d) (if move then [] else e.output)
  | close (binding : named s n = [e]) : Transition profile catalog params s (.close (some n)) (closed s (some n)) []
  | closeAll : Transition profile catalog params s (.close none) (closed s none) []

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (environment : Option State) (cmd : CursorCommand) where
  before : State
  supplied : environment = some before
  after : State
  output : List OutputColumn
  live : before.transaction ≠ .failed
  validBefore : StateValid profile catalog before
  transition : Transition profile catalog params before cmd after output
  validAfter : StateValid profile catalog after

end SQLean.CursorContract
