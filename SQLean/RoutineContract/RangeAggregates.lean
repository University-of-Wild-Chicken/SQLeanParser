import SQLean.RoutineContract.RangeGrouping
import SQLean.AggregateContract.Spec

/-! Scalar aggregates over a polymorphic function in FROM. Arguments
and FILTER predicates belong to the input namespace. Only targets
outside aggregate calls have to be covered by the grouping keys. -/
namespace SQLean.RoutineContract.RangeAggregates
open Advanced SelectContract RangeProjection RangeOrder
open NamedArguments (AggregateArg AggregateTarget aggregateTarget?)
open Lean (Json toJson)

inductive Input (s : Source) : AggregateArg → Option OutputColumn → Prop where
  | star : Input s .star none
  | arg (typed : Typed s t col) : Input s (.arg fn t d) (some col)

inductive InvalidInput (s : Source) : AggregateArg → String → Prop where
  | arg (failed : Failed s t code) : InvalidInput s (.arg fn t d) code

theorem Input.unique (a : Input s x v) (b : Input s x w) : v = w := by
  cases a with
  | star => cases b; rfl
  | arg ha => cases b with | arg hb => rw [ha.unique hb]

theorem InvalidInput.excludes (bad : InvalidInput s x code) : ¬ Input s x v := by
  intro ok
  cases bad with | arg e => cases ok with | arg t => exact e.excludes t

inductive Argument (s : Source) (a : AggregateArg) where
  | ok (v : Option OutputColumn) (typed : Input s a v)
  | error (code : String) (bad : InvalidInput s a code)

def argument? (s : Source) : (a : AggregateArg) → Option (Argument s a)
  | .star => some (.ok none .star)
  | .arg _ t _ => do
    match ← infer? s t with
    | .yes col typed => return .ok (some col) (.arg typed)
    | .no code bad => return .error code (.arg bad)

def output (fn : AggregateFn) (col : OutputColumn) (base : ScalarType) : OutputColumn :=
  ⟨AggregateContract.name fn, ⟨base, fn != .count⟩, if base.collatable then col.collation else none⟩

/-- A missing positive entry in the scalar signature table is not a
refutation. For example, arrays also have polymorphic MIN and MAX.
Only claim undefined functions for an independently closed input. -/
def missing (fn : AggregateFn) (base : ScalarType) : Bool :=
  match fn with
  | .count => false
  | .min | .max => base == .bool
  | .avg | .sum => base == .bool || base == .text || base.isArray

def sortableArg (s : Source) (c : OutputColumn) : Bool :=
  sortable ⟨false,s,[],[],rfl⟩ c

def lookup? (s : Source) : AggregateArg → Option OutputColumn → Option (Except String OutputColumn)
  | .star, none => some (.ok AggregateContract.countColumn)
  | .arg fn _ distinct, some col => do
    match aggregateSignature fn col.type.base with
    | some t =>
      guard (!distinct || sortableArg s col)
      return .ok (output fn col t)
    | none =>
      guard (missing fn col.type.base)
      return .error "42883"
  | _, _ => none

theorem count_type (ok : lookup? s (.arg .count arg d) (some col) = some (.ok v)) :
    v.type = ⟨.int64,false⟩ := by
  simp [lookup?,aggregateSignature,Option.bind_eq_some_iff] at ok
  rw [← ok.2]; rfl

theorem signature (ok : lookup? s (.arg fn arg d) (some col) = some (.ok v)) :
    aggregateSignature fn col.type.base = some v.type.base ∧
    (d = true → sortableArg s col = true) := by
  cases sig : aggregateSignature fn col.type.base with
  | none => simp [lookup?,sig,Option.bind_eq_some_iff] at ok
  | some base =>
    simp [lookup?,sig,Option.bind_eq_some_iff] at ok
    rw [← ok.2]
    refine ⟨rfl,?_⟩
    intro yes
    by_cases h : sortableArg s col = true
    · exact h
    · simp [guard,yes,h] at ok

inductive Stage where
  | argument | filter | signature | projection | group | aggregateKey | ungrouped | width | bound
  deriving DecidableEq, BEq

inductive Valid (s : Source) (a : AggregateTarget) : OutputColumn → Prop where
  | resolved (arg : Input s a.arg v) (pred : RangeGrouping.Having s a.predicate)
      (instanceFound : lookup? s a.arg v = some (.ok c)) : Valid s a c

inductive Invalid (s : Source) (a : AggregateTarget) : Stage → String → Prop where
  | argument (bad : InvalidInput s a.arg code) : Invalid s a .argument code
  | filter (arg : Input s a.arg v) (bad : RangeGrouping.BadHaving s a.predicate code) :
      Invalid s a .filter code
  | signature (arg : Input s a.arg v) (pred : RangeGrouping.Having s a.predicate)
      (missing : lookup? s a.arg v = some (.error code)) : Invalid s a .signature code

theorem Valid.unique (a : Valid s t c) (b : Valid s t other) : c = other := by
  cases a with
  | resolved x _ h =>
    cases b with
    | resolved y _ g =>
      rw [x.unique y] at h
      exact Except.ok.inj (Option.some.inj (h.symm.trans g))

theorem Invalid.excludes (bad : Invalid s t stage code) : ¬ Valid s t col := by
  rintro ⟨arg,pred,h⟩
  cases bad with
  | argument err => exact err.excludes arg
  | filter _ err => exact err.excludes pred
  | signature a _ err => rw [a.unique arg,h] at err; cases err

theorem InvalidInput.unique (a : InvalidInput s x code) (b : InvalidInput s x state) : code = state := by
  cases a with | arg f => cases b with | arg g => exact f.unique g

theorem Invalid.unique (a : Invalid s t stage code) (b : Invalid s t other state) :
    stage = other ∧ code = state := by
  cases a with
  | argument bad =>
    cases b with
    | argument alsoBad => exact ⟨rfl,bad.unique alsoBad⟩
    | filter ok _ | signature ok _ _ => exact False.elim (bad.excludes ok)
  | filter arg bad =>
    cases b with
    | argument e => exact False.elim (e.excludes arg)
    | filter _ e => exact ⟨rfl,bad.unique e⟩
    | signature _ ok _ => exact False.elim (bad.excludes ok)
  | signature arg pred miss =>
    cases b with
    | argument e => exact False.elim (e.excludes arg)
    | filter _ e => exact False.elim (e.excludes pred)
    | signature arg' _ miss' =>
      rw [arg.unique arg'] at miss
      exact ⟨rfl,Except.error.inj (Option.some.inj (miss.symm.trans miss'))⟩

inductive Answer (s : Source) (a : AggregateTarget) where
  | ok (c : OutputColumn) (valid : Valid s a c)
  | error (stage : Stage) (code : String) (failure : Invalid s a stage code)

def resolve? (s : Source) (a : AggregateTarget) : Option (Answer s a) := do
  match ← argument? s a.arg with
  | .error code bad => return .error .argument code (.argument bad)
  | .ok v arg =>
    match ← RangeGrouping.checkHaving? s a.predicate with
    | .error code bad => return .error .filter code (.filter arg bad)
    | .ok pred =>
      match h : lookup? s a.arg v with
      | none => none
      | some (.ok c) => return .ok c (.resolved arg pred h)
      | some (.error code) => return .error .signature code (.signature arg pred h)

/-- Opaque here denotes an aggregate, never a guessed expression.
Require a known identity for every ordinary projected expression. -/
inductive Target (s : Source) (item : Advanced.SelectItem) :
    List OutputColumn → List Origin → Prop where
  | projected (plain : aggregateTarget? item = none) (ok : Projects s [item] cols)
      (known : Origin.opaque ∉ expand s item) : Target s item cols (expand s item)
  | aggregated (parsed : aggregateTarget? item = some t) (ok : Valid s t col) :
      Target s item [{col with name := t.label.getD col.name}] [.opaque]

theorem Target.unique (a : Target s x cols os) (b : Target s x out ids) :
    cols = out ∧ os = ids := by
  cases a with
  | projected h ok _ =>
    cases b with
    | projected _ k _ => exact ⟨ok.unique k,rfl⟩
    | aggregated g _ => cases h.symm.trans g
  | aggregated h ok =>
    cases b with
    | projected g _ _ => cases h.symm.trans g
    | aggregated g k =>
      cases Option.some.inj (h.symm.trans g)
      rw [ok.unique k]
      exact ⟨rfl,rfl⟩

inductive Failure (s : Source) (item : Advanced.SelectItem) : Stage → String → Prop where
  | projected (plain : aggregateTarget? item = none) (bad : Refutation s [item] pos code) :
      Failure s item .projection code
  | aggregated (parsed : aggregateTarget? item = some t) (bad : Invalid s t stage code) :
      Failure s item stage code

theorem Failure.excludes (bad : Failure s x stage code) : ¬ Target s x cols os := by
  intro valid
  cases bad with
  | projected h bad =>
    cases valid with
    | projected _ ok _ => exact bad.excludes ok
    | aggregated g _ => cases h.symm.trans g
  | aggregated h bad =>
    cases valid with
    | projected g _ _ => cases h.symm.trans g
    | aggregated g ok =>
      cases Option.some.inj (h.symm.trans g)
      exact bad.excludes ok

theorem Failure.unique (a : Failure s x stage code) (b : Failure s x other state) :
    stage = other ∧ code = state := by
  cases a with
  | projected h bad =>
    cases b with
    | projected _ next => exact ⟨rfl,bad.diagnostic next⟩
    | aggregated g _ => cases h.symm.trans g
  | aggregated h bad =>
    cases b with
    | projected g _ => cases h.symm.trans g
    | aggregated g next =>
      cases Option.some.inj (h.symm.trans g)
      exact bad.unique next

inductive Targets (s : Source) : List Advanced.SelectItem → List OutputColumn → List Origin → Prop where
  | nil : Targets s [] [] []
  | cons (head : Target s x cs os) (rest : Targets s xs cols ids) :
      Targets s (x :: xs) (cs ++ cols) (os ++ ids)

theorem Targets.aligned (h : Targets s xs cols ids) : ids.length = cols.length := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | projected _ ok _ =>
      have eq := RangeOrder.expanded ok
      simp at eq
      simp [ih,eq]
    | aggregated => simp [ih]

theorem Targets.unique (a : Targets s xs cols os) (b : Targets s xs out ids) :
    cols = out ∧ os = ids := by
  induction a generalizing out ids with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | cons head _ ih =>
    cases b with
    | cons x rest =>
      rw [(head.unique x).1,(head.unique x).2,(ih rest).1,(ih rest).2]
      exact ⟨rfl,rfl⟩

inductive First (s : Source) : List Advanced.SelectItem → Nat → Stage → String → Prop where
  | here (bad : Failure s x stage code) : First s (x :: xs) 0 stage code
  | later (head : Target s x cols os) (rest : First s xs i stage code) :
      First s (x :: xs) (i+1) stage code

theorem First.excludes (bad : First s xs i stage code) : ¬ Targets s xs cols os := by
  intro ok
  induction bad generalizing cols os with
  | here err => cases ok with | cons head => exact err.excludes head
  | later _ _ ih => cases ok with | cons _ rest => exact ih rest

theorem First.unique (a : First s xs i stage code) (b : First s xs j other state) :
    i = j ∧ stage = other ∧ code = state := by
  induction a generalizing j with
  | here err =>
    cases b with
    | here next => exact ⟨rfl,err.unique next⟩
    | later ok _ => exact False.elim (err.excludes ok)
  | later ok _ ih =>
    cases b with
    | here err => exact False.elim (err.excludes ok)
    | later _ rest => exact ⟨congrArg Nat.succ (ih rest).1,(ih rest).2⟩

inductive Cell (s : Source) (item : Advanced.SelectItem) where
  | ok (cols : List OutputColumn) (os : List Origin) (ok : Target s item cols os)
  | error (stage : Stage) (code : String) (bad : Failure s item stage code)

def cell? (s : Source) (item : Advanced.SelectItem) : Option (Cell s item) := do
  match h : aggregateTarget? item with
  | some t =>
    match ← resolve? s t with
    | .ok _ ok => return .ok _ _ (.aggregated h ok)
    | .error stage code bad => return .error stage code (.aggregated h bad)
  | none =>
    match ← RangeProjection.decide? s [item] with
    | .failed _ code bad => return .error .projection code (.projected h bad)
    | .bound cols ok =>
      if known : Origin.opaque ∉ expand s item then return .ok cols _ (.projected h ok known)
      none

inductive Selection (s : Source) (items : List Advanced.SelectItem) where
  | ok (cols : List OutputColumn) (os : List Origin) (ok : Targets s items cols os)
  | error (idx : Nat) (stage : Stage) (code : String) (bad : First s items idx stage code)

def select? (s : Source) : (items : List Advanced.SelectItem) → Option (Selection s items)
  | [] => some (.ok [] [] .nil)
  | item :: rest => do
    match ← cell? s item with
    | .error stage code bad => return .error 0 stage code (.here bad)
    | .ok cols os head =>
      match ← select? s rest with
      | .ok out ids tail => return .ok (cols ++ out) (os ++ ids) (.cons head tail)
      | .error i stage code bad => return .error (i+1) stage code (.later head bad)

open RangeGrouping (Groups lookup covered Covered)

/-- A label or ordinal referencing an aggregate is rejected before
looking up the next key. An opaque input expression is left open. -/
inductive KeyFailure (c : Context) : History → List Advanced.Expr → Nat → Stage → String → Prop where
  | denied (err : Denied (lookup c e) h e code) : KeyFailure c h (e :: es) 0 .group code
  | aggregated (bound : Bound (lookup c e) h e k) (out : k.index.isSome)
      (isAgg : k.identity = .opaque) : KeyFailure c h (e :: es) 0 .aggregateKey "42803"
  | later (bound : Bound (lookup c e) h e k) (ok : k.identity ≠ .opaque)
      (bad : KeyFailure c (k.advance h) es i stage code) :
      KeyFailure c h (e :: es) (i+1) stage code

theorem KeyFailure.excludes (bad : KeyFailure c h es i stage code) (bound : Groups c h es ks)
    (known : ∀ k ∈ ks, k.identity ≠ .opaque) : False := by
  induction bad generalizing ks with
  | denied err => cases bound with | cons head => exact err.excludes head.found
  | aggregated ok _ isAgg =>
    cases bound with
    | cons x =>
      cases ok.found.unique x.found
      exact known _ (by simp) isAgg
  | later ok _ _ ih =>
    cases bound with
    | cons head tail =>
      cases ok.found.unique head.found
      exact ih tail (fun k m => known k (by simp [m]))

inductive Binding (c : Context) (h : History) (es : List Advanced.Expr) where
  | ok (ks : List Key) (proof : Groups c h es ks) (known : ∀ k ∈ ks, k.identity ≠ .opaque)
  | error (i : Nat) (stage : Stage) (code : String) (err : KeyFailure c h es i stage code)

def bind? (c : Context) (h : History) :
    (es : List Advanced.Expr) → Option (Binding c h es)
  | [] => some (.ok [] .nil (by simp))
  | e :: es => do
    match ← RangeOrder.decide? (lookup c e) h e with
    | .no code denied => return .error 0 .group code (.denied denied)
    | .yes k head =>
      if agg : k.identity = .opaque then
        if selected : k.index.isSome then return .error 0 .aggregateKey "42803" (.aggregated head selected agg)
        none
      else
        match ← bind? c (k.advance h) es with
        | .error i stage code bad => return .error (i+1) stage code (.later head agg bad)
        | .ok ks bound known =>
          return .ok (k :: ks) (.cons head bound) (by simp [agg]; exact known)

structure Request where
  items : List Advanced.SelectItem
  groups : List Advanced.Expr

def request? (tree : Advanced.Statement) : Option Request := do
  let q ← NamedArguments.rangeQuery? tree
  let .select s := q.body | none
  guard (NamedArguments.aggregates s)
  return ⟨s.items,← NamedArguments.flatGroup? s.groupBy⟩

def context (p : Targets s items cols ids) : Context :=
  ⟨false,s,cols,ids,p.aligned⟩

structure Outcome where
  stage : Stage
  state : Option String
  index : Option Nat := none
  columns : List OutputColumn := []
  calls : List Nat := []
  groups : List Nat := []
  width : Nat := 0

def ordinary (ids : List Origin) := ids.filter (· != .opaque)

def Accepted (c : Context) (ks : List Key) : Prop :=
  (∀ e ∈ ordinary c.origins, Covered (ks.map Key.identity) e) ∧
    (RangeDistinctOn.targets c [] ks).length ≤ 1664

def finish (c : Context) (ks : List Key) : Outcome :=
  let allTargets := RangeDistinctOn.targets c [] ks
  if !(ordinary c.origins).all (covered (ks.map Key.identity)) then ⟨.ungrouped,some "42803",none,[],[],[],0⟩
  else if allTargets.length > 1664 then ⟨.width,some "54011",none,[],[],[],0⟩
  else
    let calls := c.origins.zipIdx.filterMap (fun p => if p.1 == .opaque then some p.2 else none)
    ⟨.bound,none,none,c.output,calls,ks.map (RangeDistinctOn.ref allTargets),allTargets.length⟩

theorem finish_correct (c : Context) (ks : List Key) : (finish c ks).state = none ↔ Accepted c ks := by
  have h : (ordinary c.origins).all (covered (ks.map Key.identity)) = true ↔
      ∀ e ∈ ordinary c.origins, Covered (ks.map Key.identity) e := by
    simp only [List.all_eq_true,RangeGrouping.covered_iff]
  unfold Accepted
  rw [← h]
  cases hs : (ordinary c.origins).all (covered (ks.map Key.identity)) <;> simp [finish,hs]
  split <;> simp_all

inductive Result (s : Source) (q : Request) where
  | targets (i : Nat) (stage : Stage) (code : String) (bad : First s q.items i stage code)
  | keys (proj : Targets s q.items cols ids) (i : Nat) (stage : Stage) (code : String)
      (bad : KeyFailure (context proj) [] q.groups i stage code)
  | done (proj : Targets s q.items cols ids) (ks : List Key)
      (bound : Groups (context proj) [] q.groups ks) (known : ∀ k ∈ ks, k.identity ≠ .opaque)

def Result.outcome : Result s q → Outcome
  | .targets i stage code _ | .keys _ i stage code _ => {stage,state := some code,index := some i}
  | .done proj ks _ _ => finish (context proj) ks

/-- Success is equivalent to a typed projection and group keys covering
all nonaggregate outputs, including every expanded star column. -/
theorem Result.correct (r : Result s q) :
    r.outcome.state = none ↔ ∃ cols ids, ∃ proj : Targets s q.items cols ids, ∃ ks,
      Groups (context proj) [] q.groups ks ∧ (∀ k ∈ ks, k.identity ≠ .opaque) ∧ Accepted (context proj) ks := by
  constructor
  · intro eq
    cases r with
    | targets | keys => contradiction
    | done proj ks bound known => exact ⟨_,_,proj,ks,bound,known,(finish_correct ..).mp eq⟩
  · rintro ⟨cols,ids,proj,ks,bound,known,ok⟩
    cases r with
    | targets _ _ _ bad => exact False.elim (bad.excludes proj)
    | keys other _ _ _ bad =>
      obtain ⟨rfl,rfl⟩ := proj.unique other
      exact False.elim (bad.excludes bound known)
    | done other _ keys _ =>
      obtain ⟨rfl,rfl⟩ := proj.unique other
      cases bound.unique keys
      exact (finish_correct ..).mpr ok

def resolveList? (s : Source) (q : Request) : Option (Result s q) := do
  match ← select? s q.items with
  | .error i stage code bad => return .targets i stage code bad
  | .ok _ _ proj =>
    match ← bind? (context proj) [] q.groups with
    | .error i stage code bad => return .keys proj i stage code bad
    | .ok ks bound known => return .done proj ks bound known

structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  scope : Source
  seen : visible = some scope
  request : Request
  written : request? tree = some request
  result : Result scope request

def check? (tree : Advanced.Statement) (visible : Option Source) :
    Option (Certificate tree visible) := do
  let some ⟨q,h⟩ := (request? tree).attach | none
  let some ⟨s,v⟩ := visible.attach | none
  return ⟨s,v,q,h,← resolveList? s q⟩

theorem KeyFailure.first (a : KeyFailure c h es i stage code) (b : KeyFailure c h es j other state) :
    i = j ∧ stage = other ∧ code = state := by
  induction a generalizing j with
  | denied bad =>
    cases b with
    | denied err => exact ⟨rfl,rfl,bad.unique err⟩
    | aggregated x _ _ | later x _ _ => exact False.elim (bad.excludes x.found)
  | aggregated x _ agg =>
    cases b with
    | denied err => exact False.elim (err.excludes x.found)
    | aggregated => exact ⟨rfl,rfl,rfl⟩
    | later y ok _ => cases x.found.unique y.found; contradiction
  | later x ok _ ih =>
    cases b with
    | denied err => exact False.elim (err.excludes x.found)
    | aggregated y _ _ => cases x.found.unique y.found; contradiction
    | later y _ rest =>
      cases x.found.unique y.found
      exact ⟨congrArg Nat.succ (ih rest).1,(ih rest).2⟩

theorem Result.agree (a b : Result s q) : a.outcome = b.outcome := by
  cases a with
  | targets _ _ _ bad =>
    cases b with
    | targets _ _ _ err => obtain ⟨rfl,rfl,rfl⟩ := bad.unique err; rfl
    | keys proj _ _ _ _ | done proj _ _ _ => exact False.elim (bad.excludes proj)
  | keys proj _ _ _ bad =>
    cases b with
    | targets _ _ _ err => exact False.elim (err.excludes proj)
    | keys other _ _ _ err =>
      obtain ⟨rfl,rfl⟩ := proj.unique other
      obtain ⟨rfl,rfl,rfl⟩ := bad.first err
      rfl
    | done other _ bound known =>
      obtain ⟨rfl,rfl⟩ := proj.unique other
      exact False.elim (bad.excludes bound known)
  | done proj _ bound known =>
    cases b with
    | targets _ _ _ err => exact False.elim (err.excludes proj)
    | keys other _ _ _ err =>
      obtain ⟨rfl,rfl⟩ := proj.unique other
      exact False.elim (err.excludes bound known)
    | done other _ second _ =>
      obtain ⟨rfl,rfl⟩ := proj.unique other
      cases bound.unique second
      rfl

theorem Certificate.agree (a b : Certificate tree visible) :
    a.result.outcome = b.result.outcome := by
  rcases a with ⟨_,x,_,y,first⟩
  rcases b with ⟨_,v,_,w,second⟩
  cases Option.some.inj (x.symm.trans v)
  cases Option.some.inj (y.symm.trans w)
  exact first.agree second

private theorem position (g : Groups c h es ks) (member : k ∈ ks) :
    match k.index with
    | some i => i < c.output.length
    | none => k.site = .input := by
  induction g with
  | nil => contradiction
  | @cons e seen key _ _ x _ ih =>
    rcases List.mem_cons.mp member with rfl|rest
    · have limit : (lookup c e).output.length ≤ c.output.length := by
        unfold lookup
        split
        · split <;> simp
        · exact Nat.le_refl _
      have pos := x.found.position
      split <;> rename_i eq <;> rw [eq] at pos
      · exact Nat.lt_of_lt_of_le pos limit
      · exact pos
    · exact ih rest

theorem group_ref_in_bounds (bound : Groups c h es ks) (known : ∀ x ∈ ks, x.identity ≠ .opaque)
    (member : k ∈ ks) :
    RangeDistinctOn.ref (RangeDistinctOn.targets c [] ks) k <
      (RangeDistinctOn.targets c [] ks).length := by
  have pos := position bound member
  unfold RangeDistinctOn.ref
  cases eq : k.index with
  | some i =>
    rw [eq] at pos
    simp only [Option.getD_some,RangeDistinctOn.width]
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  | none =>
    rw [eq] at pos
    change k.site = .input at pos
    simp only [Option.getD_none,List.idxOf_lt_length_iff,RangeDistinctOn.targets,List.mem_append]
    by_cases visible : k.identity ∈ c.origins
    · exact .inl visible
    · right
      simp only [List.nil_append,hiddenOrigins,List.mem_eraseDups,List.mem_filterMap]
      exact ⟨k,member,by simp [pos,known k member,visible]; rfl⟩

def Certificate.issue (cert : Certificate tree visible) : Option Diagnostic :=
  cert.result.outcome.state.map fun code =>
    ⟨"postgresql." ++ code,"Invalid aggregate target or grouping over a function range"⟩

private def stageName : Stage → String
  | .argument => "argument" | .filter => "filter" | .signature => "signature"
  | .projection => "projection" | .group => "group" | .aggregateKey => "aggregateKey"
  | .ungrouped => "ungrouped" | .width => "width" | .bound => "bound"

private def column (c : OutputColumn) : Json :=
  let t := if c.type.base == .catalogAtom .anonymousRecord then "record"
    else UnknownArguments.label c.type.base.unmodified
  Json.mkObj [("name",toJson c.name),("type",toJson t),("nullable",toJson c.type.nullable)]

def Certificate.report (cert : Certificate tree visible) : Json :=
  let o := cert.result.outcome
  Json.mkObj ([("stage",toJson (stageName o.stage))] ++
    o.state.toList.map (fun state => ("sqlstate",toJson state)) ++
    o.index.toList.map (fun i => ("index",toJson i)) ++
    if o.stage == .bound then [("columns",toJson (o.columns.map column)),
      ("aggregateTargets",toJson o.calls),("groupTargets",toJson o.groups),
      ("width",toJson o.width)] else [])

def conditions := [
  "Only stock PostgreSQL 16 aggregate signatures, casts, comparisons and collations are visible.",
  "Grouping checks the projected row type. Aggregate values, transition-state overflow and resource limits remain external. FILTER does not suppress the function scan."]

end SQLean.RoutineContract.RangeAggregates
