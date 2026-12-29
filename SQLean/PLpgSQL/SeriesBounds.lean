import SQLean.PLpgSQL.SeriesPlanning

/-! Prove stream decisions from partial observations. A concrete limit can
rule out every callback. Conversely, a nonempty complete callback trace
can fix every projected row without determining a unique limit. A failing
sequence loop may expose a short trace even with billions of iterations
in its written range. -/
namespace SQLean.PLpgSQL.SeriesBounds
open Advanced SelectContract StreamTransfer
open Lean (Json toJson)

theorem bytea_excluded (t : ScalarType) :
    exact ⟨.bytea,t⟩ = false ∧ compatible ⟨.bytea,t⟩ = false := by
  exact ⟨rfl,rfl⟩

def span (lo hi : Int) := (hi - lo + 1).toNat

def indices (lo : Int) (n : Nat) :=
  (List.range n).map fun (i : Nat) => lo + (i : Int)

def count (start : Nat) (lim : Option Int) :=
  (lim.map fun n => span (-(start : Int)) n).getD 0

def keys (start divisor : Nat) (lim : Option Int) :=
  (indices (-(start : Int)) (count start lim)).filter fun i => i % (divisor : Int) == 0

theorem mem_keys : i ∈ keys a d (some n) ↔ -(a : Int) ≤ i ∧ i ≤ n ∧ i % (d : Int) = 0 := by
  simp only [keys,indices,count,span,Option.map_some,Option.getD_some,
    List.mem_filter,List.mem_map,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨⟨j,h,rfl⟩,div⟩
    exact ⟨by omega,by omega,div⟩
  · rintro ⟨lo,hi,div⟩
    exact ⟨⟨(i + (a : Int)).toNat,by omega,by omega⟩,div⟩

/-- First integer selected by the modulo predicate, starting at -a. -/
def first (a d : Nat) := -((a : Int) / (d : Int) * (d : Int))

theorem first_iff (pos : 0 < d) :
    keys a d (some n) = [] ↔ n < first a d := by
  have positive := Int.natCast_pos.mpr pos
  constructor
  · intro empty
    apply Decidable.byContradiction
    intro ge
    have incl : first a d ∈ keys a d (some n) := by
      apply mem_keys.mpr
      have small := Int.ediv_mul_le (a : Int) (show (d : Int) ≠ 0 by omega)
      exact ⟨by unfold first; omega,by omega,
        Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_mul_left _ _))⟩
    simp [empty] at incl
  · intro before
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hit
    obtain ⟨low,high,rem⟩ := mem_keys.mp hit
    have bound := Int.ediv_le_ediv (a := -i) (b := (a : Int)) positive (by omega)
    have mul := Int.mul_le_mul_of_nonneg_right bound (Int.le_of_lt positive)
    rw [Int.ediv_mul_cancel (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero rem))] at mul
    unfold first at before
    omega

def empty (a d : Nat) (lim : Option Int) := lim.all (fun n => decide (n < first a d))

theorem empty_iff (pos : 0 < d) : empty a d lim = true ↔ keys a d lim = [] := by
  cases lim with
  | none => exact iff_of_true rfl rfl
  | some n => simp [empty,first_iff pos]

/-- No callback trace is needed for this case. Every admitted completion
has an empty trace even if the descriptor fails on a nonempty range. -/
theorem silent (pos : 0 < d)
    (h : SeriesPlanning.decideMap cs cols (empty a d lim) = some decision) :
    project cs cols (keys a d lim) calls = some result ↔ calls = [] ∧ result = decision.result :=
  SeriesPlanning.completion h (empty_iff pos).mp

private theorem ordered (le : count a x ≤ count a y) :
    (keys a d x).Sublist (keys a d y) :=
  List.Sublist.filter _ (List.Sublist.map _ (List.range_sublist.mpr le))

theorem same_keys (eq : (keys a d x).length = (keys a d y).length) :
    keys a d x = keys a d y := by
  rcases Nat.le_total (count a x) (count a y) with le | le
  · exact (ordered le).eq_of_length eq
  · exact ((ordered le).eq_of_length eq.symm).symm

/-- The limit need not be unique. The keys and output are unique among
all limits that realize the same complete successful observations. -/
theorem same_result
    (l : project cs cols (keys a d x) calls = some (.ok rows))
    (r : project cs cols (keys a d y) calls = some outcome) : outcome = .ok rows := by
  obtain ⟨t,res,fit,vals,_,_⟩ := successful_iff.mp l
  have prepared := prepared_iff.mpr ⟨res,fit⟩
  have rr := r
  simp only [project,prepared] at rr
  split at rr
  next checked =>
    have rhs := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp checked).1
    have eq := congrArg List.length (vals.symm.trans rhs)
    simp only [List.length_map] at eq
    rw [← same_keys eq,l] at r
    exact Option.some.inj r.symm
  · contradiction

/-- Once nextval is exhausted, extending the range cannot change the
observations or the final physical sequence state. -/
theorem exhausted (h : (RowSequence.take m p).exhausted = true) (le : m ≤ n) :
    RowSequence.take n p = RowSequence.take m p := by
  induction m generalizing n p with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases step : RowSequence.next? p with
      | none => simp [RowSequence.take,step]
      | some v =>
        simp only [RowSequence.take,step,RowSequence.cons] at h ⊢
        rw [ih h (by omega)]

def early? (fits : Bool) (p : SequenceContract.Parameters) (limit : Nat) :
    Option (StreamTransfer.Outcome × RowSequence.Trace) := do
  if !fits then return run false [0] p
  guard (!p.cycle)
  let trace := RowSequence.take limit p
  guard trace.exhausted
  return (.error "2200H",trace)

/-- Lift the failure observed on a short prefix to the full Loop relation.
With an incompatible receiver only the first nextval is attempted. -/
theorem early_correct {xs : List Int} (h : early? fits p limit = some (outcome,trace))
    (enough : limit ≤ xs.length) (nonempty : xs ≠ []) :
    Loop fits xs p outcome trace := by
  apply loop_iff.mpr
  cases fits with
  | false =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change some (run false [0] p) = some (outcome,trace) at h
      rw [← Option.some.inj h]
      simp [run,attempts,deliver]
  | true =>
    simp [early?,guard,Option.bind_eq_some_iff,Alternative.failure] at h
    obtain ⟨_,stop,rfl,rfl⟩ := h
    simp [run,attempts,exhausted stop enough,stop]


/-- A nonempty trace gives one candidate upper bound, namely its final
key. It is checked against the full ordered projection before acceptance. -/
inductive Input where
  | limit (start divisor : Nat) (cs : List Candidate) (value : Option Int)
  | observed (start divisor : Nat) (cs : List Candidate) (last : Int) (calls : Observations)
  | lookup (lo hi : Int) (code : String)
  | sequence (lo hi : Int) (p : SequenceContract.Parameters)

inductive Decision where
  | plan (d : SeriesPlanning.Decision)
  | observed (rows : Rows)
  | lookup (code : String)
  | loop (outcome : StreamTransfer.Outcome) (trace : RowSequence.Trace)

def Decision.result : Decision → StreamTransfer.Outcome
  | .plan d => d.result
  | .observed rows => .ok rows
  | .lookup state => .error state
  | .loop out _ => out

def Decision.error (d : Decision) : Option String :=
  match d.result with
  | .error code => some code
  | _ => none

def Input.decide? (cols : List OutputColumn) : Input → Option Decision
  | .limit a d cs n => do
    guard (0 < d)
    return .plan (← SeriesPlanning.decideMap cs cols (empty a d n))
  | .observed a d cs last calls => do
    guard (count a (some last) ≤ 4096)
    let .ok rows ← project cs cols (keys a d (some last)) calls | none
    return .observed rows
  | .lookup lo hi state => do
    guard (lo ≤ hi)
    return .lookup state
  | .sequence lo hi p => do
    guard (4096 < span lo hi)
    let (out,t) ← early? (acceptsNext cols) p 4096
    return .loop out t

def Input.Sound (cols : List OutputColumn) : Input → Decision → Prop
  | .limit a d cs n, .plan decision =>
    ∀ calls result, project cs cols (keys a d n) calls = some result ↔
      calls = [] ∧ result = decision.result
  | .observed a d cs last calls, .observed rows =>
    project cs cols (keys a d (some last)) calls = some (.ok rows) ∧
      ∀ n result, project cs cols (keys a d n) calls = some result → result = .ok rows
  | .lookup lo hi code, .lookup state =>
    beforeNext false (indices lo (span lo hi)) code = .error state
  | .sequence lo hi p, .loop out trace =>
    Loop (acceptsNext cols) (indices lo (span lo hi)) p out trace
  | _,_ => False

theorem Input.sound {i : Input} (h : i.decide? cols = some decision) :
    i.Sound cols decision := by
  cases i with
  | limit a d cs n =>
    simp [decide?,guard,Alternative.failure,Option.bind_eq_some_iff] at h
    obtain ⟨pos,dec,chosen,rfl⟩ := h
    exact fun _ _ => silent (d := d) (by omega) chosen
  | observed a d cs last calls =>
    simp [decide?,guard,Alternative.failure,Option.bind_eq_some_iff] at h
    obtain ⟨_,result,projected,h⟩ := h
    cases result with
    | error => contradiction
    | ok rows =>
      simp at h
      subst decision
      exact ⟨projected,fun _ _ ok => same_result projected ok⟩
  | lookup lo hi code =>
    simp [decide?,guard,Alternative.failure,Option.bind_eq_some_iff] at h
    obtain ⟨bound,rfl⟩ := h
    have nonempty : indices lo (span lo hi) ≠ [] := by
      simp [indices,span]
      omega
    simp [Sound,beforeNext,nonempty]
  | sequence lo hi p =>
    simp [decide?,guard,Alternative.failure,Option.bind_eq_some_iff] at h
    obtain ⟨bound,_,_,step,rfl⟩ := h
    apply early_correct step
    · simp [indices]; omega
    · simp [indices]; omega

private def int4? (j : Json) : Option Int := do
  let i ← j.getInt?.toOption
  guard (j == toJson i && -2147483648 ≤ i && i ≤ 2147483647)
  return i

private def readTrace? (fn : Name) (a d : Nat) (src : Json) : Option Input := do
  let calls ← (src.getObjValAs? Observations "calls").toOption
  let (text,_) ← calls.getLast?
  let n ← text.toInt?
  guard (-2147483648 ≤ n && n ≤ 2147483647 && text == toString n)
  let fields ← src.getObj?.toOption
  let cs ← SeriesPlanning.candidates? fn (.obj (fields.erase "calls"))
  return .observed a d cs n calls

/-- An omitted trace, an omitted limit, and an explicitly empty trace
represent different observations. Complete invocations stay on the
ordinary row evaluator. -/
def read? (plan : BodyEffects.Stream) (target : Name) (doc : Json) : Option Input := do
  let o ← doc.getObj?.toOption
  guard (o.toList.all fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","routineInvocationArguments","routineInvocationNulls",
      "plpgsqlRowSource"].contains k)
  let source ← o.get? "plpgsqlRowSource"
  let args ← (o.get? "routineInvocationArguments").mapM fun v =>
    v.getArr?.toOption.map (·.toList)
  let nulls := o.get? "routineInvocationNulls"
  if let some values := args then
    guard (nulls.all (· == toJson (values.map (· == .null))))
  match plan with
  | .mapped t fn a d =>
    guard (t == target && RuntimeSQL.simpleIdentifier fn && fn != "generate_series")
    match args with
    | none =>
      guard (nulls.all (· == toJson [false]))
      readTrace? fn a d source
    | some [j] =>
      let cs ← SeriesPlanning.candidates? fn source
      let n ← if j == .null then pure none else (int4? j).map some
      return .limit a d cs n
    | _ => none
  | .sequence t seq =>
    guard (t == target && RuntimeSQL.simpleIdentifier seq)
    let some [x,y] := args | none
    let lo ← int4? x
    let hi ← int4? y
    guard (4096 < span lo hi)
    if let some state := lookup? seq source then return .lookup lo hi state
    return .sequence lo hi (← RowSequence.inputs? seq source)
  | _ => none


structure Certificate (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) where
  columns : List OutputColumn
  bound : tableRow? (catalog ++ types) none p.header.target = some columns
  context : ∃ ctx, RoutineContract.plContext? r catalog {compositeTypes := types} = some ctx ∧
    ctx.rowResult = some (.named columns) ∧ ctx.rowSet = p.header.many
  stream : BodyEffects.StreamProof r
  selected : p.use = .stream stream
  nonstrict : p.header.behavior.strict = false
  input : Input
  read : read? stream.plan p.header.target doc = some input
  decision : Decision
  derived : input.decide? columns = some decision

def check? {r : Routine} (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) :
    Option (Certificate p catalog types doc) := do
  guard (r.properties.isEmpty && p.header.many)
  match selected : p.use, strict : p.header.behavior.strict,
      bound : tableRow? (catalog ++ types) none p.header.target with
  | .stream stream, false, some columns =>
    match decoded : read? stream.plan p.header.target doc with
    | none => none
    | some i =>
      match h : i.decide? columns with
      | some d =>
        return ⟨columns,bound,p.header.instantiate catalog {compositeTypes := types} columns bound,
          stream,selected,strict,i,decoded,d,h⟩
      | none => none
  | _,_,_ => none

theorem Certificate.sound {p : RowEntry.Plan r} (c : Certificate p catalog types doc) :
    c.input.Sound c.columns c.decision := c.input.sound c.derived

theorem Certificate.unique {p : RowEntry.Plan r} (a b : Certificate p catalog types doc) :
    a.decision = b.decision := by
  have columns := Option.some.inj (a.bound.symm.trans b.bound)
  have same := RowEntry.Use.stream.inj (a.selected.symm.trans b.selected)
  have input := a.read
  rw [same,b.read] at input
  have result := a.derived
  rw [columns,← Option.some.inj input,b.derived] at result
  exact Option.some.inj result.symm

def Certificate.report {p : RowEntry.Plan r} (c : Certificate p catalog types doc) : Json :=
  let fields : List (String × Json) := match c.decision with
    | .plan d =>
      let phase := match d with
        | .lookup _ => "helper-resolution"
        | .receiver => "receiver-startup"
        | _ => "empty-filter"
      [("phase",toJson phase),("helperCalls",0)]
    | .observed rows =>
      [("phase","observed-projection"),("helperCalls",toJson rows.length)]
    | .lookup _ => [("phase","sequence-lookup"),("nextvalCalls",0)]
    | .loop _ trace => [("phase","sequence-prefix"),("sequenceEffect",trace.report)]
  let result := match c.decision.result with
    | .ok rows => [("sqlstate","00000"),("rows",toJson rows)]
    | .error code => [("sqlstate",toJson code)]
  Json.mkObj ([("type",toJson p.header.target),("operation",toJson (RowCalls.operation p.use)),
    ("columns",toJson (c.columns.map (·.name)))] ++ fields ++ result)

def conditions (d : Decision) : List String :=
  match d with
  | .plan p => SeriesPlanning.conditions p
  | .observed _ => SeriesPlanning.conditions .emptySeries ++
    ["The observed argument and value pairs are the complete successful calls in order. The result holds for every compatible integer limit."]
  | .lookup _ | .loop .. => RowCalls.conditions

end SQLean.PLpgSQL.SeriesBounds
