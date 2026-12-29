import SQLean.PLpgSQL.RowCalls

/-! Entry decisions for integer series without argument values or an effect
trace. A RETURN QUERY prepares its SELECT and starts its tuple receiver even
if the series is empty. An integer FOR rejects a NULL bound before entering
the loop. Neither decision treats an omitted observation as an empty one. -/
namespace SQLean.PLpgSQL.SeriesPlanning
open Advanced SelectContract StreamTransfer
open Lean (Json toJson)

inductive Decision where
  | lookup (state : String)
  | receiver
  | emptySeries
  | nullBound (position : Nat)
  deriving DecidableEq, BEq

def Decision.error : Decision → Option String
  | .lookup state => some state
  | .receiver => some "42804"
  | .emptySeries => none
  | .nullBound _ => some "22004"

def Decision.result (d : Decision) : StreamTransfer.Outcome :=
  match d.error with
  | some state => .error state
  | none => .ok []

/-- Missing values leave the set of keys arbitrary. Only positive
evidence of a NULL limit fixes the set of keys to the empty list. -/
def decideMap (cs : List Candidate) (columns : List OutputColumn) (nullLimit : Bool) :
    Option Decision :=
  match resolve cs with
  | .error state => some (.lookup state)
  | .ok t =>
    if rowResultAccepts (.named columns) (fields [t,.int32,.bool]) then
      if nullLimit then some .emptySeries else none
    else some .receiver

theorem missing_iff :
    decideMap cs columns n = some (.lookup "42883") ↔ ∀ c ∈ cs, compatible c = false := by
  rw [← absent_iff]
  cases h : resolve cs with
  | error state => simp [decideMap,h]
  | ok t => cases n <;> simp [decideMap,h] <;> split <;> simp

theorem ambiguous_iff :
    decideMap cs columns n = some (.lookup "42725") ↔
      cs.find? exact = none ∧ 2 ≤ (cs.filter compatible).length := by
  rw [← StreamTransfer.ambiguous_iff]
  cases h : resolve cs with
  | error state => simp [decideMap,h]
  | ok t => cases n <;> simp [decideMap,h] <;> split <;> simp

theorem receiver_iff :
    decideMap cs columns n = some .receiver ↔
      ∃ t, resolve cs = .ok t ∧ rowResultAccepts (.named columns) (fields [t,.int32,.bool]) = false := by
  cases h : resolve cs with
  | error state => simp [decideMap,h]
  | ok t => cases n <;> simp [decideMap,h] <;> split <;> simp_all

theorem pending_iff :
    decideMap cs columns n = none ↔ n = false ∧ ∃ t, prepare cs columns = .ok t := by
  cases h : resolve cs with
  | error state => simp [decideMap,h,prepare,Except.bind]
  | ok t => cases n <;> simp [decideMap,h,prepare,Except.bind] <;> split <;> simp_all

/-- Both necessity and sufficiency against the existing trace semantics.
For each completion the only admissible observation is no helper calls,
including when lookup or receiver startup fails with a nonempty series. -/
theorem completion (chosen : decideMap cs columns n = some d)
    (limit : n = true → keys = []) :
    project cs columns keys calls = some result ↔ calls = [] ∧ result = d.result := by
  unfold decideMap at chosen
  cases h : resolve cs with
  | error state =>
    simp [h] at chosen
    subst d
    exact no_calls (show prepare cs columns = .error state by simp [prepare,h,Except.bind])
  | ok t =>
    simp only [h] at chosen
    split at chosen
    next fits =>
      split at chosen
      next isNull =>
        simp only [Option.some.injEq] at chosen
        subst d
        have prepared := (prepared_iff (cs := cs) (columns := columns) (t := t)).mpr ⟨h,fits⟩
        cases calls <;> simp [project,prepared,limit isNull,emit,Decision.result,Decision.error,eq_comm]
      next => contradiction
    next fails =>
      simp only [Option.some.injEq] at chosen
      subst d
      exact no_calls (show prepare cs columns = .error "42804" by simp [prepare,h,Except.bind,fails])

def decideBounds (lo hi : Bool) : Option Decision :=
  if lo then some (.nullBound 1) else if hi then some (.nullBound 2) else none

theorem bound_iff : (decideBounds lo hi).isSome = true ↔ lo = true ∨ hi = true := by
  cases lo <;> cases hi <;> decide

theorem beforeLookup (h : decideBounds lo hi = some d) (indices : List Int) (state : String) :
    beforeNext (lo || hi) indices state = d.result := by
  cases lo <;> cases hi <;> simp [decideBounds] at h <;> subst d <;> rfl

/-- With NULL bounds the loop evaluates no nextval, irrespective of the
sequence's current state, exhaustion or the destination layout. -/
theorem untouched (h : decideBounds lo hi = some d) (p : SequenceContract.Parameters) (fits : Bool) :
    let trace := (run fits [] p).2
    trace.after = p ∧ trace.values = [] ∧ d.result = .error "22004" := by
  cases lo <;> cases hi <;> simp [decideBounds] at h <;> subst d <;>
    cases fits <;> exact ⟨rfl,rfl,rfl⟩

inductive Premise where
  | mapped (cs : List Candidate) (nullLimit : Bool)
  | loop (lo hi : Bool)

def Premise.decide? (cols : List OutputColumn) : Premise → Option Decision
  | .mapped cs n => decideMap cs cols n
  | .loop lo hi => decideBounds lo hi

/-- Quantify over the unsupplied keys and observations, or the
unsupplied sequence state, according to the actual source plan. -/
def Premise.Sound (cols : List OutputColumn) (d : Decision) : Premise → Prop
  | .mapped cs n =>
    ∀ keys calls result, (n = true → keys = []) →
      (project cs cols keys calls = some result ↔ calls = [] ∧ result = d.result)
  | .loop lo hi =>
    (∀ indices state, beforeNext (lo || hi) indices state = d.result) ∧
    ∀ p : SequenceContract.Parameters,
      let trace := (run (acceptsNext cols) [] p).2
      trace.after = p ∧ trace.values = [] ∧ d.result = .error "22004"

theorem Premise.sound {input : Premise} (h : input.decide? cols = some d) :
    input.Sound cols d := by
  cases input with
  | mapped cs n => exact fun _ _ _ lim => completion (cs := cs) (n := n) h lim
  | loop lo hi =>
    exact ⟨beforeLookup (lo := lo) (hi := hi) h,fun p => untouched (lo := lo) (hi := hi) h p _⟩

def candidates? (fn : Name) (src : Json) : Option (List Candidate) := do
  let sigs ← (src.getObjValAs? (List Signature) "candidates").toOption
  guard (src == Json.mkObj [("function",toJson fn),("candidates",toJson sigs)])
  let cs ← sigs.mapM candidate?
  guard ((cs.map Candidate.input).Nodup)
  return cs

/-- Require a complete visible signature inventory. Missing inventory,
extra fields, argument values, or trace fields stay on the original path. -/
def read? (plan : BodyEffects.Stream) (target : Name) (doc : Json) : Option Premise := do
  let o ← doc.getObj?.toOption
  guard (o.toList.all fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","routineInvocationNulls","plpgsqlRowSource"].contains k)
  let nulls ← (o.get? "routineInvocationNulls").mapM fun v =>
    (Lean.fromJson? (α := List Bool) v).toOption
  match plan with
  | .mapped t fn .. =>
    guard (t == target && RuntimeSQL.simpleIdentifier fn && fn != "generate_series")
    guard (nulls.isNone || nulls.any (·.length == 1))
    let cs ← candidates? fn (← o.get? "plpgsqlRowSource")
    return .mapped cs (nulls == some [true])
  | .sequence t seq =>
    guard (t == target && RuntimeSQL.simpleIdentifier seq && (o.get? "plpgsqlRowSource").isNone)
    let some [lo,hi] := nulls | none
    return .loop lo hi
  | _ => none

def derive? (plan : BodyEffects.Stream) (target : Name) (cols : List OutputColumn)
    (doc : Json) : Option Decision :=
  (read? plan target doc).bind (Premise.decide? cols)

structure Certificate (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) where
  columns : List OutputColumn
  bound : tableRow? (catalog ++ types) none p.header.target = some columns
  context : ∃ ctx, RoutineContract.plContext? r catalog {compositeTypes := types} = some ctx ∧
    ctx.rowResult = some (.named columns) ∧ ctx.rowSet = p.header.many
  stream : BodyEffects.StreamProof r
  selected : p.use = .stream stream
  nonstrict : p.header.behavior.strict = false
  decision : Decision
  derived : derive? stream.plan p.header.target columns doc = some decision

def check? {r : Routine} (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) :
    Option (Certificate p catalog types doc) := do
  guard (r.properties.isEmpty && p.header.many)
  match selected : p.use, strict : p.header.behavior.strict,
      bound : tableRow? (catalog ++ types) none p.header.target with
  | .stream stream, false, some columns =>
    match h : derive? stream.plan p.header.target columns doc with
    | some d =>
      return ⟨columns,bound,p.header.instantiate catalog {compositeTypes := types} columns bound,
        stream,selected,strict,d,h⟩
    | none => none
  | _,_,_ => none

theorem Certificate.sound {p : RowEntry.Plan r} (c : Certificate p catalog types doc) :
    ∃ input, read? c.stream.plan p.header.target doc = some input ∧ input.Sound c.columns c.decision := by
  have h := c.derived
  unfold derive? at h
  cases eq : read? c.stream.plan p.header.target doc with
  | none => simp [eq] at h
  | some input =>
    rw [eq] at h
    exact ⟨input,rfl,input.sound h⟩

theorem Certificate.unique {p : RowEntry.Plan r} (a b : Certificate p catalog types doc) :
    a.decision = b.decision := by
  have columns := Option.some.inj (a.bound.symm.trans b.bound)
  have same := RowEntry.Use.stream.inj (a.selected.symm.trans b.selected)
  have result := a.derived
  rw [columns,same,b.derived] at result
  exact Option.some.inj result.symm

def Certificate.report {p : RowEntry.Plan r} (c : Certificate p catalog types doc) : Json :=
  let fields : List (String × Json) := match c.decision with
    | .lookup _ => [("phase","helper-resolution"),("helperCalls",0)]
    | .receiver => [("phase","receiver-startup"),("helperCalls",0)]
    | .emptySeries => [("phase","null-limit"),("helperCalls",0),("rows",.arr #[])]
    | .nullBound pos => [("phase","loop-bound"),("position",toJson pos),("nextvalCalls",0)]
  Json.mkObj ([("type",toJson p.header.target),("operation",toJson (RowCalls.operation p.use)),
    ("columns",toJson (c.columns.map (·.name))),("sqlstate",toJson (c.decision.error.getD "00000"))] ++ fields)

def conditions (d : Decision) : List String :=
  ["The non-strict declaration is installed, its named row has the supplied live fields, and the body is entered with integer inputs consistent with any stated NULL flags. Standard PL/pgSQL settings and built-ins apply, without other errors or hooks."] ++
  match d with
  | .nullBound .. => []
  | _ => ["The helper inventory exhausts visible ordinary unary scalar functions. Stock generate_series and casts apply. No defaults, variadics, type-name conversions, set results or plan-time evaluation of the helper intervene."]

end SQLean.PLpgSQL.SeriesPlanning
