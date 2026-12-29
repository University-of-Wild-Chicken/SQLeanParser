import SQLean.PLpgSQL.ConcreteEntry

/-! Anonymous RECORD results of simple CASE and IF branches. A scalar
record may carry its own descriptor. An explicit tuple consumer checks
the selected row by position. We decide only judgments shared by every
reachable branch, independently of routine creation. -/
namespace SQLean.PLpgSQL.RecordAlternatives
open Advanced SelectContract ConcreteEntry
open Lean (Json toJson)

inductive Inputs where
  | nullable
  | present
  | fixed (value : Option Int)
  deriving DecidableEq

private def int4 (v : Int) : Bool := -2147483648 ≤ v && v ≤ 2147483647

def Inputs.allows : Inputs → Option Int → Bool
  | .nullable, v => v.all int4
  | .present, v => v.any int4
  | .fixed x, v => v == x

def Inputs.first : Inputs → Option Int
  | .nullable => none
  | .present => some (-1)
  | .fixed x => x

theorem Inputs.inhabited (i : Inputs) : i.allows i.first = true := by
  cases i <;> simp [allows,first,int4]

private def key (row : Nat × Tuple) : Option Int := some row.1

/-- The threshold is nonnegative, so -1 always chooses ELSE. The
largest int4 chooses THEN precisely when that arm is reachable. For
CASE we replay the keys, allowing first-match selection to remove
unreachable duplicate arms. -/
def candidates : RowPlan → List (Option Int)
  | .threshold .. => [none, some (-1), some 2147483647]
  | .cases rows _ => none :: some (-1) :: rows.map key

def representatives (p : RowPlan) (i : Inputs) : List (Option Int) :=
  match i with
  | .fixed x => [x]
  | range => (candidates p).filter range.allows

private theorem unmatched (rows : List (Nat × Tuple)) (fallback : Tuple)
    (h : v ∉ rows.map key) : choose v fallback rows = fallback := by
  induction rows with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨k,t⟩ := pair
    simp only [List.map_cons,List.mem_cons,key,not_or] at h
    simp [choose,h.1,ih h.2]

private theorem negative (rows : List (Nat × Tuple)) (fallback : Tuple) :
    choose (some (-1)) fallback rows = fallback := by
  apply unmatched
  simp [key]

private theorem sameSide (many : Bool) (k : Nat) (yes no : Tuple) (x y : Int)
    (side : (k : Int) < x ↔ (k : Int) < y) :
    (RowPlan.threshold many k yes no).select (some x) =
    (RowPlan.threshold many k yes no).select (some y) := by
  simp [RowPlan.select,AssignmentEntry.above,side]

private theorem reduce (p : RowPlan) (x : Int) (fits : int4 x = true) :
    ∃ y : Int, some y ∈ candidates p ∧ int4 y = true ∧ p.select (some y) = p.select (some x) := by
  cases p with
  | cases rows fallback =>
    by_cases h : some x ∈ rows.map key
    · exact ⟨x,by simp [candidates,h],fits,rfl⟩
    exact ⟨-1,by simp [candidates],by simp [int4],by simp [RowPlan.select,negative,unmatched rows fallback h]⟩
  | threshold many k yes no =>
    by_cases hit : (k : Int) < x
    · have upper : (k : Int) < 2147483647 := by
        simp [int4] at fits
        omega
      exact ⟨2147483647,.tail _ (.tail _ (.head _)),by decide,
        sameSide _ _ _ _ _ _ (iff_of_true upper hit)⟩
    · have lower : ¬ (k : Int) < -1 := by omega
      exact ⟨-1,.tail _ (.head _),by decide,sameSide _ _ _ _ _ _ (iff_of_false lower hit)⟩

theorem member (p : RowPlan) (i : Inputs) (h : v ∈ representatives p i) :
    i.allows v = true := by
  cases i with
  | nullable | present => exact (List.mem_filter.mp h).2
  | fixed x => simp [representatives] at h; simp [Inputs.allows,h]

/-- Exact finite image, including the actual tuple's values. This is
stronger than an overapproximation by the syntactic list of arms. -/
theorem covers (p : RowPlan) (i : Inputs) (h : i.allows v = true) :
    ∃ w ∈ representatives p i, p.select w = p.select v := by
  cases i with
  | fixed x =>
    simp [Inputs.allows] at h
    exact ⟨x,by simp [representatives],by rw [h]⟩
  | nullable =>
    cases v with
    | none => exact ⟨none,by cases p <;> simp [representatives,candidates,Inputs.allows],rfl⟩
    | some x =>
      obtain ⟨y,mem,ok,same⟩ := reduce p x h
      exact ⟨some y,List.mem_filter.mpr ⟨mem,ok⟩,same⟩
  | present =>
    cases v with
    | none => contradiction
    | some x =>
      obtain ⟨y,mem,ok,same⟩ := reduce p x h
      exact ⟨some y,List.mem_filter.mpr ⟨mem,ok⟩,same⟩

theorem image (p : RowPlan) (i : Inputs) (row : RecordReturn) :
    row ∈ (representatives p i).map (fun v => p.select v) ↔
      ∃ v, i.allows v = true ∧ p.select v = row := by
  constructor
  · intro h
    obtain ⟨v,m,e⟩ := List.mem_map.mp h
    exact ⟨v,member p i m,e⟩
  · rintro ⟨v,ok,rfl⟩
    exact List.mem_map.mpr (covers p i ok)

inductive Consumer where
  | anonymous
  | target
  | columns (fields : List OutputColumn)

inductive Verdict where
  | valid
  | mismatch
  | materialization
  | missing
  deriving DecidableEq

def columns (t : Tuple) : List OutputColumn :=
  t.fields.map fun (ty,_) => {name := "",type := ⟨ty,false⟩}

def judge (consumer : Consumer) (row : RecordReturn) : Verdict :=
  match consumer with
  | .anonymous => if row.many then .missing else .valid
  | .target => if row.many then .materialization else .valid
  | .columns fields =>
    if rowResultAccepts (.named fields) (columns row.row) then .valid else .mismatch

/-- The explicit caller rule checks each reachable tuple separately.
A concrete descriptor in FROM provides a materialization context even
for a set. Labels do not enter the positional check. -/
def Compatible (consumer : Consumer) (result : RecordReturn) : Prop :=
  match consumer with
  | .anonymous | .target => result.many = false
  | .columns fields => rowResultAccepts (.named fields) (columns result.row) = true

theorem judge_valid (caller : Consumer) (row : RecordReturn) :
    judge caller row = .valid ↔ Compatible caller row := by
  cases caller <;> simp [judge,Compatible]

theorem judge_mismatch (caller : Consumer) (row : RecordReturn) :
    judge caller row = .mismatch ↔ ∃ fields, caller = .columns fields ∧
      rowResultAccepts (.named fields) (columns row.row) = false := by
  cases caller <;> simp [judge] <;> split <;> simp

theorem judge_materialization (caller : Consumer) (row : RecordReturn) :
    judge caller row = .materialization ↔ caller = .target ∧ row.many = true := by
  cases caller <;> simp [judge] <;> split <;> simp

def decide? (p : RowPlan) (i : Inputs) (c : Consumer) : Option Verdict :=
  let first := judge c (p.select i.first)
  if (representatives p i).all (fun v => decide (judge c (p.select v) = first)) then some first else none

/-- Both directions matter. Agreement suffices even if a syntactically
different descriptor occurs only at an unreachable branch. -/
theorem consensus (p : RowPlan) (i : Inputs) (c : Consumer) (d : Verdict) :
    decide? p i c = some d ↔ ∀ v, i.allows v = true → judge c (p.select v) = d := by
  unfold decide?
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro result v ok
    obtain ⟨w,mem,eq⟩ := covers p i ok
    rw [← eq]
    split at result
    · rename_i all
      exact (all w mem).trans (Option.some.inj result)
    · contradiction
  · intro all
    have base := all _ i.inhabited
    split
    · exact congrArg some base
    · rename_i no
      exact absurd (fun v h => (all v (member p i h)).trans base.symm) no

theorem disagreement (p : RowPlan) (i : Inputs) (c : Consumer) :
    decide? p i c = none ↔
      ∃ x y, i.allows x = true ∧ i.allows y = true ∧ judge c (p.select x) ≠ judge c (p.select y) := by
  constructor
  · intro h
    have bad : ¬ ∀ v, i.allows v = true → judge c (p.select v) = judge c (p.select i.first) := by
      intro ok
      have := (consensus p i c _).mpr ok
      rw [h] at this
      contradiction
    apply Classical.byContradiction
    intro none
    apply bad
    intro v ok
    exact Classical.byContradiction fun ne => none ⟨v,i.first,ok,i.inhabited,ne⟩
  · rintro ⟨x,y,hx,hy,diff⟩
    cases result : decide? p i c with
    | none => rfl
    | some d =>
      have all := (consensus p i c d).mp result
      exact absurd ((all x hx).trans (all y hy).symm) diff

private def aliasFree (cmd : PLProgram) : PLProgram := Id.run do
  let .intoRows query false [dest] next := cmd | return cmd
  let .select s := query.body | return cmd
  unless query == {body := .select {items := s.items}} do return cmd
  let some es := s.items.mapM (fun item => match item with
    | .expression e a => if a.all RoutineContract.exactIdentifier then some e else none
    | _ => none) | return cmd
  return .selectInto es false [dest] none next

/-- Labels cannot affect a literal projection followed only by whole-row
returns. The plan checker demands exactly that tail in each arm. -/
private def normalize : PLProgram → PLProgram
  | .declared [.recordVar n] (.branch condition yes no next) .done =>
    .declared [.recordVar n] (.branch condition (aliasFree yes) (aliasFree no) next) .done
  | other => other

private def argumentName (n : Name) : Bool :=
  localNameValid n && !n.startsWith "$" && !["found","sqlstate","sqlerrm"].contains n

def compile? (r : Routine) : Option RowPlan := do
  guard (RoutineContract.headerSupported r && r.defaults.isEmpty)
  let [⟨arg,⟨.int,[]⟩,.input⟩] := r.arguments | none
  guard (arg.all argumentName)
  let .plpgsql body := r.body | none
  plan? r arg (normalize body)

private def simpleDescriptor (fields : List OutputColumn) : Bool :=
  !fields.isEmpty && fields.length ≤ 1600 &&
    fields.all (fun col => RoutineContract.exactIdentifier col.name &&
      match col.type.base with
      | .smallInt | .int32 | .int64 | .bool | .text | .numeric _ => true
      | _ => false)

private def inputs? (r : Routine) (doc : Json) (actual : Bool) : Option Inputs := do
  let flag ← match (doc.getObjVal? "routineInvocationNulls").toOption with
    | none => some none
    | some value => do
      let [.bool b] := (← value.getArr?.toOption).toList | none
      some (some b)
  if let some args := (doc.getObjVal? "routineInvocationArguments").toOption then
    guard actual
    let [(_, .int value)] ← InvocationFlow.bind r.arguments (← args.getArr?.toOption).toList | none
    guard (flag.all (· == value.isNone))
    return .fixed value
  match flag with
  | some true => return .fixed none
  | some false => return .present
  | none => return .nullable

/-- A supplied argument vector still requires an explicit consumer.
Without a vector the routine-body profile admits an anonymous scalar
record under the condition that a later consumer checks its descriptor. -/
def context? (r : Routine) (source : String) (expected : Option (List OutputColumn))
    (reason : String) : Option (Inputs × Consumer) := do
  guard (["plpgsql_record_assignment","plpgsql_return_record","plpgsql_record_result"].contains reason)
  let doc ← (Json.parse source).toOption
  let obj ← doc.getObj?.toOption
  guard ((obj.get? "tables").any (fun xs => xs.getArr?.isOk) &&
    obj.toList.all (fun (k,_) => ["tables","routineInvocationNulls","routineInvocationArguments",
      "plpgsqlExpectedRecord","routineResultContext"].contains k))
  guard (expected.isSome == (obj.get? "plpgsqlExpectedRecord").isSome)
  let input ← inputs? r doc (expected.isSome || (obj.get? "routineResultContext").isSome)
  match obj.get? "routineResultContext",expected with
  | none,none => return (input,.anonymous)
  | some (.str "target-list"),none => return (input,.target)
  | none,some cols =>
    guard (simpleDescriptor cols)
    return (input,.columns cols)
  | _,_ => none

private def oid : ScalarType → Nat
  | .int32 => 23
  | .numeric [] => 1700
  | .text => 25
  | _ => 0

def descriptor (t : Tuple) : List Nat := t.fields.map (oid ·.1)

private def valid (row : RecordReturn) : Bool :=
  !(descriptor row.row).isEmpty && !(descriptor row.row).contains 0

def alternatives (p : RowPlan) (i : Inputs) : List RecordReturn :=
  (representatives p i).map (fun x => p.select x)

def descriptors (p : RowPlan) (i : Inputs) : List (List Nat) :=
  ((alternatives p i).map (fun result => descriptor result.row)).eraseDups

theorem reachable (p : RowPlan) (i : Inputs) :
    ds ∈ descriptors p i ↔ ∃ v, i.allows v = true ∧ descriptor (p.select v).row = ds := by
  simp only [descriptors,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨row,seen,eq⟩
    obtain ⟨v,ok,rfl⟩ := (image p i row).mp seen
    exact ⟨v,ok,eq⟩
  · rintro ⟨v,ok,rfl⟩
    exact ⟨_,(image p i _).mpr ⟨v,ok,rfl⟩,rfl⟩

structure Certificate (r : Routine) (source : String) (expected : Option (List OutputColumn))
    (reason : String) where
  plan : RowPlan
  input : Inputs
  caller : Consumer
  compiled : compile? r = some plan
  supplied : context? r source expected reason = some (input,caller)
  complete : (alternatives plan input).all valid = true
  outcome : Option Verdict
  decided : decide? plan input caller = outcome
  known : outcome ≠ some .missing

def certify (r : Routine) (source : String) (expected : Option (List OutputColumn))
    (reason : String) : Option (Certificate r source expected reason) := do
  match parsed : compile? r, ctx : context? r source expected reason with
  | some p,some (i,c) =>
    if complete : (alternatives p i).all valid = true then
      match h : decide? p i c with
      | some .missing => none
      | none =>
        guard (reason == "plpgsql_record_result")
        return ⟨p,i,c,parsed,ctx,complete,none,h,by decide⟩
      | some d =>
        if ok : d ≠ .missing then return ⟨p,i,c,parsed,ctx,complete,some d,h,by simp [ok]⟩
        none
    none
  | _,_ => none

theorem Certificate.all (proof : Certificate r src expected reason)
    (done : proof.outcome = some d) (h : proof.input.allows x = true) :
    judge proof.caller (proof.plan.select x) = d ∧
      rowResultAccepts .record (columns (proof.plan.select x).row) = true ∧
      descriptor (proof.plan.select x).row ∈ descriptors proof.plan proof.input := by
  have member := (image proof.plan proof.input _).mpr ⟨x,h,rfl⟩
  have typed := List.all_eq_true.mp proof.complete _ member
  refine ⟨(consensus _ _ _ _).mp (proof.decided.trans done) x h,?_,(reachable _ _).mpr ⟨x,h,rfl⟩⟩
  simp [valid,descriptor] at typed
  simpa [rowResultAccepts,columns] using typed.1

/-- A certificate is valid exactly when all admitted selectors give a
compatible record, and each refusal carries a uniform reason. -/
theorem Certificate.valid_iff (proof : Certificate r src expected reason) :
    proof.outcome = some .valid ↔
      ∀ x, proof.input.allows x = true → Compatible proof.caller (proof.plan.select x) := by
  rw [← proof.decided, consensus]
  simp only [judge_valid]

theorem Certificate.refuted (proof : Certificate r src expected reason)
    (bad : proof.outcome = some .mismatch ∨ proof.outcome = some .materialization)
    (allowed : proof.input.allows x = true) :
    ¬ Compatible proof.caller (proof.plan.select x) := by
  rw [← judge_valid]
  rcases bad with mismatch | materialize
  · rw [(proof.all mismatch allowed).1]
    decide
  · rw [(proof.all materialize allowed).1]
    decide

def conditions : List String := [
  "Stock PostgreSQL 16.15 PL/pgSQL and unshadowed integer, numeric and text operations, after successful installation and input evaluation. Creation and execution are separate judgments.",
  "The selected anonymous record carries its own descriptor. A caller-supplied descriptor must agree by position, including type modifiers. A set of anonymous records needs a materialization descriptor.",
  "The judgment covers every selector allowed by the supplied arguments and null flags. No particular table contents are assumed."]

def Certificate.report (proof : Certificate r src expected reason) : Json :=
  let scope := match proof.input with
    | .nullable => "all-int4"
    | .present => "nonnull-int4"
    | .fixed none => "null"
    | .fixed (some _) => "argument"
  let consumer := match proof.caller with
    | .anonymous => "anonymous"
    | .target => "target-list"
    | .columns _ => "columns"
  let selector := match proof.plan with
    | .threshold .. => "greater-than"
    | .cases .. => "first-equal"
  Json.mkObj [("stage","function-invocation"),("scope",toJson scope),("context",toJson consumer),
    ("selector",toJson selector),("set",toJson (proof.plan.select proof.input.first).many),
    ("reachableOids",toJson (descriptors proof.plan proof.input))]

end SQLean.PLpgSQL.RecordAlternatives
