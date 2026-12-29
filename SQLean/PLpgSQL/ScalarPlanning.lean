import SQLean.PLpgSQL.ScalarHelper

/-! Determine the full result set of a scalar PL/pgSQL body before argument
values are known. A null flag, when supplied, describes an evaluated datum.
The wrapper and helper share the exact same argument pair. -/
namespace SQLean.PLpgSQL.ScalarPlanning

open Advanced BodyTransfer
open Lean (Json toJson)

def matchesNull (flag : Option Bool) (x : Option α) : Bool :=
  flag.all (· == x.isNone)

def InRange (x : Option Int) : Prop :=
  ∀ n, x = some n → -2147483648 ≤ n ∧ n ≤ 2147483647

/-- For a single missing operand, equality can distinguish only the
COALESCE replacement from other values. With both operands present we
need two different values. The fallback is a nonnegative integer literal,
so -1 is always distinct. -/
def representatives (p : Comparison) : List (Option Int) :=
  [none,some (-1),some (Int.ofNat (p.fallback.getD 0))]

theorem representative_range (h : p.fallback.getD 0 ≤ 2147483647)
    (hx : x ∈ representatives p) : InRange x := by
  simp [representatives] at hx
  rcases hx with rfl|rfl|rfl <;> simp [InRange] <;> omega

theorem representatives_exact (p : Comparison) (x y : Option Int) :
    ∃ a ∈ representatives p, ∃ b ∈ representatives p,
      a.isNone = x.isNone ∧ b.isNone = y.isNone ∧ p.eq a b = p.eq x y := by
  let d := Int.ofNat (p.fallback.getD 0)
  have hn : (-1 : Int) ≠ d := by simp [d]
  have nul : none ∈ representatives p := by simp [representatives]
  have neg : some (-1) ∈ representatives p := by simp [representatives]
  have val : some d ∈ representatives p := by simp [representatives,d]
  cases x with
  | none =>
    cases y with
    | none => exact ⟨none,nul,none,nul,rfl,rfl,rfl⟩
    | some y =>
      by_cases h : y = d
      · subst y
        exact ⟨none,nul,some d,val,rfl,rfl,rfl⟩
      · refine ⟨none,nul,some (-1),neg,rfl,rfl,?_⟩
        cases f : p.fallback with
        | none => simp [Comparison.eq,f]
        | some k =>
          simp [d,f] at h
          simp [Comparison.eq,f,beq_eq_false_iff_ne.mpr (Ne.symm h)]
  | some x =>
    cases y with
    | none =>
      by_cases h : x = d
      · subst x
        exact ⟨some d,val,none,nul,rfl,rfl,rfl⟩
      · refine ⟨some (-1),neg,none,nul,rfl,rfl,?_⟩
        cases f : p.fallback with
        | none => simp [Comparison.eq,f]
        | some k =>
          simp [d,f] at h
          simp [Comparison.eq,f,beq_eq_false_iff_ne.mpr h]
    | some y =>
      by_cases h : x = y
      · exact ⟨some (-1),neg,some (-1),neg,rfl,rfl,by simp [Comparison.eq,h]⟩
      · exact ⟨some (-1),neg,some d,val,rfl,rfl,by simp [Comparison.eq,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr hn]⟩

structure Binary where
  comparison : Comparison
  bounded : comparison.fallback.getD 0 ≤ 2147483647
  helper : Option (Name × Bool)

def Binary.run (op : Binary) (x y : Option Int) : Option Bool :=
  match op.helper with
  | none => op.comparison.eq x y
  | some (_,strict) => (ScalarHelper.evaluate op.comparison strict x y).outer

def Binary.Executes (op : Binary) (x y : Option Int) (v : Option Bool) : Prop :=
  match op.helper with
  | none => CompareResult op.comparison x y v
  | some (_,strict) => ∃ inner, ScalarHelper.Execution op.comparison strict x y ⟨inner,v⟩

theorem Binary.run_iff (op : Binary) (x y : Option Int) (v : Option Bool) :
    op.run x y = v ↔ op.Executes x y v := by
  unfold run Executes
  split
  · exact ⟨fun h => h ▸ op.comparison.correct x y,
      fun h => (ScalarCalls.comparison_unique _ _ _ h).symm⟩
  · simp only [← ScalarHelper.evaluate_iff,ScalarHelper.evaluate,ScalarHelper.Outcome.mk.injEq]
    simp

def samples (op : Binary) (flag : Option Bool) :=
  (representatives op.comparison).filter (matchesNull flag)

def outcomes (op : Binary) (l r : Option Bool) : List (Option Bool) :=
  let values := (samples op l).flatMap fun x => (samples op r).map (op.run x)
  [none,some false,some true].filter (values.contains ·)

theorem outcomes_iff (op : Binary) (l r : Option Bool) (v : Option Bool) :
    v ∈ outcomes op l r ↔
      ∃ x y, InRange x ∧ InRange y ∧ matchesNull l x ∧ matchesNull r y ∧ op.Executes x y v := by
  have all : v ∈ [none,some false,some true] := by
    cases v with
    | none => simp
    | some b => cases b <;> simp
  simp only [outcomes,List.mem_filter,all,true_and,List.contains_iff_mem,List.mem_flatMap,
    List.mem_map,samples,← Binary.run_iff]
  constructor
  · rintro ⟨x,⟨hx,fl⟩,y,⟨hy,fr⟩,hv⟩
    exact ⟨x,y,representative_range op.bounded hx,representative_range op.bounded hy,fl,fr,hv⟩
  · rintro ⟨x,y,_,_,fl,fr,rfl⟩
    obtain ⟨a,ha,b,hb,la,lb,result⟩ := representatives_exact op.comparison x y
    refine ⟨a,⟨ha,?_⟩,b,⟨hb,?_⟩,?_⟩
    · simpa only [matchesNull,la] using fl
    · simpa only [matchesNull,lb] using fr
    · simp only [Binary.run,ScalarHelper.evaluate,ScalarHelper.invoke,ScalarHelper.skip,la,lb,result]
      rfl

def enumInputs (labels : List String) (flag : Option Bool) :=
  (none :: labels.map some).filter (matchesNull flag)

def enumValues (labels : List String) (suffix : String) (flag : Option Bool) :=
  (enumInputs labels flag).map (ScalarCalls.suffixValue suffix)

theorem enum_iff (labels : List String) (suffix : String) (f : Option Bool)
    (v : Option String) :
    v ∈ enumValues labels suffix f ↔
    ∃ x, ((x = none ∨ ∃ s ∈ labels, some s = x) ∧ matchesNull f x) ∧
          ScalarCalls.suffixValue suffix x = v := by
  simp only [enumValues,enumInputs,List.mem_map,List.mem_filter,List.mem_cons]

structure IntegerSet where
  allowsNull : Bool
  allowsPresent : Bool

def integerSet (f : Option Bool) : IntegerSet :=
  ⟨matchesNull f (none : Option Int),matchesNull f (some (0 : Int))⟩

def IntegerSet.contains (s : IntegerSet) (v : Option Int) : Prop :=
  InRange v ∧ (if v.isNone then s.allowsNull else s.allowsPresent) = true

theorem integer_iff (f : Option Bool) (v : Option Int) :
    (integerSet f).contains v ↔ InRange v ∧ matchesNull f v := by
  cases v <;> rfl

inductive Model where
  | identity {args : List RoutineArgument} {result : RoutineResult} {block : PLProgram} {name : Name}
      (proof : BodyDefect.Identity args result block name) (flag : Option Bool)
  | label (labels : List String) (suffix : String) (flag : Option Bool)
      (possible : enumInputs labels flag ≠ [])
  | binary (op : Binary) (left right : Option Bool)

abbrev Model.Arguments : Model → Type
  | .identity .. => Option Int
  | .label .. => Option String
  | .binary .. => Option Int × Option Int

abbrev Model.Value : Model → Type
  | .identity .. => Option Int
  | .label .. => Option String
  | .binary .. => Option Bool

def Model.Admits : (m : Model) → m.Arguments → Prop
  | .identity _ f, x => InRange x ∧ matchesNull f x
  | .label labels _ f _, x => (x = none ∨ ∃ s ∈ labels, some s = x) ∧ matchesNull f x
  | .binary _ l r, (x,y) => InRange x ∧ InRange y ∧ matchesNull l x ∧ matchesNull r y

def Model.Returns : (m : Model) → m.Arguments → m.Value → Prop
  | .identity (args := args) (block := block) _ _, x, v => BodyDefect.Transfers x args block v
  | .label _ suffix _ _, x, v => ScalarCalls.suffixValue suffix x = v
  | .binary op _ _, (x,y), v => op.Executes x y v

def Model.Listed : (m : Model) → m.Value → Prop
  | .identity _ f, v => (integerSet f).contains v
  | .label labels suffix f _, v => v ∈ enumValues labels suffix f
  | .binary op l r, v => v ∈ outcomes op l r

private theorem int_exists (flag : Option Bool) : ∃ x, InRange x ∧ matchesNull flag x := by
  cases flag with
  | none => exact ⟨none,by simp [InRange],rfl⟩
  | some f =>
    cases f
    · exact ⟨some 0,by simp [InRange],rfl⟩
    · exact ⟨none,by simp [InRange],rfl⟩

/-- Inconsistent inputs cannot establish a vacuous success. In particular
a type with no enum labels can supply only a NULL argument. -/
theorem Model.inhabited (m : Model) : ∃ x, m.Admits x := by
  cases m with
  | identity _ f => exact int_exists f
  | label labels _ f h =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x,by simpa only [Admits,enumInputs,List.mem_filter,List.mem_cons,List.mem_map] using hx⟩
  | binary _ l r =>
    obtain ⟨x,hx,hl⟩ := int_exists l
    obtain ⟨y,hy,hr⟩ := int_exists r
    exact ⟨(x,y),hx,hy,hl,hr⟩

theorem Model.total (m : Model) (a : m.Arguments) :
    ∃ v, m.Returns a v ∧ ∀ w, m.Returns a w → w = v := by
  cases m with
  | identity h _ => exact ⟨a,h.exact a⟩
  | label _ suffix _ _ => exact ⟨ScalarCalls.suffixValue suffix a,rfl,fun _ h => Eq.symm h⟩
  | binary op _ _ =>
    obtain ⟨x,y⟩ := a
    exact ⟨op.run x y,(op.run_iff x y _).mp rfl,fun _ h => ((op.run_iff x y _).mpr h).symm⟩

/-- Both directions matter. Every possible input produces a listed value
and every listed value has a witness of the right type and null pattern. -/
theorem Model.exact (m : Model) (v : m.Value) :
    m.Listed v ↔ ∃ x, m.Admits x ∧ m.Returns x v := by
  cases m with
  | identity h f =>
    rw [Listed,integer_iff]
    constructor
    · intro hv
      exact ⟨v,hv,(h.exact v).1⟩
    · rintro ⟨x,hx,run⟩
      rw [(h.exact x).2 v run]
      exact hx
  | label labels suffix f _ => exact enum_iff labels suffix f v
  | binary op l r =>
    rw [Listed,outcomes_iff]
    constructor
    · rintro ⟨x,y,hx,hy,hl,hr,run⟩
      exact ⟨(x,y),⟨hx,hy,hl,hr⟩,run⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy,hl,hr⟩,run⟩
      exact ⟨x,y,hx,hy,hl,hr,run⟩

private def unary? : Option (List Bool) → Option (Option Bool)
  | none => some none
  | some [x] => some (some x)
  | _ => none

private def binary? (p : Comparison) (helper : Option (Name × Bool))
    (flags : Option (List Bool)) : Option Model := do
  if h : p.fallback.getD 0 ≤ 2147483647 then
    let op : Binary := ⟨p,h,helper⟩
    match flags with
    | none => return .binary op none none
    | some [x,y] => return .binary op (some x) (some y)
    | _ => none
  else none

/-- A partial invocation may omit the entire argument list. Incomplete
lists, conflicting observations and unrelated metadata are not evidence. -/
def model? {r : Routine} (p : ScalarCalls.Plan r) (doc : Json) : Option Model := do
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all (fun (key,_) =>
    ["tables","plpgsqlScalarInput","routineInvocationNulls"].contains key))
  let input ← obj.get? "plpgsqlScalarInput"
  let flags ← match obj.get? "routineInvocationNulls" with
    | none => some none
    | some v => (Lean.fromJson? (α := List Bool) v).toOption.map some
  match p with
  | .identity t _ _ h =>
    guard (input == ScalarCalls.binary t)
    return .identity h (← unary? flags)
  | .label t suffix .. =>
    let labels ← ScalarCalls.enumLabels? t suffix input
    let f ← unary? flags
    if h : enumInputs labels f ≠ [] then return .label labels suffix f h
    else none
  | .equality h =>
    guard (input == ScalarCalls.binary h.plan.target)
    binary? h.plan none flags
  | .negate t fn .. =>
    let d ← ScalarHelper.resolve? r t fn input
    binary? d.comparison.plan (some (d.helper.name,d.strict)) flags

structure Certificate {r : Routine} (p : ScalarCalls.Plan r) (doc : Json) where
  model : Model
  derived : model? p doc = some model
  inhabited : ∃ x, model.Admits x
  total : ∀ a, ∃ v, model.Returns a v ∧ ∀ w, model.Returns a w → w = v
  exact : ∀ v, model.Listed v ↔ ∃ x, model.Admits x ∧ model.Returns x v

def check? {r : Routine} (p : ScalarCalls.Plan r) (doc : Json) : Option (Certificate p doc) :=
  match h : model? p doc with
  | none => none
  | some m => some ⟨m,h,m.inhabited,m.total,m.exact⟩

theorem check_iff : (check? p doc).isSome ↔ Nonempty (Certificate p doc) := by
  constructor
  · exact fun h => ⟨(check? p doc).get h⟩
  · rintro ⟨⟨m,derived,_⟩⟩
    unfold check?
    split
    · simp_all
    · rfl

/-- A singleton means that all completions give the same answer. -/
theorem Certificate.uniform_iff (c : Certificate p doc) (v : c.model.Value) :
    (∀ w, c.model.Listed w → w = v) ↔
    ∀ a, c.model.Admits a → c.model.Returns a v := by
  constructor
  · intro singleton a admitted
    obtain ⟨w,run,_⟩ := c.total a
    exact singleton w ((c.exact w).mpr ⟨a,admitted,run⟩) ▸ run
  · intro uniform w listed
    obtain ⟨a,admitted,run⟩ := (c.exact w).mp listed
    obtain ⟨_,_,unique⟩ := c.total a
    exact (unique w run).trans (unique v (uniform a admitted)).symm

def Model.fields : Model → List (String × Json)
  | .identity _ f =>
    let s := integerSet f
    let bounds : List Int := if s.allowsPresent then [-2147483648,2147483647] else []
    [("allowsNull",toJson s.allowsNull),("integerRange",toJson bounds)]
  | .label labels suffix f _ => [("values",toJson (enumValues labels suffix f))]
  | .binary op l r =>
    let extra := match op.helper with
      | none => []
      | some (fn,strict) =>
        [("helper",Json.mkObj [("function",toJson fn),("strict",toJson strict)])]
    ("values",toJson (outcomes op l r)) :: extra

def Certificate.report {p : ScalarCalls.Plan r} (c : Certificate p doc) : Json :=
  Json.mkObj ([("type",toJson p.target),("rule",toJson p.rule),("sqlstate","00000")] ++ c.model.fields)

theorem Certificate.unique (c d : Certificate p doc) : c.report = d.report := by
  have h := Option.some.inj (c.derived.symm.trans d.derived)
  simp [report,h]

def conditions := [
  "The installed declaration uses the supplied named type with the int4 representation and binary casts for comparison, or the complete enum label list. The caller supplies evaluated values of this type consistent with any NULL flags.",
  "Any supplied helper is installed and resolves to its exact definition. Stock operators, casts and enum output apply. No interfering hooks or resource failures occur. Registration is separate."]

end SQLean.PLpgSQL.ScalarPlanning
