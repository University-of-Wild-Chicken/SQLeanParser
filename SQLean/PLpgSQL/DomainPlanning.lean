import SQLean.PLpgSQL.DomainRegions

/-! Decide a body only if every admissible invocation has the same
SQLSTATE. Values rejected before entry are not body failures. -/
namespace SQLean.PLpgSQL.DomainPlanning
open Advanced ValueEntry DomainChecks DomainCalls DomainRegions
open Lean (Json toJson)

abbrev Layer := DomainLayers.Layer

def state : Except String α → String
  | .error e => e
  | .ok _ => "00000"

inductive Operation where
  | localWrite
  | positive (initial : Option Int) (amounts : Option (Nat × Nat))

/-- An absent result means the supplied domain rejects the argument.
The integer-local plans have a plain int4 argument. -/
def Operation.observe (op : Operation) (l : Layer .integer) (x : Option Int) : Option String :=
  match op with
  | .localWrite => some (state (run .integer (DomainChecks.check l.notNull l.tests) x))
  | .positive initial amounts =>
    if (DomainChecks.check l.notNull l.tests x).isNone then
      some (state (positiveRun l.notNull l.tests initial x amounts))
    else none

def Operation.cuts (cs : List Int) : Operation → List Int
  | .positive _ (some (a,b)) =>
    cs ++ ((withLimits cs).map (· + (a : Int)) ++ (withLimits cs).map (· + ((a : Int) + b)))
  | _ => cs

theorem decrement_some (n : Int) (k : Nat) : decrement (some n) k =
    (if InvocationFlow.OutOfRange (n - k) then .error "22003" else .ok (some (n - k))) := by
  simp only [decrement,Int.ofNat_eq_natCast]
  split <;> rfl

theorem subtract_twice (p : Partition tests) (nn : Bool) (initial : Option Int) (a b : Nat)
    (first : Agree (withLimits p.cuts) (x - a) (y - a))
    (second : Agree (withLimits p.cuts) (x - a - b) (y - a - b)) :
    state (positiveRun nn tests initial (some x) (some (a,b))) =
      state (positiveRun nn tests initial (some y) (some (a,b))) := by
  obtain ⟨one,h1⟩ := first.limits
  obtain ⟨two,h2⟩ := second.limits
  cases init : DomainChecks.check nn tests initial with
  | some code =>
    rw [initializationFirst _ _ _ _ _ init,initializationFirst _ _ _ _ _ init]
  | none =>
    simp only [positiveRun,decrement_some,write,init,Except.bind,Bind.bind]
    by_cases badFirst : InvocationFlow.OutOfRange (x - a)
    · simp [badFirst,one.mp badFirst]
    simp only [badFirst,mt one.mpr badFirst,ite_false,p.check h1 nn]
    cases res : DomainChecks.check nn tests (some (y - a)) with
    | some code => rfl
    | none =>
      simp only [decrement_some]
      by_cases badSecond : InvocationFlow.OutOfRange (x - a - b)
      · simp [badSecond,two.mp badSecond]
      simp only [badSecond,mt two.mpr badSecond,ite_false,p.check h2 nn]
      cases DomainChecks.check nn tests (some (y - a - b)) <;> rfl

theorem Operation.same (op : Operation) (l : Layer .integer) (p : Partition l.tests)
    (h : Agree (op.cuts p.cuts) x y) :
    op.observe l (some x) = op.observe l (some y) := by
  cases op with
  | localWrite =>
    simp only [observe,run,writes,assign,p.check h]
    cases DomainChecks.check l.notNull l.tests none <;> cases DomainChecks.check l.notNull l.tests (some y) <;> rfl
  | positive init amounts =>
    cases amounts with
    | none =>
      simp only [observe,p.check h]
      cases res : DomainChecks.check l.notNull l.tests init <;>
        simp [positiveRun,write,res,Bind.bind,Except.bind,Pure.pure,Except.pure,state]
    | some deltas =>
      obtain ⟨a,b⟩ := deltas
      simp only [cuts] at h
      have last := h.right.right.shift
      rw [← Int.sub_sub,← Int.sub_sub] at last
      simp only [observe,p.check h.left,subtract_twice p l.notNull init a b h.right.left.shift last]

def allowed (flag : Option Bool) (v : Option Int) :=
  flag.all (· == v.isNone) && v.all (fun n => lo ≤ n && n ≤ hi)

def trials (cs : List Int) (flag : Option Bool) :=
  (none :: (reps cs).map some).filter (allowed flag)

theorem Operation.covers (op : Operation) (l : Layer .integer) (p : Partition l.tests) (flag : Option Bool)
    (v : Option Int) (ok : allowed flag v = true) :
    ∃ w ∈ trials (op.cuts p.cuts) flag, op.observe l v = op.observe l w := by
  cases v with
  | none => exact ⟨none,List.mem_filter.mpr ⟨List.mem_cons_self,ok⟩,rfl⟩
  | some v =>
    simp [allowed] at ok
    obtain ⟨w,mem,agreed⟩ := represented (op.cuts p.cuts) ok.2.1 ok.2.2
    have bounded := mem
    simp [reps] at bounded
    refine ⟨some w,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,mem,rfl⟩),?_⟩,
      op.same l p agreed⟩
    simp [allowed,ok.1,bounded.2]

def consensus (outcomes : List String) : Option String := do
  let s :: rest := outcomes | none
  guard (rest.all (· == s))
  return s

theorem consensus_iff :
    consensus xs = some s ↔ s ∈ xs ∧ ∀ y ∈ xs, y = s := by
  cases xs with
  | nil => simp [consensus]
  | cons x xs =>
    simp [consensus,guard,Option.bind_eq_some_iff,Alternative.failure]
    grind

def decideInt (l : Layer .integer) (op : Operation) (flag : Option Bool) : Option String := do
  let p ← partition? l.tests
  consensus ((trials (op.cuts p.cuts) flag).filterMap (op.observe l))

theorem decideInt_iff {l : Layer .integer} {op : Operation} {p : Partition l.tests} (supported : partition? l.tests = some p) :
    decideInt l op flag = some s ↔
      (∃ x, allowed flag x = true ∧ op.observe l x = some s) ∧
      ∀ x t, allowed flag x = true → op.observe l x = some t → t = s := by
  simp only [decideInt,supported,Bind.bind,Option.bind]
  rw [consensus_iff]
  constructor
  · rintro ⟨hit,unique⟩
    obtain ⟨w,mem,out⟩ := List.mem_filterMap.mp hit
    refine ⟨⟨w,(List.mem_filter.mp mem).2,out⟩,?_⟩
    intro x t ok actual
    obtain ⟨y,rep,eq⟩ := op.covers l p flag x ok
    exact unique t (List.mem_filterMap.mpr ⟨y,rep,eq.symm.trans actual⟩)
  · rintro ⟨⟨x,ok,actual⟩,unique⟩
    obtain ⟨y,rep,eq⟩ := op.covers l p flag x ok
    refine ⟨List.mem_filterMap.mpr ⟨y,rep,eq.symm.trans actual⟩,?_⟩
    intro t member
    obtain ⟨w,mem,out⟩ := List.mem_filterMap.mp member
    exact unique w t (List.mem_filter.mp mem).2 out

/-- In the remaining write plans, use the known NULL initializer and
any NULL arguments before requesting the actual text or integer cells. -/
def nulls : (f : Form) → f.Args → List Bool
  | .integer,x => [Option.isNone (α := Int) x]
  | .text,x => [Option.isNone (α := String) x]
  | .pair,(x,y) => [x.isNone,y.isNone]
  | .overwrite,(x,y,z) => [x.isNone,y.isNone,z.isNone]

def allNull : (f : Form) → f.Args
  | .integer => none
  | .text => none
  | .pair => (none,none)
  | .overwrite => (none,none,none)

theorem nulls_unique (f : Form) (xs : f.Args) (h : nulls f xs = nulls f (allNull f)) :
    xs = allNull f := by
  cases f with
  | text => change Option String at xs; cases xs <;> first | rfl | cases h
  | integer => change Option Int at xs; cases xs <;> first | rfl | cases h
  | pair =>
    obtain ⟨x,y⟩ := xs
    simp [nulls,allNull] at h
    simp [h,allNull]; rfl
  | overwrite =>
    obtain ⟨x,y,z⟩ := xs
    simp [nulls,allNull] at h
    simp [h,allNull]; rfl

def accepts (flags : Option (List Bool)) (bits : List Bool) := flags = none ∨ flags = some bits

def decideWrite (f : Form) (l : Layer f) (flags : Option (List Bool)) : Option String :=
  if flags == some (nulls f (allNull f)) then
    some (state (run f (DomainChecks.check l.notNull l.tests) (allNull f)))
  else
    match f with
    | .text =>
      if l.tests.isEmpty && (!l.notNull || flags == some [false]) then some "00000" else none
    | .integer | .pair | .overwrite =>
      match DomainChecks.check l.notNull l.tests none with
      | some code => some code
      | none => if l.tests.isEmpty then some "00000" else none

theorem write_sound (f : Form) (l : Layer f) (flags : Option (List Bool)) (xs : f.Args)
    (h : decideWrite f l flags = some s) (ok : accepts flags (nulls f xs)) :
    state (run f (DomainChecks.check l.notNull l.tests) xs) = s := by
  unfold decideWrite at h
  split at h
  next fixed =>
    rw [beq_iff_eq] at fixed
    obtain rfl | eq := ok
    · contradiction
    have same := nulls_unique f xs (Option.some.inj (eq.symm.trans fixed))
    rw [same]
    exact Option.some.inj h
  next =>
    obtain ⟨nn,tests⟩ := l
    cases f with
    | text =>
      simp at h
      obtain ⟨⟨rfl,h⟩,rfl⟩ := h
      change Option String at xs
      cases xs <;> cases nn <;> simp_all [accepts,nulls,run,writes,assign,state,DomainChecks.check,isNull]
    | integer | pair | overwrite =>
      simp only at h
      split at h
      next fail =>
        cases h
        rcases xs with _ | _ <;> simp [run,writes,assign,fail,state]
      next empty =>
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        cases nn <;> first | contradiction | rfl

abbrev ArrayValue := Option (List (Option Int))

def admittedArray (l : Layer .pair) (x : ArrayValue) :=
  (DomainChecks.check l.notNull l.tests x).isNone

/-- SQL NULL, empty and singleton arrays supply witnesses for a useful subset
of domains. The proof covers every admitted pair, including nonempty
arrays and NULL cells. -/
def decideEquality (l : Layer .pair) (flags : Option (List Bool)) : Option String := do
  let values : List ArrayValue := [none,some [],some [some 0]]
  if values.any (fun a => values.any fun b => admittedArray l a && admittedArray l b &&
    flags.all (· == [a.isNone,b.isNone])) then return "00000"
  none

def equalInput (l : Layer .pair) (flags : Option (List Bool)) (a b : ArrayValue) :=
  admittedArray l a = true ∧ admittedArray l b = true ∧ accepts flags [a.isNone,b.isNone]

theorem equality_sound (h : decideEquality l flags = some s) :
    (∃ a b, equalInput l flags a b) ∧
      ∀ a b, equalInput l flags a b → state (.ok (equalArrays a b) : Except String _) = s := by
  simp only [decideEquality] at h
  split at h
  case isFalse => contradiction
  rename_i good
  cases h
  simp only [List.any_eq_true,Bool.and_eq_true] at good
  obtain ⟨a,_,b,_,⟨x,y⟩,bits⟩ := good
  refine ⟨⟨a,b,x,y,?_⟩,fun _ _ _ => rfl⟩
  cases flags <;> simp_all [accepts]

inductive Premise where
  | int (l : Layer .integer) (op : Operation) (flag : Option Bool)
  | write (f : Form) (l : Layer f) (flags : Option (List Bool))
  | equal (l : Layer .pair) (flags : Option (List Bool))

def Premise.evaluate : Premise → Option String
  | .int l op flag => decideInt l op flag
  | .write f l flags => decideWrite f l flags
  | .equal l flags => decideEquality l flags

def Premise.Sound (s : String) : Premise → Prop
  | .int l op flag =>
    (∃ x, allowed flag x = true ∧ op.observe l x = some s) ∧
    ∀ x t, allowed flag x = true → op.observe l x = some t → t = s
  | .write f l flags =>
    ∀ xs, accepts flags (nulls f xs) → state (run f (DomainChecks.check l.notNull l.tests) xs) = s
  | .equal l flags =>
    (∃ a b, equalInput l flags a b) ∧
      ∀ a b, equalInput l flags a b → state (.ok (equalArrays a b) : Except String _) = s

theorem Premise.sound (i : Premise) (h : i.evaluate = some s) : i.Sound s := by
  cases i with
  | int l op flag =>
    cases found : partition? l.tests with
    | none => simp [evaluate,decideInt,found] at h
    | some p => exact (decideInt_iff found).mp h
  | write f l flags => exact fun xs => write_sound f l flags xs h
  | equal l flags => exact equality_sound h

def read? {r : Routine} (p : Plan r) (doc : Json) : Option Premise := do
  let o ← doc.getObj?.toOption
  guard (o.get? "tables" == some (.arr #[]) && o.toList.all (fun field =>
    ["tables","plpgsqlLocalBinding","routineInvocationNulls"].contains field.1))
  guard (InitialCatalog.hasType? none p.target == some false)
  let binding ← o.get? "plpgsqlLocalBinding"
  let flags ← (o.get? "routineInvocationNulls").mapM fun raw => do
    let bits ← (Lean.fromJson? (α := List Bool) raw).toOption
    guard (bits.length == r.arguments.length && raw == toJson bits)
    return bits
  match p with
  | .writes _ .integer _ =>
    return .int (← DomainLayers.compile? p.target .integer binding) .localWrite (flags.bind List.head?)
  | .writes _ f _ => return .write f (← DomainLayers.compile? p.target f binding) flags
  | .equal .. => return .equal (← DomainLayers.compile? p.target .pair binding) flags
  | .positive w =>
    let (initial,amounts) ← positiveValues? w
    return .int (← DomainLayers.compile? p.target .integer binding)
      (.positive initial amounts) (flags.bind List.head?)

structure Certificate (p : Plan r) (doc : Json) where
  input : Premise
  read : read? p doc = some input
  sqlstate : String
  result : input.evaluate = some sqlstate

def check? (p : Plan r) (doc : Json) : Option (Certificate p doc) :=
  match read : read? p doc with
  | none => none
  | some input => match outcome : input.evaluate with
    | some s => some ⟨input,read,s,outcome⟩
    | none => none

theorem Certificate.sound (c : Certificate p doc) : c.input.Sound c.sqlstate := c.input.sound c.result

theorem Certificate.unique (a b : Certificate p doc) : a.sqlstate = b.sqlstate := by
  have same := Option.some.inj (a.read.symm.trans b.read)
  have result := a.result
  rw [same,b.result] at result
  exact (Option.some.inj result).symm

def Certificate.report {p : Plan r} (c : Certificate p doc) : Json :=
  Json.mkObj [("domain",toJson p.target),("baseOid",toJson p.base),("operation",toJson p.label),
    ("sqlstate",toJson c.sqlstate),("scope","every-admitted-input")]

def conditions := [
  "The non-strict function and all supplied public domain layers are installed with the stated stock bases, complete CHECK lists, no defaults, no shadowing and no other errors or hooks.",
  "The body decision covers evaluated inputs consistent with any supplied NULL flags. Domain parameters have already passed input checks. Integer arrays are empty or one-dimensional with lower bound one. The SQLSTATE does not specify a returned value."]

end SQLean.PLpgSQL.DomainPlanning
