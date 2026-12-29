import SQLean.PLpgSQL.DomainLayers

/-! Bind one installed PL/pgSQL routine to a public domain descriptor and
typed values. No conclusion about declaration-time type lookup follows
from a transfer rule. The assignment sequence is the one in ValueEntry. -/
namespace SQLean.PLpgSQL.DomainCalls
open Advanced ValueEntry BodyTransfer
open Lean (Json toJson)

structure Constraints where
  notNull : Bool
  checked : Bool

def predicate : Form → String
  | .text => "VALUE <> ''"
  | .integer => "VALUE > 0"
  | .pair | .overwrite => "VALUE[1] < VALUE[2]"

def Constraints.check (c : Constraints) (p : Form) : p.Value → Option String :=
  match p with
  | .text => fun v =>
    if v.isNone && c.notNull then some "23502" else
    if c.checked && v.any (fun s : String => s == "") then some "23514" else none
  | .integer => fun v =>
    if v.isNone && c.notNull then some "23502" else
    if c.checked && v.any (· ≤ 0) then some "23514" else none
  | .pair | .overwrite => fun v =>
    if v.isNone && c.notNull then some "23502" else
    if c.checked then increasing v else none

/-- In particular a later successful overwrite does not undo a violation
by the first pair. A SQL NULL element does not make the array datum NULL. -/
theorem overwrite (nn checked : Bool) (x y z : Option Int) :
    run .overwrite ((Constraints.mk nn checked).check .overwrite) (x,y,z) =
      if nn then .error "23502" else if checked then (replace x y z).map some else .ok (some [x,z]) := by
  cases nn <;> cases checked
  · rfl
  · exact sortedPair x y z
  · rfl
  · rfl

theorem implicitNull (checked : Bool) (n : Option Int) :
    run .integer ((Constraints.mk true checked).check .integer) n = .error "23502" := by
  rfl

inductive Plan (r : Routine) where
  | writes (p : DomainProof r) (f : Form) (h : p.plan = f.plan)
  | positive (p : PositiveProof r)
  | equal (p : BodyEffects.OperationProof r) (name : Name) (h : p.plan = .equalArrays name)

def project? (r : Routine) : Option (Plan r) := do
  guard (r.schema.all (· == "public") && r.defaults.isEmpty && r.properties.all
    (fun | .volatility _ => true | _ => false) &&
    RoutineContract.headerSupportedWith r (fun _ => true) &&
    r.arguments.all (fun a => a.mode == .input && a.name.all (· != r.name)))
  if let some p := positiveProof? r then return .positive p
  if let some p := domainProof? r then
    match h : p.plan with
    | .text => return .writes p .text h
    | .integer => return .writes p .integer h
    | .integerPair => return .writes p .pair h
    | .orderedPair => return .writes p .overwrite h
    | _ => none
  let p ← BodyEffects.operationProof? r
  match h : p.plan with
  | .equalArrays t => return .equal p t h
  | _ => none

def Plan.target : Plan r → Name
  | .writes p .. => p.target
  | .positive p => p.target
  | .equal _ t _ => t

def Plan.base : Plan r → Nat
  | .writes _ f _ => f.baseOid
  | .positive _ => 23
  | .equal .. => 1007

def Plan.label : Plan r → String
  | .writes _ .text _ => "text-cast"
  | .writes _ .integer _ => "integer-local"
  | .writes _ .pair _ => "array-local"
  | .writes _ .overwrite _ => "overwrite-cell"
  | .positive p => match p.plan with
      | .implicitNull => "implicit-null"
      | .zero => "zero-initializer"
      | .decrement .. => "decrement"
  | .equal .. => "array-equality"

def Plan.pending (p : Plan r) : Json :=
  Json.mkObj [("kind","domain-input"),("stage","function-invocation"),("invocation","unresolved"),
    ("domain",toJson p.target),("baseOid",toJson p.base),("operation",toJson p.label),
    ("obligations",toJson ["registered-declaration","visible-domain","complete-checks","evaluated-inputs"]),
    ("conditions",toJson ["The public domain uses the indicated base and no default. Supply notNull and the complete CHECK list. Each local assignment must satisfy its domain before the next operation."])]

private def integer? (value : Json) : Option (Option Int) := do
  let .int i ← InvocationFlow.decodeValue ⟨.int,[]⟩ value | none
  return i

private def array? (value : Json) : Option (Option (List (Option Int))) := do
  let .vector xs ← InvocationFlow.decodeValue ⟨.array .int,[]⟩ value | none
  return xs

private def args? : (p : Form) → List Json → Option p.Args
  | .integer,[x] => integer? x
  | .text,[.null] => some none
  | .text,[.str s] => do guard (!s.contains '\u0000' && s.utf8ByteSize ≤ 1048576); return some s
  | .pair,[x,y] => do return (← integer? x,← integer? y)
  | .overwrite,[x,y,z] => do return (← integer? x,← integer? y,← integer? z)
  | _,_ => none

private def encode : (p : Form) → p.Value → Json
  | .integer,v => toJson (α := Option Int) v
  | .text,v => toJson (α := Option String) v
  | .pair,v => toJson (α := Option (List (Option Int))) v
  | .overwrite,v => toJson (α := Option (List (Option Int))) v

/-- The typed expression plan agrees with the original ordered-pair
judgment for every overwrite, including null inputs and null cells. -/
theorem orderedAgreement (nn : Bool) (x y z : Option Int) :
    run .overwrite (DomainChecks.check nn [.compare .lt (.cell .overwrite 1) (.cell .overwrite 2)]) (x,y,z) =
    run .overwrite ((Constraints.mk nn true).check .overwrite) (x,y,z) := by
  let test : DomainChecks.Test .overwrite := .compare .lt (.cell .overwrite 1) (.cell .overwrite 2)
  have pair (a b : Option Int) : DomainChecks.check nn [test] (some [a,b]) =
      (Constraints.mk nn true).check .overwrite (some [a,b]) := by
    cases a <;> cases b <;> simp [test,DomainChecks.check,DomainChecks.isNull,
      DomainChecks.Test.eval,DomainChecks.Number.eval,DomainChecks.Vector.read,
      DomainChecks.compareInt,Constraints.check,increasing,ordered,guard]
    split <;> split <;> first | rfl | omega
  have initial : DomainChecks.check nn [test] none = (Constraints.mk nn true).check .overwrite none := by
    cases nn <;> rfl
  change assign (DomainChecks.check nn [test]) (some [x,z]) [none,some [x,y]] = _
  simp only [run,writes,assign,initial,pair]

/-- Domain parameters have already been checked at the call boundary.
Each local write rechecks the full domain, as does the computed return.
A failing subtraction precedes assignment and cannot be a CHECK failure. -/
def write (nn : Bool) (tests : List (DomainChecks.Test .integer)) (x : Option Int) :
    Except String (Option Int) :=
  match DomainChecks.check nn tests x with
  | some code => .error code
  | none => .ok x

def decrement (x : Option Int) (byAmount : Nat) : Except String (Option Int) := do
  let some n := x | return none
  let m := n - Int.ofNat byAmount
  if InvocationFlow.OutOfRange m then throw "22003"
  return some m

def positiveRun (nn : Bool) (tests : List (DomainChecks.Test .integer))
    (init x : Option Int) (amounts : Option (Nat × Nat)) : Except String (Option Int) := do
  let _ ← write nn tests init
  let some (a,b) := amounts | return x
  let y ← write nn tests (← decrement x a)
  write nn tests (← decrement y b)

private theorem bindOk (x : Except String α) (f : α → Except String β) (z : β) :
    (x >>= f) = .ok z ↔ ∃ y, x = .ok y ∧ f y = .ok z := by
  change Except.bind x f = .ok z ↔ _
  cases x <;> simp [Except.bind]

theorem writeOk (nn : Bool) (tests : List (DomainChecks.Test .integer)) (x y : Option Int) :
    write nn tests x = .ok y ↔ x = y ∧ DomainChecks.Admitted nn tests x := by
  rw [← DomainChecks.check_iff nn tests x]
  cases h : DomainChecks.check nn tests x <;> simp [write,h]

/-- Both intermediate values must fit int4 and be admitted by the full
domain. Knowing only that the final result would be allowed is insufficient. -/
theorem decrementOk (nn : Bool) (tests : List (DomainChecks.Test .integer))
    (init x result : Option Int) (a b : Nat) :
    positiveRun nn tests init x (some (a,b)) = .ok result ↔
    DomainChecks.Admitted nn tests init ∧ ∃ y, decrement x a = .ok y ∧
      DomainChecks.Admitted nn tests y ∧ decrement y b = .ok result ∧
        DomainChecks.Admitted nn tests result := by
  simp [positiveRun,bindOk,writeOk,and_assoc]
  intro _
  constructor
  · rintro ⟨y,first,allowed,z,second,rfl,last⟩
    exact ⟨y,first,allowed,second,last⟩
  · rintro ⟨y,first,allowed,second,last⟩
    exact ⟨y,first,allowed,result,second,rfl,last⟩

theorem decrementLayers (layers : List (DomainLayers.Layer .integer))
    (init x result : Option Int) (a b : Nat) :
    positiveRun (DomainLayers.combine layers).notNull (DomainLayers.combine layers).tests
        init x (some (a,b)) = .ok result ↔
    (∀ l ∈ layers, l.permits init) ∧ ∃ y, decrement x a = .ok y ∧
      (∀ l ∈ layers, l.permits y) ∧ decrement y b = .ok result ∧
        ∀ l ∈ layers, l.permits result := by
  have admissible (v : Option Int) : DomainChecks.Admitted (DomainLayers.combine layers).notNull
      (DomainLayers.combine layers).tests v ↔ ∀ l ∈ layers, l.permits v :=
    DomainLayers.combine_iff layers v
  simp only [decrementOk,admissible]

theorem initializationFirst (nn : Bool) (tests : List (DomainChecks.Test .integer))
    (init x : Option Int) (amounts : Option (Nat × Nat))
    (bad : DomainChecks.check nn tests init = some code) :
    positiveRun nn tests init x amounts = .error code := by
  simp [positiveRun,write,bad]
  rfl

def positiveValues? {r : Routine} (w : PositiveProof r) :
    Option (Option Int × Option (Nat × Nat)) := do
  match w.plan with
  | .implicitNull => return (none,none)
  | .zero => return (some 0,none)
  | .decrement a b =>
    -- The original positive-only rule can ignore a positive initializer.
    -- A general CHECK may reject its exact value.
    let .plpgsql (.declared [.scalar ⟨_,_,_,_,some (.literal (.int n))⟩] _ _) := r.body | none
    return (some (Int.ofNat n),some (a,b))

def equalArrays (a b : Option (List (Option Int))) : Option Bool := do
  return (← a) == (← b)

private def execute? (p : Plan r) (desc : Json) (args : List Json) :
    Option (Except String Json) := do
  match p with
  | .writes _ f _ =>
    let ⟨nn,tests⟩ ← DomainLayers.compile? p.target f desc
    return (run f (DomainChecks.check nn tests) (← args? f args)).map (encode f)
  | .positive w =>
    let ⟨nn,tests⟩ ← DomainLayers.compile? p.target .integer desc
    let [x] := args | none
    let i ← integer? x
    guard (DomainChecks.check nn tests i).isNone
    let (init,amounts) ← positiveValues? w
    return (positiveRun nn tests init i amounts).map toJson
  | .equal .. =>
    let ⟨nn,tests⟩ ← DomainLayers.compile? p.target .pair desc
    let [x,y] := args | none
    let a ← array? x
    let b ← array? y
    guard ((DomainChecks.check nn tests a).isNone && (DomainChecks.check nn tests b).isNone)
    return .ok (toJson (equalArrays a b))

private def instantiate? (p : Plan r) (doc : Json) : Option (Except String Json) := do
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all (fun field =>
    ["tables","plpgsqlLocalBinding","routineInvocationArguments","routineInvocationNulls"].contains field.1))
  let desc ← obj.get? "plpgsqlLocalBinding"
  guard (InitialCatalog.hasType? none p.target == some false)
  let args := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  if let some flags := obj.get? "routineInvocationNulls" then
    guard (flags == toJson (args.map (· == .null)))
  execute? p desc args

structure Call (p : Plan r) (doc : Json) where
  outcome : Except String Json
  bound : instantiate? p doc = some outcome

def check? (p : Plan r) (doc : Json) : Option (Call p doc) :=
  match h : instantiate? p doc with
  | some v => some ⟨v,h⟩
  | none => none

def Call.report {p : Plan r} (call : Call p doc) : Json :=
  let fields := match call.outcome with
    | .error code => [("sqlstate",toJson code)]
    | .ok value => [("sqlstate",toJson "00000"),("result",value)]
  Json.mkObj ([("domain",toJson p.target),("baseOid",toJson p.base),("operation",toJson p.label)] ++ fields)

def conditions := [
  "The installed declaration uses the supplied public domain. The description covers every layer from the target down to its stock base, including nullability and checks. There are no defaults, shadowing, additional casts or hooks. Arguments are evaluated before entry and any input domains already hold.",
  "Array values are empty or one-dimensional with lower bound one. Each supplied helper is installed as written and receives VALUE alone for exactly one CHECK. Stock functions, integer operators, array_eq and deterministic text comparison apply. A failed initialization stops before subsequent writes."]

end SQLean.PLpgSQL.DomainCalls
