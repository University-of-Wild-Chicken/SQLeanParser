import SQLean.PLpgSQL.BodyEffects
import SQLean.PLpgSQL.CompositeArithmetic
import SQLean.RoutineContract.CompositeArguments

/-! One invocation of a composite argument function. The body projection
comes from BodyEffects. Field position and width are checked again against
the visible row. A NULL input datum and a non-NULL all-NULL row have the
same IS NULL test, but only the first has a true argument null flag. -/
namespace SQLean.PLpgSQL.CompositeTransfer
open Advanced SelectContract BodyEffects
open Lean (Json toJson)

inductive Plan where
  | state (ty : Name) (action : StateAction)
  | predicate (ty field : Name) (limit : Nat)

def Plan.target : Plan → Name
  | .state t _ | .predicate t .. => t

inductive Derived (r : Routine) : Plan → Prop where
  | state (cert : StateProof r) : Derived r (.state cert.target cert.action)
  | predicate (cert : OperationProof r) (h : cert.plan = .compareField t f n) :
      Derived r (.predicate t f n)

structure Projection (r : Routine) where
  plan : Plan
  derived : Derived r plan

def project? (r : Routine) : Option (Projection r) := do
  guard (r.schema.all (· == "public") && r.defaults.isEmpty &&
    (r.properties matches [] | [.volatility "volatile"] | [.volatility "stable"] | [.volatility "immutable"]) &&
    RoutineContract.headerSupportedWith r (fun _ => true) &&
    r.arguments.all fun a => a.name.all (fun n => localNameValid n && n != r.name))
  if let some p := stateProof? r then return ⟨_,.state p⟩
  let p ← operationProof? r
  match h : p.plan with
  | .compareField t f n => return ⟨.predicate t f n,.predicate p h⟩
  | _ => none

def Plan.label : Plan → String
  | .state _ (.transition ..) => "accumulate"
  | .state _ (.finish _ (some _)) => "divide"
  | .state _ (.finish _ none) => "narrow"
  | .predicate .. => "compare"

def Plan.fields : Plan → List Name
  | .state _ (.transition a b) | .state _ (.finish a (some b)) => [a,b]
  | .state _ (.finish a none) | .predicate _ a _ => [a]

def Plan.pending (p : Plan) : Json :=
  Json.mkObj [("kind","composite-input"),("stage","function-invocation"),("invocation","unresolved"),
    ("type",toJson p.target),("operation",toJson p.label),("fields",toJson p.fields),
    ("obligations",toJson ["registered-declaration","visible-composite-type","typed-input-values"]),
    ("conditions",toJson ["The first argument has the indicated row type with smallint, integer, bigint or supported NUMERIC arithmetic fields. Stock operators apply to the evaluated arguments."])]

open CompositeArithmetic

inductive Cell where
  | number (width : Width) (value : Option Int)
  | flag (value : Option Bool)
  | text (value : Option String)

def Cell.isNull : Cell → Bool
  | .number _ x => x.isNone
  | .flag x => x.isNone
  | .text x => x.isNone

def Cell.report : Cell → Json
  | .number _ x => toJson x
  | .flag x => toJson x
  | .text x => toJson x

def Cell.scalar : Cell → ScalarType
  | .number w _ => w.scalar
  | .flag _ => .bool
  | .text _ => .text

def Cell.assign (v : Cell) (n : Option Int) : Cell :=
  match v with
  | .number w _ => .number w n
  | other => other

theorem Cell.assign_scalar (v : Cell) (n : Option Int) : (v.assign n).scalar = v.scalar := by
  cases v <;> rfl

abbrev Row := List (Name × Cell)

def allNull (row : Row) := row.all (fun f => f.2.isNull)

theorem allNull_iff (row : Row) :
    allNull row ↔ ∀ name v, (name,v) ∈ row → v.isNull := by
  simp [allNull,List.all_eq_true]

/-- A field assignment does not discard the other attributes of the
input record. In the initialization branch all other fields are NULL. -/
def store (row : Row) (total count : Name) (x y : Option Int) : Row :=
  row.map fun (k,v) => (k, if k == total then v.assign x else if k == count then v.assign y else v)

theorem store_preserves (h : (name,v) ∈ row) (a : name ≠ total) (b : name ≠ count) :
    (name,v) ∈ store row total count x y := by
  exact List.mem_map.mpr ⟨(name,v),h,by simp [a,b]⟩

theorem store_written (ha : (a,Cell.number l u) ∈ row) (hb : (b,Cell.number r v) ∈ row)
    (distinct : b ≠ a) :
    (a,Cell.number l x) ∈ store row a b x y ∧ (b,Cell.number r y) ∈ store row a b x y := by
  exact ⟨List.mem_map.mpr ⟨(a,.number l u),ha,by simp [Cell.assign]⟩,
    List.mem_map.mpr ⟨(b,.number r v),hb,by simp [distinct,Cell.assign]⟩⟩

def layout (row : Row) := row.map fun (k,v) => (k,v.scalar)

theorem store_layout (row : Row) (total count : Name) (x y : Option Int) :
    layout (store row total count x y) = layout row := by
  unfold layout store
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨k,v⟩ _
  simp only [Function.comp_apply]
  split <;> simp [Cell.assign_scalar,apply_ite Cell.scalar]

inductive Result where
  | state (row : Option Row)
  | number (value : Option Int)
  | predicate (value : Option Bool)

abbrev Outcome := Except String Result

/-- The transition checks the entire record for IS NULL. A NULL number
argument returns a NULL composite in either branch. Arithmetic is strict
only in the individual operand, not in the whole input record. -/
def accumulate (row : Row) (a b : Name) (l r : Width) (x y n : Option Int) : Outcome := do
  let some z := n | return .state none
  let fresh := allNull row
  let u ← if fresh then convert l (some z) else increment l x z
  let v ← if fresh then convert r (some 1) else increment r y 1
  return .state (some (store row a b u v))

theorem accumulate_null : accumulate row a b l r x y none = .ok (.state none) := rfl

theorem accumulate_update (present : allNull row = false) :
    accumulate row a b l r x y (some z) = (do
      let u ← convert l (x.map (· + z))
      let v ← convert r (y.map (· + 1))
      pure (.state (some (store row a b u v)))) := by
  simp [accumulate,present,increment_exact]

theorem accumulate_fresh (fresh : allNull row = true) :
    accumulate row a b l r x y (some z) = (do
      let u ← convert l (some z)
      pure (.state (some (store row a b u (some 1))))) := by
  simp [accumulate,fresh]
  cases r <;> rfl

/-- Each rule requires the actual numeric fields at the source names,
with the corresponding operand widths. The aggregate's non-dividing
finalizer needs only the total. -/
inductive Execution : Plan → Row → Option Int → Outcome → Prop where
  | transition (first : row.lookup a = some (.number l x))
      (second : row.lookup b = some (.number r y)) :
      Execution (.state ty (.transition a b)) row n (accumulate row a b l r x y n)
  | divide (first : row.lookup a = some (.number l x))
      (second : row.lookup b = some (.number r y)) :
      Execution (.state ty (.finish a (some b))) row none
        ((CompositeArithmetic.divide l r x y).map Result.number)
  | narrow (first : row.lookup a = some (.number l x)) :
      Execution (.state ty (.finish a none)) row none ((convert .i4 x).map Result.number)
  | compare (first : row.lookup a = some (.number l x)) :
      Execution (.predicate ty a k) row none
        (.ok (.predicate (x.map (fun v => decide (Int.ofNat k < v)))))

def evaluate (p : Plan) (row : Row) (n : Option Int) : Option Outcome := do
  match p, n with
  | .state _ (.transition a b), _ =>
    let some (.number l x) := row.lookup a | none
    let some (.number r y) := row.lookup b | none
    return accumulate row a b l r x y n
  | .state _ (.finish a (some b)), none =>
    let some (.number l x) := row.lookup a | none
    let some (.number r y) := row.lookup b | none
    return (divide l r x y).map Result.number
  | .state _ (.finish a none), none =>
    let some (.number _ x) := row.lookup a | none
    return (convert .i4 x).map Result.number
  | .predicate _ a k, none =>
    let some (.number _ x) := row.lookup a | none
    return .ok (.predicate (x.map (fun v => decide (Int.ofNat k < v))))
  | _, _ => none

theorem Execution.exact (h : Execution p row v result) : evaluate p row v = some result := by
  cases h <;> simp [evaluate, *]

theorem evaluate_iff : evaluate p row v = some out ↔ Execution p row v out := by
  refine ⟨?_,Execution.exact⟩
  intro h
  unfold evaluate at h
  split at h <;> repeat' first | contradiction | split at h
  all_goals
    cases h
    constructor <;> assumption

theorem Execution.unique (h : Execution p row v x) (k : Execution p row v y) : x = y :=
  Option.some.inj (h.exact.symm.trans k.exact)

private def number? (w : Width) (x : Json) : Option (Option Int) := do
  if x == .null then return none
  let n ← x.getInt?.toOption
  guard (x == toJson n && w.fits n)
  return some n

def cell? (ty : ScalarType) (x : Json) : Option Cell := do
  match ty with
  | .smallInt => return .number .i2 (← number? .i2 x)
  | .int32 => return .number .i4 (← number? .i4 x)
  | .int64 => return .number .i8 (← number? .i8 x)
  | .bool =>
    if x == .null then return .flag none
    return .flag (some (← x.getBool?.toOption))
  | .text =>
    if x == .null then return .text none
    let s ← x.getStr?.toOption
    guard (!s.toList.contains '\x00')
    return .text (some s)
  | _ => none

private def decodeRow? (decode : ScalarType → Json → Option α)
    (cols : List OutputColumn) (value : Json) : Option (List (Name × α)) := do
  let values ← if value == .null then some (List.replicate cols.length Json.null)
    else (value.getArr?.toOption.map Array.toList)
  guard (values.length == cols.length)
  (cols.zip values).mapM fun (c,x) => do
    return (c.name,← decode c.type.base x)

/-- Share descriptor, arity, positional and null-flag checks between row interpreters. -/
def inputsBy? (decode : ScalarType → Json → Option α)
    (catalog : Catalog) (r : Routine) (p : Plan) (doc : Json) :
    Option (List (Name × α) × Option Int) := do
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","routineInvocationArguments","routineInvocationNulls"].contains k)
  let inputs := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  guard (inputs.length == r.arguments.length)
  if let some flags := obj.get? "routineInvocationNulls" then
    guard (flags == toJson (inputs.map (· == .null)))
  let a :: _ := r.arguments | none
  let x :: tail := inputs | none
  let row ← RoutineContract.CompositeArguments.resolveRow? false catalog a
  guard (row.identity.name == p.target)
  let fields ← decodeRow? decode row.columns x
  match p, tail with
  | .state _ (.transition ..), [v] => return (fields,← number? .i4 v)
  | .state _ (.finish ..), [] | .predicate .., [] => return (fields,none)
  | _, _ => none

def inputs? (catalog : Catalog) (r : Routine) (p : Plan) (doc : Json) :
    Option (Row × Option Int) :=
  inputsBy? cell? catalog r p doc

structure Call (catalog : Catalog) {r : Routine} (p : Projection r) (doc : Json) where
  row : Row
  argument : Option Int
  inputs : inputs? catalog r p.plan doc = some (row,argument)
  outcome : Outcome
  proof : Execution p.plan row argument outcome

theorem Call.unique (a b : Call catalog p doc) : a.outcome = b.outcome := by
  obtain ⟨row,v,ha,x,hx⟩ := a
  obtain ⟨row',v',hb,y,hy⟩ := b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
  exact hx.unique hy

def bind? (catalog : Catalog) (r : Routine) (projection : Projection r) (doc : Json) :
    Option (Call catalog projection doc) :=
  match inputs : inputs? catalog r projection.plan doc with
  | none => none
  | some (row,arg) =>
    match h : evaluate projection.plan row arg with
    | none => none
    | some out => some ⟨row,arg,inputs,out,evaluate_iff.mp h⟩

/-- Every execution with these decoded arguments yields a certificate,
including the executions which stop with an arithmetic error. -/
theorem bind_iff :
    (bind? catalog r p doc).isSome ↔ Nonempty (Call catalog p doc) := by
  constructor
  · intro has
    exact ⟨(bind? catalog r p doc).get has⟩
  · rintro ⟨⟨row,n,inputs,out,proof⟩⟩
    unfold bind?
    split
    · simp_all
    · split
      · simp_all [proof.exact]
      · rfl

def Call.report {p : Projection r} (c : Call catalog p doc) : Json :=
  let p := p.plan
  let fields := [("type",toJson p.target),("operation",toJson p.label),
    ("columns",toJson (c.row.map Prod.fst))]
  let outcome := match c.outcome with
    | .error code => [("sqlstate",toJson code)]
    | .ok v =>
      let value := match v with
        | .predicate x => toJson x
        | .number x => toJson x
        | .state none => Json.null
        | .state (some fields) => Json.mkObj (fields.map fun (name,cell) => (name,cell.report))
      [("sqlstate",toJson "00000"),("result",value)]
  Json.mkObj (fields ++ outcome)

def conditions : List String :=
  ["The installed function uses the unique visible composite descriptor with the supplied positional arguments. NULL flags describe the input datums before field access.",
   "Stock integer arithmetic, field access, row_to_json and casts apply. NOTICE formatting succeeds. Registration and evaluation of call arguments are separate."]

end SQLean.PLpgSQL.CompositeTransfer
