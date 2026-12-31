import SQLean.RoutineContract.OutputShape

/-!
Conditional output derivations for SQL routines with generated integer
indices, type-dependent operators, anonymous record results or CALL.
The premises are predicates on a substitution, not lists of sample calls.
-/
namespace SQLean.RoutineContract.OutputShape.Guarded
open Advanced SelectContract

inductive Need where
  | none
  | add (compatible : Bool)
  | offset (compatible : Bool)
  | minimum (compatible : Bool)
  | ordered (compatible : Bool)
  | equality (compatible : Bool)
  | assignment (compatible : Bool)
  deriving DecidableEq

def ClosedAdd (x y : ScalarType) : Prop :=
  binarySignature .add (some ⟨x,true⟩) (some ⟨y,true⟩) = some (some ⟨x,true⟩)

def Ordered (t : ScalarType) : Prop :=
  extremumSignature [.known ⟨t,true⟩, .known ⟨t,true⟩] = some ⟨t,true⟩

def Need.predicate (elem : Bool → ScalarType) : Need → Prop
  | .none => True
  | .add b => ClosedAdd (elem b) (elem b)
  | .offset b => ClosedAdd (elem b) .int32
  | .ordered b => Ordered (elem b)
  | .minimum b => aggregateSignature .min (elem b) = some (elem b) ∧ Ordered (elem b)
  | .equality b =>
    (distinctSignature (.known ⟨elem b,true⟩) (.known ⟨elem b,true⟩)).isSome = true
  | .assignment b => sqlResultAssignable .int32 (elem b) = true

def Need.holds (v : Binding r) (n : Need) : Prop := n.predicate v.element

instance (n : Need) (elem : Bool → ScalarType) : Decidable (n.predicate elem) := by
  cases n <;> unfold Need.predicate <;> first
    | exact inferInstance
    | unfold ClosedAdd; exact inferInstance
    | unfold Ordered; exact inferInstance

/-- Executable side conditions are the same propositions used to derive
each guarded result. In particular, success in the finite family checker
is never used to infer that a predicate holds. -/
def Need.test (n : Need) (elem : Bool → ScalarType) : Bool := decide (n.predicate elem)

theorem Need.test_iff (n : Need) (v : Binding r) : n.test v.element = true ↔ n.holds v := by
  simp only [Need.test, Need.holds, decide_eq_true_eq]

/-- Only scalar integer generators are in scope. Inspect numbered
parameters at the generator site so that the right side of a cross join
cannot capture a named input from its left side. -/
private def generator (r : Routine) (src : Advanced.From) : Option (Name × Name) := do
  let .rangeFunction (.call path args) (some alias) cols false false := src | none
  let col ← match cols with
    | [] => some alias
    | [x] => some x
    | _ => none
  match builtinName path, args with
  | some "generate_subscripts", [.parameter p, .literal (.int dim)] =>
    guard (dim < 2147483648 && (inputShape r (.parameter p) matches some (.array _)))
  | some "generate_series", [.call lo [.parameter p, .literal (.int i)],
      .call hi [.parameter q, .literal (.int j)]] =>
    guard (builtinName lo == some "array_lower" && builtinName hi == some "array_upper" &&
      i < 2147483648 && j < 2147483648 && (inputShape r (.parameter p) matches some (.array _)) &&
      (inputShape r (.parameter q) matches some (.array _)))
  | _, _ => none
  -- PostgreSQL clips identifiers on a character boundary at 63 bytes.
  -- Compare names only when clipping cannot introduce a shadowing column.
  guard (exactIdentifier alias && exactIdentifier col)
  guard (!(inputArgs r).any (fun a => a.name == some alias || a.name == some col))
  return (alias,col)

def scoped? (r : Routine) : Option (List Name × List Advanced.SelectItem) := do
  guard (signatureNamesValid r && !r.arguments.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && hasPolySignature r)
  guard ((inputArgs r).all fun a => a.name.all exactIdentifier)
  let .quoted [.query ⟨.select ⟨items,src,none,[],none,false,[]⟩,
          [],false,[],limit,none,[],false⟩] := r.body | none
  guard (limit.isNone || (limit matches some (.literal (.int 1))))
  match src with
  | none => return ([],items)
  | some (.join .cross a b .none)
  | some (.join .cross a b .comma) =>
    let (x,i) ← generator r a
    let (y,j) ← generator r b
    guard (x != y && i != j)
    return ([i,j],items)
  | some s => return ([(← generator r s).2],items)

/-- The premise for each overload is local to that typed node. In
particular a successful homogeneous sum cannot justify a mixed sum. -/
inductive ExprTypeOf (v : Binding r) (cols : List Name) : Advanced.Expr → ScalarType → Prop where
  | base (proof : Typed v e t) : ExprTypeOf v cols e t
  | index (slot : Typed v e (.array t)) (bound : n ∈ cols) :
      ExprTypeOf v cols (.subscript e [.index (.column none n none)]) t
  | indexPair (slot : Typed v e (.array t)) (first : n ∈ cols) (second : m ∈ cols) :
      ExprTypeOf v cols (.subscript e [.index (.column none n none),.index (.column none m none)]) t
  | add (left : ExprTypeOf v cols x t) (right : ExprTypeOf v cols y u) (closed : ClosedAdd t u) :
      ExprTypeOf v cols (.binary .add x y) t
  | arrayPair (left : ExprTypeOf v cols x t) (right : ExprTypeOf v cols y t) (scalar : ArrayElement t) :
      ExprTypeOf v cols (.array [x,y]) (.array t)
  | min (arg : ExprTypeOf v cols e t) (matched : aggregateSignature .min t = some t) :
      ExprTypeOf v cols (.aggregate .min e false) t
  | least (left : ExprTypeOf v cols x t) (right : ExprTypeOf v cols y t) (ok : Ordered t) :
      ExprTypeOf v cols (.least [x,y]) t
  | greatest (left : ExprTypeOf v cols x t) (right : ExprTypeOf v cols y t) (ok : Ordered t) :
      ExprTypeOf v cols (.greatest [x,y]) t
  | distinct (left : ExprTypeOf v cols x t) (right : ExprTypeOf v cols y t)
      (ok : (distinctSignature (.known ⟨t,true⟩) (.known ⟨t,true⟩)).isSome = true) :
      ExprTypeOf v cols (.distinctFrom x y neg) .bool

abbrev Element (r : Routine) (cols : List Name) (e : Advanced.Expr) :=
  {b : Bool // ∀ v : Binding r, ExprTypeOf v cols e (v.element b)}

private def element (r : Routine) (cols : List Name) (e : Advanced.Expr) :
    Option (Element r cols e) := do
  match eq : e with
  | .subscript x [.index (.column none i none)] =>
    if hi : i ∈ cols then
      match h : inputShape r x with
      | some (.array b) => return ⟨b,fun v => eq.symm ▸
          ExprTypeOf.index (v := v) (t := v.element b) (.read h) hi⟩
      | _ => none
    else none
  | .subscript x [.index (.column none i none),.index (.column none j none)] =>
    if hi : i ∈ cols then
      if hj : j ∈ cols then
        match h : inputShape r x with
        | some (.array b) => return ⟨b,fun v => eq.symm ▸
            ExprTypeOf.indexPair (v := v) (t := v.element b) (.read h) hi hj⟩
        | _ => none
      else none
    else none
  | _ =>
    let ⟨.elem b,proof⟩ ← atom r e | none
    return ⟨b,fun v => .base (proof v)⟩

abbrev Inference (r : Routine) (cols : List Name) (e : Advanced.Expr) :=
  {result : Need × Shape // ∀ v : Binding r, result.1.holds v → ExprTypeOf v cols e (v.resolve result.2)}

private def infer (r : Routine) (cols : List Name) (e : Advanced.Expr) : Option (Inference r cols e) := do
  match eq : e with
  | .binary .add (.binary .add x y) z =>
    let ⟨b,l⟩ ← element r cols x
    let ⟨c,m⟩ ← element r cols y
    let ⟨d,u⟩ ← element r cols z
    if hc : c = b then
      if hd : d = b then
        return ⟨(.add b,.elem b), fun v h => eq.symm ▸ ExprTypeOf.add
          (.add (l v) (by subst c; exact m v) h) (by subst d; exact u v) h⟩
    none
  | .binary .add x (.literal (.int n)) =>
    let ⟨b,l⟩ ← element r cols x
    if fits : n < 2147483648 then return ⟨(.offset b,.elem b), fun v h => eq.symm ▸
      ExprTypeOf.add (l v) (.base (.int fits)) h⟩
    none
  | .binary .add x y =>
    let ⟨b,l⟩ ← element r cols x
    let ⟨c,m⟩ ← element r cols y
    if hc : c = b then return ⟨(.add b,.elem b), fun v h => eq.symm ▸
      ExprTypeOf.add (l v) (by subst c; exact m v) h⟩
    none
  | .array [.binary .add x (.literal (.int n)),.binary .add y (.literal (.int m))] =>
    let ⟨b,l⟩ ← element r cols x
    let ⟨c,u⟩ ← element r cols y
    if hc : c = b then
      if hn : n < 2147483648 then
        if hm : m < 2147483648 then
          return ⟨(.offset b,.array b), fun v h => eq.symm ▸
            ExprTypeOf.arrayPair (.add (l v) (.base (.int hn)) h)
              (.add (by subst c; exact u v) (.base (.int hm)) h) (v.scalar b)⟩
    none
  | .least [x,.aggregate .min y false] =>
    let ⟨.elem b,l⟩ ← atom r x | none
    let ⟨c,u⟩ ← element r cols y
    if hc : c = b then return ⟨(.minimum b,.elem b), fun v h => eq.symm ▸
      ExprTypeOf.least (t := v.element b) (.base (l v)) (.min (by subst c; exact u v) h.1) h.2⟩
    none
  | .greatest [x,.aggregate .min y false] =>
    let ⟨.elem b,l⟩ ← atom r x | none
    let ⟨c,u⟩ ← element r cols y
    if hc : c = b then return ⟨(.minimum b,.elem b), fun v h => eq.symm ▸
      ExprTypeOf.greatest (t := v.element b) (.base (l v)) (.min (by subst c; exact u v) h.1) h.2⟩
    none
  | .aggregate .min x false =>
    let ⟨b,l⟩ ← element r cols x
    return ⟨(.minimum b,.elem b), fun v h => eq.symm ▸ ExprTypeOf.min (l v) h.1⟩
  | .least [x,y] =>
    let ⟨b,l⟩ ← element r cols x
    let ⟨c,u⟩ ← element r cols y
    if hc : c = b then return ⟨(.ordered b,.elem b), fun v h => eq.symm ▸
      ExprTypeOf.least (l v) (by subst c; exact u v) h⟩
    none
  | .greatest [x,y] =>
    let ⟨b,l⟩ ← element r cols x
    let ⟨c,u⟩ ← element r cols y
    if hc : c = b then return ⟨(.ordered b,.elem b), fun v h => eq.symm ▸
      ExprTypeOf.greatest (l v) (by subst c; exact u v) h⟩
    none
  | .distinctFrom x y _ =>
    let ⟨b,l⟩ ← element r cols x
    let ⟨c,u⟩ ← element r cols y
    if hc : c = b then return ⟨(.equality b,.bool), fun v h => eq.symm ▸
      ExprTypeOf.distinct (l v) (by subst c; exact u v) h⟩
    none
  | _ =>
    let ⟨b,l⟩ ← element r cols e
    return ⟨(.none,.elem b), fun v _ => l v⟩

/-- CALL discards a SELECT result when there are no OUT slots. When
there are OUT slots the final coercion is distinct from expression typing.
For SETOF record the caller must supply the target row in this order. -/
inductive Results (v : Binding r) (cols : List Name) :
    List Advanced.SelectItem → List ScalarType → Prop where
  | one (proof : ExprTypeOf v cols e t) : Results v cols [.expression e a] [t]
  | indexed (bound : i ∈ cols) (proof : ExprTypeOf v cols e t) :
      Results v cols [.expression (.column none i none) a, .expression e b] [.int32,t]
  | out (proc : (r.result == .procedure) = true) (proof : ExprTypeOf v cols e t)
      (fits : n < 2147483648) (assign : sqlResultAssignable .int32 t = true) :
      Results v cols [.expression e a, .expression (.literal (.int n)) b] [t,t]
  | discard (proc : (r.result == .procedure) = true) :
      Results v cols [.expression (.cast .null ⟨.int,[]⟩) a] []

def declared? (r : Routine) : Option (List Shape) := do
  if anonymousSqlRecord r then
    guard (r.result matches .setOf _)
    let [a] := inputArgs r | none
    let .array b ← shape? a.type | none
    return [.int,.elem b]
  (outputTypes r).mapM shape?

structure Witness (r : Routine) where
  cols : List Name
  items : List Advanced.SelectItem
  need : Need
  outputs : List Shape
  source : scoped? r = some (cols, items)
  declared : declared? r = some outputs
  typed : ∀ v : Binding r, need.holds v → Results v cols items (outputs.map v.resolve)

private def checkTargets (r : Routine) (cols : List Name) (items : List Advanced.SelectItem) :
    Option {p : Need × List Shape // ∀ v : Binding r, p.1.holds v →
      Results v cols items (p.2.map v.resolve)} := do
  match eq : items with
  | [.expression (.cast .null ⟨.int,[]⟩) _] =>
    if proc : r.result == .procedure then
      return ⟨(.none,[]),fun v _ => eq.symm ▸ Results.discard (v := v) proc⟩
    none
  | [.expression e _] =>
    let ⟨(need,s),proof⟩ ← infer r cols e
    return ⟨(need,[s]), fun v h => eq.symm ▸ Results.one (proof v h)⟩
  | [.expression x _, .expression (.literal (.int n)) _] =>
    if proc : r.result == .procedure then
      if hn : n < 2147483648 then
        let ⟨b,left⟩ ← element r cols x
        return ⟨(.assignment b,[.elem b,.elem b]),fun v h => eq.symm ▸
          Results.out proc (left v) hn h⟩
    none
  | [.expression (.column none i none) _, .expression x _] =>
    if hi : i ∈ cols then
      let ⟨b,right⟩ ← element r cols x
      return ⟨(.none,[.int,.elem b]),fun v _ => eq.symm ▸ Results.indexed hi (right v)⟩
    none
  | _ => none

def certify (r : Routine) : Option (Witness r) := do
  match h : scoped? r with
  | some (cols,items) =>
    let ⟨(need,shapes),proof⟩ ← checkTargets r cols items
    if ok : declared? r = some shapes then
      return ⟨cols,items,need,shapes,h,ok,proof⟩
    none
  | none => none

private def condition : Need → String × Option Bool
  | .none => ("none",none)
  | .add b => ("homogeneousAddition",some b)
  | .offset b => ("integerOffset",some b)
  | .minimum b => ("orderedMinimum",some b)
  | .ordered b => ("ordering",some b)
  | .equality b => ("equality",some b)
  | .assignment b => ("integerAssignment",some b)

def report? (r : Routine) (axes : List (Option ScalarType × Option ScalarType)) : Option Lean.Json := do
  let w ← certify r
  let (op,axis) := condition w.need
  let applies ← axes.mapM fun (simple,common) => do
    if let some b := axis then guard (if b then common.isSome else simple.isSome)
    -- The predicate only reads its own axis. Absent axes are immaterial.
    return w.need.test (fun b => (if b then common else simple).getD .int32)
  return Lean.Json.mkObj [
    ("resultTypes", Lean.toJson (w.outputs.map label)),
    ("broadApplies", Lean.toJson applies),
    ("operation", Lean.toJson op), ("compatible", Lean.toJson axis),
    ("generatorColumns", Lean.toJson w.cols),
    ("callerRecord", Lean.toJson (anonymousSqlRecord r)),
    ("scope", Lean.toJson "After legal binding with scalar elements, linked stock ranges, compatible collations and the indicated stock operation. Anonymous records require the displayed caller types in order. No execution claim.")]

end SQLean.RoutineContract.OutputShape.Guarded
