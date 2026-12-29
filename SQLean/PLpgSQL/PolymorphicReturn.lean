import SQLean.PLpgSQL.PolymorphicEntry

/-! Parameter-independent validity of single RETURN programs. We quantify
over resolved invocation frames, keeping concrete overload resolution and
CREATE separate. A direct read performs no cast. A scalar subscript can
yield SQL NULL, including on a multidimensional input. -/
namespace SQLean.PLpgSQL.PolymorphicReturn
open Advanced RoutineContract OutputShape
open Lean (Json toJson)

variable {r : Routine} {s : Shape} {e : Advanced.Expr}

/-- An instruction typed against the source AST and the original family
variables. In particular an index preserves the *same* family bit. -/
inductive Read (r : Routine) : Advanced.Expr → Shape → Type where
  | copy (pos : inputPosition (inputArgs r) x = some i)
      (arg : inputShape r x = some t) : Read r x t
  | index (pos : inputPosition (inputArgs r) x = some i)
      (arg : inputShape r x = some (.array b)) (fits : n < 2147483648) :
      Read r (.subscript x [.index (.literal (.int n))]) (.elem b)
  | boolean (v : Bool) : Read r (.literal (.bool v)) .bool

def compile (r : Routine) : (e : Advanced.Expr) → Option ((t : Shape) × Read r e t)
  | .literal (.bool v) => return ⟨.bool,.boolean v⟩
  | .subscript x [.index (.literal (.int n))] =>
    match pos : inputPosition (inputArgs r) x, arg : inputShape r x with
    | some _,some (.array b) => do
      if fits : n < 2147483648 then return ⟨.elem b,.index pos arg fits⟩
      none
    | _,_ => none
  | x =>
    match pos : inputPosition (inputArgs r) x, arg : inputShape r x with
    | some _,some t => return ⟨t,.copy pos arg⟩
    | _,_ => none

/-- The array payload distinguishes a one-dimensional vector from other
ranks. A direct return preserves every dimension, lower bound and cell. -/
structure ArrayValue (α : Type) where
  axes : List (Int × Nat)
  cells : List (Option α)
  rank : axes.length ≤ 6
  size : cells.length = (if axes.isEmpty then 0 else (axes.map Prod.snd).prod)

def ArrayValue.get (a : ArrayValue α) (n : Int) : Option α :=
  match a.axes with
  | [(lower,_)] => ContainerBody.Vector.index ⟨lower,a.cells⟩ n
  | _ => none

theorem ArrayValue.otherRank (a : ArrayValue α) (n : Int) (h : a.axes.length ≠ 1) :
    a.get n = none := by
  cases a with
  | mk axes cells rank size =>
    cases axes with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => exact absurd rfl h
      | cons => rfl

theorem ArrayValue.atOffset (a : ArrayValue α) (shape : a.axes = [(lo,sz)]) (i : Nat) :
    a.get (lo + i) = a.cells[i]?.join := by
  simp only [get,shape]
  exact ContainerBody.Vector.in_bounds ⟨lo,a.cells⟩ i

def Datum (σ : Shape → Type) : Shape → Type
  | .array b => ArrayValue (σ (.elem b))
  | .elem b => σ (.elem b)
  | .bool => Bool
  | t => σ t

structure Frame (r : Routine) (σ : Shape → Type) where
  read : {t : Shape} → ContainerBody.Ref r t → Option (Datum σ t)
  flags : List Bool
  width : flags.length = (inputArgs r).length
  actual : ∀ {t : Shape} (a : ContainerBody.Ref r t), flags[a.index]? = some (read a).isNone

variable {σ : Shape → Type}

private theorem slot (pos : inputPosition (inputArgs r) x = some i)
    (arg : inputShape r x = some s) : ContainerBody.slotShape r i = some s := by
  simp [inputShape,pos] at arg
  unfold ContainerBody.slotShape
  exact arg

def Read.eval (f : Frame r σ) : Read r e s → Option (Datum σ s)
  | .copy pos arg => f.read ⟨_,slot pos arg⟩
  | .index (n := n) pos arg _ => (f.read ⟨_,slot pos arg⟩).bind fun a => a.get n
  | .boolean v => some v

/-- A type derivation uses the selected type variables for every
read. The Boolean rule has no family variable or cast. -/
inductive Typed (binding : Binding r) : Advanced.Expr → SelectContract.ScalarType → Prop where
  | target (h : OutputShape.Typed binding x t) : Typed binding x t
  | boolean (v : Bool) : Typed binding (.literal (.bool v)) .bool

theorem Read.typed (op : Read r e s) (binding : Binding r) :
    Typed binding e (binding.resolve s) := by
  cases op with
  | copy _ arg => exact .target (.read arg)
  | @index x i b n _ arg fits =>
    exact .target (.index (.read (s := .array b) arg) fits)
  | boolean v => exact .boolean v

structure Witness (r : Routine) where
  family : PolymorphicEntry.Witness r
  scalar : (r.result != .procedure) = true
  expr : Advanced.Expr
  source : r.body = .plpgsql (.returnValue expr .done)
  shape : Shape
  op : Read r expr shape
  output : (outputTypes r).mapM shape? = some [shape]

def certify (r : Routine) : Option (Witness r) := do
  let family ← PolymorphicEntry.certify r
  if scalar : (r.result != .procedure) = true then
    match source : r.body with
    | .plpgsql (.returnValue expr .done) =>
      let ⟨s,op⟩ ← compile r expr
      if output : (outputTypes r).mapM shape? = some [s] then
        return ⟨family,scalar,expr,source,s,op,output⟩
      none
    | _ => none
  else none

/-- A STRICT bypass and a RETURN of SQL NULL are distinct steps. -/
inductive Result (α : Type) where
  | bypass
  | returned (value : Option α)

def Witness.run (w : Witness r) (f : Frame r σ) : Option (Result (Datum σ w.shape)) := do
  match ← nullInputAction? r f.flags with
  | .returnNull => return .bypass
  | .enterBody => return .returned (w.op.eval f)
  | .returnEmptySet => none

theorem Witness.exact (w : Witness r) (f : Frame r σ) :
    w.run f = some (if w.family.behavior.strict && f.flags.contains true then
      .bypass else .returned (w.op.eval f)) := by
  simp [run,nullInputAction?,guard,w.scalar,f.width,w.family.properties,Except.toOption]
  split <;> simp_all
  have single := w.family.single
  cases h : effectiveResult r <;> simp [h] at *

theorem Witness.valid (w : Witness r) (binding : Binding r) (f : Frame r σ) :
    r.body = .plpgsql (.returnValue w.expr .done) ∧
    (outputTypes r).mapM shape? = some [w.shape] ∧
    Typed binding w.expr (binding.resolve w.shape) ∧
    ∃ result, w.run f = some result :=
  ⟨w.source,w.output,w.op.typed binding,_,w.exact f⟩

def Read.token : Read r e s → Json
  | .copy (i := i) _ _ => ContainerBody.op "input" [toJson (i + 1)]
  | .index (i := i) (n := n) _ _ _ => ContainerBody.op "index" [toJson (i + 1),toJson n]
  | .boolean v => ContainerBody.op "boolean" [toJson v]

def conditions : List String := [
  "An installed PostgreSQL 16.15 PL/pgSQL function after successful family resolution, argument evaluation, compatible-type coercion and PL/pgSQL argument compilation. No specific call or concrete output descriptor is assumed.",
  "Stock unshadowed types and array subscripting, ordinary typed values and sufficient resources. The null-input policy applies before the single RETURN."]

def Witness.report (w : Witness r) : Json :=
  Json.mkObj [("stage","function-invocation"),("scope","all-resolved-calls"),
    ("strict",toJson w.family.behavior.strict),("operation",w.op.token),
    ("inputs",toJson ((inputArgs r).filterMap (fun a => (shape? a.type).map label))),
    ("result",toJson (label w.shape))]

end SQLean.PLpgSQL.PolymorphicReturn
