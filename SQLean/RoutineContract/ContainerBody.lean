import SQLean.RoutineContract.OutputShape

/-!
Value-level SQL consequences for a single SELECT after polymorphic
binding. A NULL input is distinct from an empty range, empty multirange
or zero-dimensional empty array. Both polymorphic families may appear
in one row, with separate element carriers and linked container types.
-/
namespace SQLean.RoutineContract.ContainerBody
open Advanced SelectContract OutputShape

/-- Finite endpoints retain inclusivity. The absence of a bound means
unbounded, including for subtypes with an infinity value of their own. -/
structure Endpoint (α : Type) where
  value : α
  inclusive : Bool

structure Span (α : Type) where
  lower : Option (Endpoint α)
  upper : Option (Endpoint α)

/-- An empty range has no span. A multirange is a canonical sequence
of nonempty, ordered, disjoint spans from the same subtype. -/
abbrev Interval (α : Type) := Option (Span α)
abbrev Parts (α : Type) := List (Span α)

def endpoint (upper : Bool) (r : Option (Interval α)) : Option α := do
  let some s ← r | none
  (if upper then s.upper else s.lower).map Endpoint.value

def hull (xs : Parts α) : Option (Span α) := do
  let first ← xs.head?
  let last ← xs.getLast?
  return ⟨first.lower,last.upper⟩

theorem hull_empty : hull ([] : Parts α) = none := rfl

theorem hull_singleton (s : Span α) : hull [s] = some s := rfl

theorem hull_extrema (x y : Span α) (between : Parts α) :
    hull (x :: (between ++ [y])) = some ⟨x.lower,y.upper⟩ := by
  rw [show x :: (between ++ [y]) = (x::between) ++ [y] from rfl]
  unfold hull
  rw [List.getLast?_append]
  rfl

theorem merge_embed (x : Option (Interval α)) :
    (x.map Option.toList).map hull = x := by
  cases x with
  | none => rfl
  | some s => cases s <;> rfl

theorem multi_endpoint (upper : Bool) (x y : Span α) (between : Parts α) :
    endpoint upper (some (hull (x :: (between ++ [y])))) =
      (if upper then y.upper else x.lower).map Endpoint.value := by
  rw [hull_extrema]
  rfl

/-- Nonempty one-dimensional arrays carry the real lower bound. Empty
arrays have no dimensions, so no lower bound is observed or reused. -/
structure Vector (α : Type) where
  lower : Int
  cells : List (Option α)

def Vector.empty : Vector α := ⟨1,[]⟩

def Vector.index (a : Vector α) (i : Int) : Option α :=
  if i < a.lower then none else a.cells[(i - a.lower).toNat]?.join

theorem Vector.in_bounds (a : Vector α) (n : Nat) :
    a.index (a.lower + n) = a.cells[n]?.join := by
  have le : ¬ a.lower + ↑n < a.lower := by omega
  have sub : (a.lower + ↑n - a.lower).toNat = n := by omega
  rw [index, ite_eq_right le, sub]

theorem Vector.above (a : Vector α) (i : Int) (h : a.lower + a.cells.length ≤ i) :
    a.index i = none := by
  have outside : a.cells.length ≤ (i - a.lower).toNat := by omega
  simp [index,List.getElem?_eq_none outside]

theorem Vector.below (a : Vector α) (i : Int) (h : i < a.lower) :
    a.index i = none := by simp [index,h]

def push (front : Bool) (x : Option α) (a : Option (Vector α)) : Vector α :=
  let v := a.getD .empty
  ⟨if v.cells.isEmpty then 1 else v.lower,
    if front then x :: v.cells else v.cells ++ [x]⟩

theorem push_null (front : Bool) (x : Option α) : push front x none = ⟨1,[x]⟩ := by
  cases front <;> rfl

theorem push_boundary (x : Option α) (a : Option (Vector α)) :
    (push true x a).cells.head? = some x ∧ (push false x a).cells.getLast? = some x := by
  simp [push,List.getLast?_append]

def concat : Option (Vector α) → Option (Vector α) → Option (Vector α)
  | none, y => y
  | x, none => x
  | some x, some y =>
    if x.cells.isEmpty then some y else some ⟨x.lower,x.cells ++ y.cells⟩

theorem concat_cells (x y : Vector α) :
    (concat (some x) (some y)).map Vector.cells = some (x.cells ++ y.cells) := by
  rw [concat]
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h]
  · rfl

theorem concat_null (x : Option (Vector α)) :
    concat none x = x ∧ concat x none = x := by cases x <;> exact ⟨rfl,rfl⟩

def Cell (σ : Bool → Type) : Shape → Type
  | .elem b => σ b
  | .array b => Vector (σ b)
  | .range b => Interval (σ b)
  | .multi b => Parts (σ b)
  | .text => String
  | .int => Int32
  | .intArray => Vector Int32
  | .bool => Bool

/-- Numbered and named argument resolution both end in a proof of
membership in the input (IN, VARIADIC, INOUT) descriptor. -/
def slotShape (r : Routine) (i : Nat) := (inputArgs r)[i]?.bind fun a => shape? a.type

structure Ref (r : Routine) (s : Shape) where
  index : Nat
  typed : slotShape r index = some s

def reference (r : Routine) (e : Advanced.Expr) : Option ((s : Shape) × Ref r s) := do
  let i ← inputPosition (inputArgs r) e
  match h : slotShape r i with
  | none => none
  | some s => return ⟨s,i,h⟩

structure Frame (r : Routine) (σ : Bool → Type) where
  read : {s : Shape} → Ref r s → Option (Cell σ s)
  display : (b : Bool) → σ b → String
  asText : (b : Bool) → σ b → String

variable {r : Routine} {σ : Bool → Type} {b : Bool} {s : Shape}

def Ref.pos (x : Ref r s) := Lean.toJson (x.index + 1)

def op (name : String) (xs : List Lean.Json) := Lean.Json.arr ((Lean.toJson name :: xs).toArray)

inductive Scalar (r : Routine) (b : Bool) where
  | arg (x : Ref r (.elem b))
  | index (a : Ref r (.array b)) (n : Nat) (fits : n < 2147483648)
  | bound (x : Ref r (.range b)) (upper : Bool)
  | multiBound (x : Ref r (.multi b)) (upper : Bool)

def Scalar.run (f : Frame r σ) : Scalar r b → Option (σ b)
  | .arg x => f.read x
  | .index a n _ => (f.read a).bind fun xs => Vector.index xs n
  | .bound x side => endpoint side (f.read x)
  | .multiBound x side => endpoint side ((f.read x).map hull)

def Scalar.token : Scalar r b → Lean.Json
  | .arg x => op "input" [x.pos]
  | .index x n _ => op "index" [x.pos,Lean.toJson n]
  | .bound x side => op (if side then "upper" else "lower") [x.pos]
  | .multiBound x side => op (if side then "multiUpper" else "multiLower") [x.pos]

inductive ArrayExpr (r : Routine) (b : Bool) where
  | arg (x : Ref r (.array b))
  | make (head : Scalar r b) (rest : List (Scalar r b))
  | push (front : Bool) (x : Scalar r b) (a : Ref r (.array b))

def ArrayExpr.run (f : Frame r σ) : ArrayExpr r b → Option (Vector (σ b))
  | .arg a => f.read a
  | .make head tail => some ⟨1,(head :: tail).map (Scalar.run f)⟩
  | .push front x a => some (ContainerBody.push front (x.run f) (f.read a))

def ArrayExpr.token : ArrayExpr r b → Lean.Json
  | .arg x => op "input" [x.pos]
  | .make head rest => op "array" ((head::rest).map Scalar.token)
  | .push front x a => op (if front then "prepend" else "append") [x.token,a.pos]

/-- The order of array entries includes all NULL cells. -/
theorem ArrayExpr.construct (f : Frame r σ) (x : Scalar r b) (xs : List (Scalar r b)) (n : Nat) :
    ((ArrayExpr.make x xs).run f).bind (fun a => a.index (1 + (n : Int))) =
      ((x::xs)[n]?.bind (Scalar.run f)) := by
  let a : Vector (σ b) := ⟨1,(x::xs).map (Scalar.run f)⟩
  change a.index (a.lower + n) = _
  rw [a.in_bounds]
  unfold a
  simp only [List.getElem?_map]
  cases (x::xs)[n]? <;> rfl

/-- quote_nullable first uses a cast to text. For example, boolean
text casts produce true/false, unlike raw boolean output t/f. -/
def quoteNullable : Option String → String
  | none => "NULL"
  | some value =>
    let lead := if value.contains '\\' then "E'" else "'"
    lead ++ ((value.replace "\\" "\\\\").replace "'" "''") ++ "'"

theorem quote_null : quoteNullable none = "NULL" := rfl

def logText (fallback : Option String) (sep : String) (x y : Option String) :=
  (x <|> fallback).map fun start => start ++ sep ++ quoteNullable y

theorem log_null_left (sep : String) (y : Option String) : logText none sep none y = none := rfl

theorem log_null_fallback (start sep : String) :
    logText (some start) sep none none = some (start ++ sep ++ "NULL") := rfl

def greet (lead : String) (value : Option String) := value.map (lead ++ ·)

/-- Only an omitted text default is inserted. A supplied SQL NULL
preserves strict concatenation's NULL result. -/
theorem greet_default (lead fallback : String) :
    greet lead ((none : Option (Option String)).getD (some fallback)) = some (lead ++ fallback) ∧
    greet lead ((some none : Option (Option String)).getD (some fallback)) = none := ⟨rfl,rfl⟩

inductive Target (r : Routine) : Shape → Type where
  | read {s : Shape} (x : Ref r s) : Target r s
  | text (value : String) : Target r .text
  | scalar {b : Bool} (x : Scalar r b) : Target r (.elem b)
  | vector {b : Bool} (x : ArrayExpr r b) : Target r (.array b)
  | cat {b : Bool} (x y : ArrayExpr r b) : Target r (.array b)
  | embed {b : Bool} (x : Ref r (.range b)) : Target r (.multi b)
  | merge {b : Bool} (x : Ref r (.multi b)) : Target r (.range b)
  | prefixText {b : Bool} (lead : String) (arg : Ref r (.elem b)) : Target r .text
  | quote {b : Bool} (left : Ref r .text) (fallback : Option String) (sep : String)
      (arg : Ref r (.elem b)) : Target r .text
  | join {b : Bool} (x : Ref r (.array b)) (sep : Ref r .text) : Target r .text

def Target.run (f : Frame r σ) : Target r s → Option (Cell σ s)
  | .read x => f.read x
  | .text value => some value
  | .scalar x => x.run f
  | .vector x => x.run f
  | .cat x y => concat (x.run f) (y.run f)
  | .embed x => (f.read x).map Option.toList
  | .merge x => (f.read x).map hull
  | .prefixText lead x => greet lead ((f.read x).map (f.asText _))
  | .quote left fallback sep x => logText fallback sep (f.read left) ((f.read x).map (f.asText _))
  | .join x sep => do
    let xs ← f.read x
    let delim ← f.read sep
    return String.intercalate delim (Vector.cells xs |>.filterMap (·.map (f.display _)))

def Target.token : Target r s → Lean.Json
  | .read x => op "input" [x.pos]
  | .text x => op "text" [Lean.toJson x]
  | .scalar x => x.token
  | .vector x => x.token
  | .cat x y => op "concat" [x.token,y.token]
  | .embed x => op "multirange" [x.pos]
  | .merge x => op "range_merge" [x.pos]
  | .prefixText lead x => op "prefixText" [Lean.toJson lead,x.pos]
  | .quote left fallback sep x => op "quote" [left.pos,Lean.toJson fallback,Lean.toJson sep,x.pos]
  | .join x sep => op "array_to_string" [x.pos,sep.pos]

def scalar? (r : Routine) (e : Advanced.Expr) : Option ((b : Bool) × Scalar r b) := do
  match e with
  | .subscript x [.index (.literal (.int n))] =>
    let ⟨.array b,a⟩ ← reference r x | none
    if fits : n < 2147483648 then return ⟨b,.index a n fits⟩
    none
  | .call path [x] =>
    let fn ← builtinName path
    guard (fn == "lower" || fn == "upper")
    match ← reference r x with
    | ⟨.range b,a⟩ => return ⟨b,.bound a (fn == "upper")⟩
    | ⟨.multi b,a⟩ => return ⟨b,.multiBound a (fn == "upper")⟩
    | _ => none
  | _ =>
    let ⟨.elem b,a⟩ ← reference r e | none
    return ⟨b,.arg a⟩

def sameScalar? (r : Routine) (b : Bool) (e : Advanced.Expr) : Option (Scalar r b) := do
  let ⟨c,x⟩ ← scalar? r e
  if h : c = b then return h ▸ x
  none

private def push? (r : Routine) (front : Bool) (x xs : Advanced.Expr) :
    Option ((b : Bool) × ArrayExpr r b) := do
  let ⟨.array b,a⟩ ← reference r xs | none
  return ⟨b,.push front (← sameScalar? r b x) a⟩

def vector? (r : Routine) (e : Advanced.Expr) : Option ((b : Bool) × ArrayExpr r b) := do
  match e with
  | .array (x::xs) =>
    let ⟨b,head⟩ ← scalar? r x
    return ⟨b,.make head (← xs.mapM (sameScalar? r b))⟩
  | .call path [x,y] =>
    match ← builtinName path with
    | "array_prepend" => push? r true x y
    | "array_append" => push? r false y x
    | _ => none
  | _ =>
    let ⟨.array b,a⟩ ← reference r e | none
    return ⟨b,.arg a⟩

abbrev Column (r : Routine) := (s : Shape) × Target r s

def target? (r : Routine) (e : Advanced.Expr) : Option (Column r) := do
  if let some ⟨s,x⟩ := reference r e then return ⟨s,.read x⟩
  if let some ⟨b,x⟩ := scalar? r e then return ⟨.elem b,.scalar x⟩
  if let some ⟨b,x⟩ := vector? r e then return ⟨.array b,.vector x⟩
  match e with
  | .cast (.literal (.text x)) ⟨.text,[]⟩ => return ⟨.text,.text x⟩
  | .concat (.literal (.text lead)) (.cast x ⟨.text,[]⟩) =>
    let ⟨.elem _,arg⟩ ← reference r x | none
    return ⟨.text,.prefixText lead arg⟩
  | .concat (.concat left (.literal (.text sep))) (.call path [x]) =>
    guard (builtinName path == some "quote_nullable")
    let ⟨.elem _,arg⟩ ← reference r x | none
    let (ref,fallback) := match left with
      | .coalesce [z,.literal (.text value)] => (z,some value)
      | z => (z,none)
    let ⟨.text,lhs⟩ ← reference r ref | none
    return ⟨.text,.quote lhs fallback sep arg⟩
  | .concat x y =>
    if let some ⟨b,a⟩ := push? r true x y <|> push? r false y x then
      return ⟨.array b,.vector a⟩
    let ⟨b,a⟩ ← vector? r x
    let ⟨c,d⟩ ← vector? r y
    if h : c = b then return ⟨.array b,.cat a (h ▸ d)⟩
    none
  | .call path [x] =>
    match ← builtinName path, ← reference r x with
    | "range_merge", ⟨.multi b,a⟩ => return ⟨.range b,.merge a⟩
    | "multirange", ⟨.range b,a⟩ => return ⟨.multi b,.embed a⟩
    | _,_ => none
  | .call path [x,y] =>
    guard (builtinName path == some "array_to_string")
    let ⟨.array _,a⟩ ← reference r x | none
    let ⟨.text,sep⟩ ← reference r y | none
    return ⟨.text,.join a sep⟩
  | _ => none

def compile (r : Routine) : List Advanced.SelectItem → Option (List (Column r))
  | [] => some []
  | .expression e none :: rest => do
    let p ← target? r e
    return p :: (← compile r rest)
  | _ => none

abbrev Result (σ : Bool → Type) := (s : Shape) × Option (Cell σ s)

def execute (f : Frame r σ) (program : List (Column r)) : List (Result σ) :=
  program.map fun ⟨s,x⟩ => ⟨s,x.run f⟩

inductive Row (f : Frame r σ) : List Advanced.SelectItem → List (Result σ) → Prop where
  | nil : Row f [] []
  | cons {s : Shape} {x : Target r s} (head : target? r e = some ⟨s,x⟩) (tail : Row f items rest) :
      Row f (.expression e none :: items) (⟨s,x.run f⟩ :: rest)

/-- Replaying the typed program has exactly the same result as walking
the source targets in order. This also rejects aliases or extra items
even if their scalar values would agree. -/
theorem row_iff (f : Frame r σ) (items : List Advanced.SelectItem) (output : List (Result σ)) :
    Row f items output ↔ (compile r items).map (execute f) = some output := by
  induction items generalizing output with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h
      have : [] = output := Option.some.inj h
      subst output; exact .nil
  | cons item items ih =>
    constructor
    · intro h
      cases h with
      | cons head tail =>
        have eq := (ih _).mp tail
        cases z : compile r items with
        | none => simp [z] at eq
        | some code =>
          rw [z] at eq
          rw [compile,head,z]
          rw [← Option.some.inj eq]
          rfl
    · intro h
      cases item with
      | all => simp [compile] at h
      | expression e alias =>
        cases alias with
        | some => simp [compile] at h
        | none =>
          rw [compile] at h
          cases q : target? r e with
          | none => simp [q] at h
          | some p =>
            obtain ⟨s,x⟩ := p
            cases z : compile r items with
            | none => simp [q,z] at h
            | some code =>
              have tail := (ih (execute f code)).mpr (by rw [z]; rfl)
              simp [q,z,execute] at h
              subst output
              exact .cons q tail

def defaultText? (r : Routine) : Option String := do
  let [⟨_,⟨.named none "anyelement",[]⟩,.input⟩] := r.arguments | none
  let [(0,.cast (.literal (.text value)) ⟨.text,[]⟩)] := r.defaults | none
  let [.expression (.concat (.literal (.text _)) (.cast (.parameter (.numbered 1)) ⟨.text,[]⟩)) none] ←
    selects? r | none
  return value

structure Witness (r : Routine) where
  shape : OutputShape.Witness r
  function : (r.result != .procedure) = true
  supplied : (r.defaults.isEmpty || (defaultText? r).isSome) = true
  program : List (Column r)
  extracted : compile r shape.items = some program
  fit : program.map Sigma.fst = shape.shapes

theorem Witness.total (w : Witness r) (f : Frame r σ) (v : Binding r) :
    ∃ row, Row f w.shape.items row ∧ (∀ other, Row f w.shape.items other → row = other) ∧
      (outputTypes r).mapM shape? = some (row.map Sigma.fst) ∧
      Targets v w.shape.items ((row.map Sigma.fst).map v.resolve) := by
  have exactShapes : (execute f w.program).map Sigma.fst = w.shape.shapes := by
    simpa [execute,List.map_map,Function.comp_def] using w.fit
  refine ⟨execute f w.program,(row_iff _ _ _).mpr ?_,?_,?_,?_⟩
  · rw [w.extracted]; rfl
  · intro other h
    have eq := (row_iff _ _ _).mp h
    rw [w.extracted] at eq
    exact Option.some.inj eq
  · rw [exactShapes,w.shape.declared]
  · rw [exactShapes]; exact w.shape.typed v

def certify (r : Routine) : Option (Witness r) := do
  let shape ← OutputShape.certify r
  if fn : (r.result != .procedure) = true then
    if args : r.defaults.isEmpty || (defaultText? r).isSome then
      match h : compile r shape.items with
      | none => none
      | some program =>
        if fit : program.map Sigma.fst = shape.shapes then
          return ⟨shape,fn,args,program,h,fit⟩
        none
    else none
  else none

def report? (r : Routine) : Option Lean.Json := do
  let proof ← certify r
  let defaults := match defaultText? r with
    | some value => [("omittedText",Lean.toJson value)]
    | none => []
  return Lean.Json.mkObj (defaults ++ [
    ("tokens", Lean.toJson (proof.program.map fun col => col.snd.token)),
    ("discarded", Lean.toJson false),
    ("scope", Lean.toJson "One SELECT row on entry after legal scalar binding and family coercion. Requires stock overloads, normalized linked ranges, empty or one-dimensional arrays with representable bounds and sizes, and successful element output and text casts. NULL is distinct from an empty value. An omitted text default applies only to an absent argument.")])

end SQLean.RoutineContract.ContainerBody
