import SQLean.RoutineContract.Checker

/-!
Parametric output types for a single SQL SELECT without FROM. Arguments
are considered *after* binding and compatible-family coercion. We separate
the original expression derivation from the final declared output check.
No caller vector or set of observed scalar OIDs is used to prove either.
-/
namespace SQLean.RoutineContract.OutputShape
open Advanced SelectContract

inductive Shape where
  | elem (compatible : Bool)
  | array (compatible : Bool)
  | range (compatible : Bool)
  | multi (compatible : Bool)
  | text | int | bool | intArray
  deriving DecidableEq, Repr

def shape? (t : DataType) : Option Shape := do
  match t with
  | ⟨.array .int,[]⟩ | ⟨.declaredArray .int ..,[]⟩ => return .intArray
  | ⟨.text,[]⟩ => return .text
  | ⟨.int,[]⟩ => return .int
  | ⟨.bool,[]⟩ | ⟨.named none "bool",[]⟩ | ⟨.named (some "pg_catalog") "bool",[]⟩ => return .bool
  | _ =>
    let p ← polyType? t
    match p.shape with
    | .element | .nonarray => return .elem p.compatible
    | .array => return .array p.compatible
    | .range => return .range p.compatible
    | .multirange => return .multi p.compatible
    | _ => none

def inputPosition (args : List RoutineArgument) : Advanced.Expr → Option Nat
  | .parameter (.numbered (n+1)) => some n
  | .column none n none => do
    let [(_,i)] := args.zipIdx.filter (fun (a,_) => a.name == some n) | none
    return i
  | _ => none

def inputShape (r : Routine) (e : Advanced.Expr) : Option Shape := do
  let i ← inputPosition (inputArgs r) e
  let arg ← (inputArgs r)[i]?
  shape? arg.type

def outputTypes (r : Routine) : List DataType :=
  match outputArgs r with
  | [] => match r.result with
    | .scalar t | .setOf t => [t]
    | _ => []
  | args => args.map (·.type)

def selects? (r : Routine) : Option (List Advanced.SelectItem) := do
  guard (signatureNamesValid r && !r.arguments.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && hasPolySignature r)
  let .quoted [.query ⟨.select ⟨items,none,none,[],none,false,[]⟩,
          [],false,[],none,none,[],false⟩] := r.body | none
  guard (!items.isEmpty)
  return items

/-- An ordinary scalar with a stock array type. PostgreSQL's vector
types have array behavior even though catalog descriptors retain the vector
OID. Pseudo-types and storage types without an array OID cannot instantiate
a symbolic ARRAY constructor. -/
def ArrayElement (t : ScalarType) : Prop :=
  t.isArray = false ∧ ∀ a ∈ [CatalogAtom.int2vector, .oidvector, .anyarray, .anyrange,
    .anonymousRecord, .voidResult, .nodeTree, .pgNdistinct, .pgDependencies, .pgMcvList],
    t ≠ .catalogAtom a

theorem not_vector (t : ScalarType) (h : ArrayElement t) :
    t ≠ .catalogAtom .int2vector ∧ t ≠ .catalogAtom .oidvector :=
  ⟨h.2 _ (by simp), h.2 _ (by simp)⟩

def Linked (range multi element : ScalarType) : Prop :=
  range.rangeSubtype? = some element ∧ multi.singleRange? = some range ∧ multi ≠ range

/-- Two independent families. The range pair is constrained only for
families that actually have range or multirange parameters. -/
structure Binding (r : Routine) where
  element : Bool → ScalarType
  range : Bool → ScalarType
  multi : Bool → ScalarType
  scalar : ∀ b, ArrayElement (element b)
  linked : ∀ b e, (inputShape r e = some (.range b) ∨ inputShape r e = some (.multi b)) →
    Linked (range b) (multi b) (element b)

def Binding.resolve (v : Binding r) : Shape → ScalarType
  | .elem b => v.element b
  | .array b => .array (v.element b)
  | .range b => v.range b
  | .multi b => v.multi b
  | .text => .text
  | .intArray => .array .int32
  | .int => .int32
  | .bool => .bool

/-- A type judgment on the supplied AST. Range and array functions resolve to
stock overloads. Array constructors and concatenation require identical
element types. Only a text context can coerce an unknown string here. -/
inductive Typed (v : Binding r) : Advanced.Expr → ScalarType → Prop where
  | read (slot : inputShape r e = some s) : Typed v e (v.resolve s)
  | text : Typed v (.cast (.literal (.text s)) ⟨.text,[]⟩) .text
  | int (fits : n < 2147483648) : Typed v (.literal (.int n)) .int32
  | index (arg : Typed v e (.array t)) (fits : n < 2147483648) :
      Typed v (.subscript e [.index (.literal (.int n))]) t
  | bound (fn : builtinName path = some "lower" ∨ builtinName path = some "upper")
      (arg : Typed v e (v.range b))
      (pair : Linked (v.range b) (v.multi b) (v.element b)) :
      Typed v (.call path [e]) (v.element b)
  | multiBound (fn : builtinName path = some "lower" ∨ builtinName path = some "upper")
      (arg : Typed v e (v.multi b))
      (pair : Linked (v.range b) (v.multi b) (v.element b)) :
      Typed v (.call path [e]) (v.element b)
  | merge (fn : builtinName path = some "range_merge") (arg : Typed v e (v.multi b))
      (pair : Linked (v.range b) (v.multi b) (v.element b)) :
      Typed v (.call path [e]) (v.range b)
  | multi (fn : builtinName path = some "multirange") (arg : Typed v e (v.range b))
      (pair : Linked (v.range b) (v.multi b) (v.element b)) :
      Typed v (.call path [e]) (v.multi b)
  | array (nonempty : es ≠ []) (scalar : ArrayElement t)
      (items : ∀ e ∈ es, Typed v e t) : Typed v (.array es) (.array t)
  | branch (test : Typed v c .bool) (yes : Typed v a t) (no : Typed v b t) :
      Typed v (.caseExpr none [(c,a)] (some b)) t
  | asText (arg : Typed v e (v.element b)) :
      Typed v (.cast e ⟨.text,[]⟩) .text
  | quote (fn : builtinName path = some "quote_nullable") (arg : Typed v e (v.element b)) :
      Typed v (.call path [e]) .text
  | coalesceText (arg : Typed v e .text) :
      Typed v (.coalesce [e,.literal (.text s)]) .text
  | textLeft (arg : Typed v e .text) : Typed v (.concat (.literal (.text s)) e) .text
  | textRight (arg : Typed v e .text) : Typed v (.concat e (.literal (.text s))) .text
  | textBoth (left : Typed v x .text) (right : Typed v y .text) : Typed v (.concat x y) .text
  | arrayString (fn : builtinName path = some "array_to_string")
      (arg : Typed v x (.array t)) (sep : Typed v y .text) : Typed v (.call path [x,y]) .text
  | prepend (fn : builtinName path = some "array_prepend")
      (elem : Typed v x (v.element b)) (arr : Typed v y (.array (v.element b))) :
      Typed v (.call path [x,y]) (.array (v.element b))
  | append (fn : builtinName path = some "array_append")
      (arr : Typed v x (.array (v.element b))) (elem : Typed v y (v.element b)) :
      Typed v (.call path [x,y]) (.array (v.element b))
  | concatLeft (elem : Typed v x (v.element b)) (arr : Typed v y (.array (v.element b))) :
      Typed v (.concat x y) (.array (v.element b))
  | concatRight (arr : Typed v x (.array (v.element b))) (elem : Typed v y (v.element b)) :
      Typed v (.concat x y) (.array (v.element b))
  | concatArrays (left : Typed v x (.array t)) (right : Typed v y (.array t)) :
      Typed v (.concat x y) (.array t)

abbrev Inferred (r : Routine) (e : Advanced.Expr) :=
  {s : Shape // ∀ v : Binding r, Typed v e (v.resolve s)}

def atom (r : Routine) (e : Advanced.Expr) : Option (Inferred r e) := do
  match h : inputShape r e with
  | some s => return ⟨s,fun _ => .read h⟩
  | none => pure ()
  match exprEq : e with
  | .cast (.literal (.text _)) ⟨.text,[]⟩ => return ⟨.text,fun _ => exprEq.symm ▸ Typed.text⟩
  | .literal (.int n) =>
    if fits : n < 2147483648 then return ⟨.int,fun _ => exprEq.symm ▸ Typed.int fits⟩
    none
  | .cast arg ⟨.text,[]⟩ =>
    match h : inputShape r arg with
    | some (.elem b) => return ⟨.text,fun v =>
        exprEq.symm ▸ Typed.asText (b := b) (Typed.read (v := v) h)⟩
    | _ => none
  | .coalesce [arg,.literal (.text _)] =>
    match h : inputShape r arg with
    | some .text => return ⟨.text,fun v => exprEq.symm ▸ Typed.coalesceText (Typed.read (v := v) h)⟩
    | _ => none
  | .subscript arg [.index (.literal (.int n))] =>
    if fits : n < 2147483648 then
      match h : inputShape r arg with
      | some (.array b) =>
        return ⟨.elem b,fun v => exprEq.symm ▸ Typed.index (Typed.read (v := v) h) fits⟩
      | _ => none
    else none
  | .call path [arg] =>
    if fn : builtinName path = some "lower" ∨ builtinName path = some "upper" then
      match h : inputShape r arg with
      | some (.range b) => return ⟨.elem b,fun v =>
          exprEq.symm ▸ Typed.bound fn (.read h) (v.linked b arg (.inl h))⟩
      | some (.multi b) => return ⟨.elem b,fun v =>
          exprEq.symm ▸ Typed.multiBound fn (.read h) (v.linked b arg (.inr h))⟩
      | _ => none
    else if fn : builtinName path = some "quote_nullable" then
      match h : inputShape r arg with
      | some (.elem b) => return ⟨.text,fun v =>
          exprEq.symm ▸ Typed.quote (b := b) fn (Typed.read (v := v) h)⟩
      | _ => none
    else if fn : builtinName path = some "range_merge" then
      match h : inputShape r arg with
      | some (.multi b) => return ⟨.range b,fun v =>
          exprEq.symm ▸ Typed.merge fn (.read h) (v.linked b arg (.inr h))⟩
      | _ => none
    else if fn : builtinName path = some "multirange" then
      match h : inputShape r arg with
      | some (.range b) => return ⟨.multi b,fun v =>
          exprEq.symm ▸ Typed.multi fn (.read h) (v.linked b arg (.inl h))⟩
      | _ => none
    else none
  | _ => none

private def sameElements (r : Routine) (b : Bool) : (es : List Advanced.Expr) →
    Option (PLift (∀ v : Binding r, ∀ e ∈ es, Typed v e (v.element b)))
  | [] => some ⟨by simp⟩
  | e :: es => do
    let ⟨s,head⟩ ← atom r e
    if eq : s = .elem b then
      let tail ← sameElements r b es
      return ⟨by
        intro v x mem
        rcases List.mem_cons.mp mem with hx | hx
        · subst s; subst x; exact head v
        · exact tail.down v x hx⟩
    else none

private def component (r : Routine) (e : Advanced.Expr) : Option (Inferred r e) := do
  match exprEq : e with
  | .call path [x,y] =>
    if fn : builtinName path = some "array_to_string" then
      let ⟨.array b,left⟩ ← atom r x | none
      let ⟨.text,right⟩ ← atom r y | none
      return ⟨.text,fun v => exprEq.symm ▸ Typed.arrayString (t := v.element b) fn (left v) (right v)⟩
    else if fn : builtinName path = some "array_prepend" then
      let ⟨.elem b,left⟩ ← atom r x | none
      let ⟨.array c,right⟩ ← atom r y | none
      if h : c = b then return ⟨.array b,fun v =>
        exprEq.symm ▸ Typed.prepend (b := b) fn (left v) (by subst c; exact right v)⟩
      none
    else if fn : builtinName path = some "array_append" then
      let ⟨.array b,left⟩ ← atom r x | none
      let ⟨.elem c,right⟩ ← atom r y | none
      if h : c = b then return ⟨.array b,fun v =>
        exprEq.symm ▸ Typed.append (b := b) fn (left v) (by subst c; exact right v)⟩
      none
    else none
  | .concat (.literal (.text _)) y =>
    let ⟨.text,right⟩ ← atom r y | none
    return ⟨.text,fun v => exprEq.symm ▸ Typed.textLeft (right v)⟩
  | .concat x (.literal (.text _)) =>
    let ⟨.text,left⟩ ← atom r x | none
    return ⟨.text,fun v => exprEq.symm ▸ Typed.textRight (left v)⟩
  | .array (x :: xs) =>
    let ⟨.elem b,head⟩ ← atom r x | none
    let tail ← sameElements r b xs
    return ⟨.array b,fun v => exprEq.symm ▸ Typed.array (es := x :: xs) (by simp) (v.scalar b) (by
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · subst y; exact head v
      · exact tail.down v y h)⟩
  | .caseExpr none [(c,x)] (some y) =>
    let ⟨.bool,test⟩ ← atom r c | none
    let ⟨s,yes⟩ ← atom r x
    let ⟨t,no⟩ ← atom r y
    if h : t = s then
      return ⟨s,fun v => exprEq.symm ▸ Typed.branch (test v) (yes v) (by subst t; exact no v)⟩
    none
  | _ => atom r e

private def inferExpr (r : Routine) (e : Advanced.Expr) : Option (Inferred r e) := do
  if let some result := component r e then return result
  match exprEq : e with
  | .concat x y =>
    match ← component r x, ← component r y with
    | ⟨.text,left⟩, ⟨.text,right⟩ =>
      return ⟨.text,fun v => exprEq.symm ▸ Typed.textBoth (left v) (right v)⟩
    | ⟨.elem b,left⟩, ⟨.array c,right⟩ =>
      if h : c = b then return ⟨.array b,fun v =>
        exprEq.symm ▸ Typed.concatLeft (b := b) (left v) (by subst c; exact right v)⟩
      none
    | ⟨.array b,left⟩, ⟨.elem c,right⟩ =>
      if h : c = b then return ⟨.array b,fun v =>
        exprEq.symm ▸ Typed.concatRight (b := b) (left v) (by subst c; exact right v)⟩
      none
    | ⟨.array b,left⟩, ⟨.array c,right⟩ =>
      if h : c = b then return ⟨.array b,fun v =>
        exprEq.symm ▸ Typed.concatArrays (t := v.element b) (left v) (by subst c; exact right v)⟩
      none
    | _,_ => none
  | _ => none

inductive Targets (v : Binding r) : List Advanced.SelectItem → List ScalarType → Prop where
  | nil : Targets v [] []
  | cons (typed : Typed v e t) (rest : Targets v xs ts) :
      Targets v (.expression e none :: xs) (t :: ts)

private def inferList (r : Routine) : (xs : List Advanced.SelectItem) →
    Option {types : List Shape // ∀ v : Binding r, Targets v xs (types.map v.resolve)}
  | [] => some ⟨[],fun _ => .nil⟩
  | .expression e none :: xs => do
    let head ← inferExpr r e
    let tail ← inferList r xs
    return ⟨head.val :: tail.val, fun v => .cons (head.property v) (tail.property v)⟩
  | _ => none

structure Witness (r : Routine) where
  items : List Advanced.SelectItem
  shapes : List Shape
  source : selects? r = some items
  declared : (outputTypes r).mapM shape? = some shapes
  typed : ∀ v : Binding r, Targets v items (shapes.map v.resolve)

def certify (r : Routine) : Option (Witness r) := do
  match source : selects? r with
  | none => none
  | some items => do
    let proof ← inferList r items
    if declared : (outputTypes r).mapM shape? = some proof.val then
      return ⟨items,proof.val,source,declared,proof.property⟩
    none

def label : Shape → String
  | .elem b => if b then "anycompatible" else "anyelement"
  | .array b => if b then "anycompatiblearray" else "anyarray"
  | .range b => if b then "anycompatiblerange" else "anyrange"
  | .multi b => if b then "anycompatiblemultirange" else "anymultirange"
  | .text => "text" | .int => "integer" | .bool => "boolean" | .intArray => "integer[]"

def report? (r : Routine) : Option Lean.Json := do
  let proof ← certify r
  return Lean.Json.mkObj [
    ("resultTypes", Lean.toJson (proof.shapes.map label)),
    ("scope", Lean.toJson "Output types after legal argument binding with scalar elements, linked stock ranges, stock overloads and compatible collations. This proves no execution or caller admissibility.")]

end SQLean.RoutineContract.OutputShape
