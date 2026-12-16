import SQLean.RoutineContract.OutputShape

/-!
A value-level interpretation of source-free SQL routines after binding.
The carrier at each declared type is arbitrary, so the theorem applies to
any legal substitution. SQL NULL is an ordinary input value. Entering the
body is a premise, since strict calls may skip it. This judgment does not
choose a caller, establish registration or validate the binding itself.
-/
namespace SQLean.RoutineContract.SymbolicBody
open Advanced SelectContract

def inputs (r : Routine) := (inputArgs r).map (·.type)

def discardResult (r : Routine) : Bool :=
  r.result == .procedure && (outputArgs r).isEmpty

structure Frame (r : Routine) (σ : DataType → Type) where
  read : (i : Nat) → (t : DataType) → (inputs r)[i]? = some t → Option (σ t)
  text : String → σ ⟨.text,[]⟩

  /-- Interpret the bound Boolean carrier in SQL truth values. NULL is
  kept separate by the Option around each input. -/
  boolean : (t : DataType) → OutputShape.shape? t = some .bool → σ t → Bool

variable {r : Routine} {σ : DataType → Type} {e : Advanced.Expr} {t : DataType}

/-- A proven read of one input. Only IN, INOUT and VARIADIC parameters
participate in numbered or named reads. -/
structure Read (r : Routine) (e : Advanced.Expr) (t : DataType) where
  index : Nat
  position : OutputShape.inputPosition (inputArgs r) e = some index
  found : (inputs r)[index]? = some t

def read? (r : Routine) (e : Advanced.Expr) : Option ((t : DataType) × Read r e t) := do
  match hp : OutputShape.inputPosition (inputArgs r) e with
  | none => none
  | some i =>
    match ht : (inputs r)[i]? with
    | some t => return ⟨t, i, hp, ht⟩
    | none => none


theorem Read.sameType {u : DataType} (x : Read r e t) (y : Read r e u) : t = u := by
  have eq := Option.some.inj (x.position.symm.trans y.position)
  exact Option.some.inj (x.found.symm.trans (eq.symm ▸ y.found))

theorem Read.unique (x y : Read r e t) : x = y := by
  obtain ⟨_,hp,_⟩ := x
  obtain ⟨_,hq,_⟩ := y
  have := Option.some.inj (hp.symm.trans hq)
  subst_vars
  rfl

theorem Read.typed (x : Read r e t) {s : OutputShape.Shape} (hs : OutputShape.shape? t = some s)
    (v : OutputShape.Binding r) : OutputShape.Typed v e (v.resolve s) := by
  obtain ⟨i,hp,ht⟩ := x
  apply OutputShape.Typed.read
  simp only [inputs, List.getElem?_map] at ht
  unfold OutputShape.inputShape
  rw [hp]
  cases h : (inputArgs r)[i]? <;> simp_all

def Read.value (f : Frame r σ) (x : Read r e t) : Option (σ t) := f.read x.index t x.found

def Read.token (x : Read r e t) := toString (x.index + 1)

inductive Reads (r : Routine) (t : DataType) : List Advanced.Expr → Type where
  | nil : Reads r t []
  | cons {e : Advanced.Expr} {es : List Advanced.Expr} (x : Read r e t) (xs : Reads r t es) : Reads r t (e :: es)

variable {es : List Advanced.Expr}

def Reads.values (f : Frame r σ) : {es : List Advanced.Expr} → Reads r t es → List (Option (σ t))
  | _, .nil => []
  | _, .cons x xs => x.value f :: values f xs

def Reads.tokens : {es : List Advanced.Expr} → Reads r t es → List String
  | _, .nil => []
  | _, .cons x xs => x.token :: tokens xs

theorem Reads.length (xs : Reads r t es) (f : Frame r σ) :
    (xs.values f).length = es.length := by
  induction xs <;> simp [values, *]

theorem Reads.unique (a b : Reads r t es) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x _ ih =>
    cases b with
    | cons y ys => rw [x.unique y,ih ys]

def reads? (r : Routine) (t : DataType) : (es : List Advanced.Expr) → Option (Reads r t es)
  | [] => some .nil
  | e :: tail => do
    let ⟨u,x⟩ ← read? r e
    if same : u = t then return .cons (same ▸ x) (← reads? r t tail)
    none

def arrayType (compatible : Bool) : DataType :=
  ⟨.named none (if compatible then "anycompatiblearray" else "anyarray"),[]⟩

/-- Values of constructed arrays are ordered nullable elements. This is a
one-dimensional non-NULL array, including when every element is NULL. -/
inductive Value (σ : DataType → Type) : DataType → Type where
  | atom {t : DataType} (x : Option (σ t)) : Value σ t
  | array (t : DataType) (compatible : Bool) (xs : List (Option (σ t))) :
      Value σ (arrayType compatible)

abbrev Cell (σ : DataType → Type) := (t : DataType) × Value σ t

structure ArrayPlan (r : Routine) (es : List Advanced.Expr) where
  element : DataType
  compatible : Bool
  shape : OutputShape.shape? element = some (.elem compatible)
  nonempty : es ≠ []
  reads : Reads r element es

def arrayPlan? (r : Routine) (es : List Advanced.Expr) : Option (ArrayPlan r es) := do
  match h : es with
  | [] => none
  | e :: tail =>
    let ⟨t,x⟩ ← read? r e
    match hs : OutputShape.shape? t with
    | some (.elem b) => return ⟨t,b,hs,by simp [h],h.symm ▸ Reads.cons x (← reads? r t tail)⟩
    | _ => none

theorem ArrayPlan.unique (x y : ArrayPlan r es) : x = y := by
  obtain ⟨tx,bx,hx,nx,rx⟩ := x
  obtain ⟨ty,by',hy,_,ry⟩ := y
  have typeEq : tx = ty := by
    cases es with
    | nil => contradiction
    | cons _ _ =>
      cases rx with
      | cons a _ =>
        cases ry with
        | cons b _ => exact a.sameType b
  subst ty
  have eq := Option.some.inj (hx.symm.trans hy)
  cases eq
  rw [rx.unique ry]

/-- Array typing is conditional on scalar elements, as in OutputShape.
The same declared element type is used throughout, after family coercion. -/
theorem ArrayPlan.typed (p : ArrayPlan r es) (v : OutputShape.Binding r) :
    OutputShape.Typed v (.array es) (.array (v.element p.compatible)) := by
  apply OutputShape.Typed.array p.nonempty (v.scalar _)
  intro e mem
  have read : ∀ {xs : List Advanced.Expr}, Reads r p.element xs → e ∈ xs → Nonempty (Read r e p.element) := by
    intro xs refs
    induction refs with
    | nil => simp
    | @cons head _ x _ ih =>
      intro h
      by_cases eq : e = head
      · exact ⟨eq.symm ▸ x⟩
      · exact ih ((List.mem_cons.mp h).resolve_left eq)
  obtain ⟨x⟩ := read p.reads mem
  exact x.typed p.shape v

structure Branch (r : Routine) (c yes no : Advanced.Expr) where
  testType : DataType
  boolean : OutputShape.shape? testType = some .bool
  test : Read r c testType
  result : DataType
  onTrue : Read r yes result
  otherwise : Read r no result

section
variable {c yes no : Advanced.Expr}

def branch? (r : Routine) (c yes no : Advanced.Expr) : Option (Branch r c yes no) := do
  let ⟨b,test⟩ ← read? r c
  let ⟨t,y⟩ ← read? r yes
  let ⟨u,n⟩ ← read? r no
  if hb : OutputShape.shape? b = some .bool then
    if same : u = t then return ⟨b,hb,test,t,y,same ▸ n⟩
  none

theorem Branch.unique (x y : Branch r c yes no) : x = y := by
  obtain ⟨bx,_,tx,sx,ax,nx⟩ := x
  obtain ⟨by',_,ty,sy,ay,ny⟩ := y
  have testEq := tx.sameType ty
  have armEq := ax.sameType ay
  subst by'
  subst sy
  rw [tx.unique ty,ax.unique ay,nx.unique ny]

theorem Branch.typed (p : Branch r c yes no) (v : OutputShape.Binding r)
    {s : OutputShape.Shape} (hs : OutputShape.shape? p.result = some s) :
    OutputShape.Typed v (.caseExpr none [(c,yes)] (some no)) (v.resolve s) :=
  .branch (p.test.typed p.boolean v) (p.onTrue.typed hs v) (p.otherwise.typed hs v)

def Branch.testValue (f : Frame r σ) (p : Branch r c yes no) : Option Bool :=
  (p.test.value f).map (f.boolean _ p.boolean)

def Branch.value (f : Frame r σ) (p : Branch r c yes no) : Option (σ p.result) :=
  if p.testValue f = some true then p.onTrue.value f else p.otherwise.value f

theorem Branch.true_test (p : Branch r c yes no) (f : Frame r σ) (h : p.testValue f = some true) :
    p.value f = p.onTrue.value f := by simp [value,h]

theorem Branch.false_test (p : Branch r c yes no) (f : Frame r σ) (h : p.testValue f = some false) :
    p.value f = p.otherwise.value f := by simp [value,h]

theorem Branch.null_test (p : Branch r c yes no) (f : Frame r σ) (h : p.test.value f = none) :
    p.value f = p.otherwise.value f := by simp [value,testValue,h]

end

inductive Slot (r : Routine) : Advanced.Expr → DataType → Type where
  | arg {e : Advanced.Expr} {t : DataType} (i : Nat) (pos : OutputShape.inputPosition (inputArgs r) e = some i)
      (found : (inputs r)[i]? = some t) : Slot r e t
  | text (s : String) : Slot r (.cast (.literal (.text s)) ⟨.text,[]⟩) ⟨.text,[]⟩
  | nullInt : Slot r (.cast .null ⟨.int,[]⟩) ⟨.int,[]⟩

  | array {es : List Advanced.Expr} (p : ArrayPlan r es) : Slot r (.array es) (arrayType p.compatible)
  | branch {c yes no : Advanced.Expr} (p : Branch r c yes no) :
      Slot r (.caseExpr none [(c,yes)] (some no)) p.result

def Slot.value (f : Frame r σ) : Slot r e t → Value σ t
  | .arg i _ h => .atom (f.read i _ h)
  | .text s => .atom (some (f.text s))
  | .nullInt => .atom none
  | .array p => .array p.element p.compatible (p.reads.values f)
  | .branch p => .atom (p.value f)

def Slot.token : Slot r e t → String
  | .arg i .. => "input:" ++ toString (i + 1)
  | .text s => "text:" ++ s
  | .nullInt => "null:integer"
  | .array p => "array:" ++ String.intercalate "," p.reads.tokens
  | .branch p => "case:" ++ String.intercalate "," [p.test.token,p.onTrue.token,p.otherwise.token]

inductive Eval (f : Frame r σ) : Advanced.Expr → Cell σ → Prop where
  | arg {e : Advanced.Expr} {t : DataType} (pos : OutputShape.inputPosition (inputArgs r) e = some i)
      (found : (inputs r)[i]? = some t) : Eval f e ⟨t,.atom (f.read i t found)⟩
  | text : Eval f (.cast (.literal (.text s)) ⟨.text,[]⟩) ⟨⟨.text,[]⟩,.atom (some (f.text s))⟩
  | nullInt : Eval f (.cast .null ⟨.int,[]⟩) ⟨⟨.int,[]⟩,.atom none⟩
  | array {es : List Advanced.Expr} (p : ArrayPlan r es) :
      Eval f (.array es) ⟨_,.array p.element p.compatible (p.reads.values f)⟩
  | branch {c yes no : Advanced.Expr} (p : Branch r c yes no) :
      Eval f (.caseExpr none [(c,yes)] (some no)) ⟨p.result,.atom (p.value f)⟩

theorem Slot.valid (s : Slot r e t) (f : Frame r σ) : Eval f e ⟨t,s.value f⟩ := by
  cases s with
  | arg _ a b => exact .arg a b
  | text _ => exact .text
  | nullInt => exact .nullInt
  | array p => exact .array p
  | branch p => exact .branch p

inductive Program (r : Routine) : List Advanced.SelectItem → List DataType → Type where
  | nil : Program r [] []
  | cons {e : Advanced.Expr} {t : DataType} (head : Slot r e t) (tail : Program r rest ts) :
      Program r (.expression e none :: rest) (t::ts)

inductive Row (f : Frame r σ) : List Advanced.SelectItem → List (Cell σ) → Prop where
  | nil : Row f [] []
  | cons {e : Advanced.Expr} (head : Eval f e c) (tail : Row f rest cs) :
      Row f (.expression e none :: rest) (c::cs)

variable {items : List Advanced.SelectItem} {types : List DataType}

def Program.run (f : Frame r σ) : {items : List Advanced.SelectItem} → {types : List DataType} → Program r items types → List (Cell σ)
  | _,_,.nil => []
  | _,_,.cons s tail => ⟨_,s.value f⟩ :: run f tail

def Program.tokens : {items : List Advanced.SelectItem} → {types : List DataType} → Program r items types → List String
  | _,_,.nil => []
  | _,_,.cons s tail => s.token :: tokens tail

theorem Program.correct (p : Program r items types) (f : Frame r σ) :
    Row f items (p.run f) ∧ (p.run f).map Sigma.fst = types := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | cons head tail ih => exact ⟨.cons (head.valid f) ih.1,by simp [run,ih.2]⟩

theorem Eval.unique {f : Frame r σ} {x y : Cell σ} (a : Eval f e x) (b : Eval f e y) :
    x = y := by
  cases a <;> cases b
  case arg.arg _ _ h₁ p₁ _ _ h₂ p₂ =>
    have := Option.some.inj (p₁.symm.trans p₂)
    subst_vars
    have := Option.some.inj (h₁.symm.trans h₂)
    subst_vars
    rfl
  case array.array _ p q => rw [p.unique q]
  case branch.branch _ _ _ p q => rw [p.unique q]
  all_goals simp_all [OutputShape.inputPosition]

theorem Row.unique {f : Frame r σ} {xs ys : List (Cell σ)}
    (a : Row f items xs) (b : Row f items ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons h' t' => rw [h.unique h',ih t']

/-- A trailing nullable polymorphic operand followed by a literal Boolean.
The first argument supplies the element type. The body only reads the
already bound cells. The outer Option records omission, the inner SQL NULL. -/
def literalDefaults (r : Routine) : Bool :=
  match r.arguments, r.defaults with
  | [a,b,c], [(1,.null),(2,.literal (.bool _))] =>
    [a,b,c].all (·.mode == .input) && a.type == b.type &&
      a.type == ⟨.named none "anyelement",[]⟩ && OutputShape.shape? c.type == some .bool
  | _,_ => false

structure ChoiceCall (α : Type) where
  first : Option α
  second : Option (Option α)
  flag : Option (Option Bool)

def ChoiceCall.result (call : ChoiceCall α) (fallback : Bool) : Option α :=
  if call.flag.getD (some fallback) = some true then call.first else call.second.getD none

theorem ChoiceCall.omitted (x : Option α) (y : Option (Option α)) :
    (ChoiceCall.mk x y none).result true = x := by rfl

theorem ChoiceCall.nullFlag (x : Option α) (y : Option (Option α)) (b : Bool) :
    (ChoiceCall.mk x y (some none)).result b = y.getD none := by rfl

theorem Branch.boundChoice {c yes no : Advanced.Expr} (p : Branch r c yes no)
    (f : Frame r σ) (call : ChoiceCall (σ p.result)) (fallback : Bool)
    (decl : r.defaults = [(1,.null),(2,.literal (.bool fallback))])
    (test : p.testValue f = call.flag.getD (some fallback))
    (yesCell : p.onTrue.value f = call.first) (noCell : p.otherwise.value f = call.second.getD none) :
    p.value f = call.result fallback ∧ r.defaults[1]? = some (2,.literal (.bool fallback)) := by
  constructor
  · simp only [value, ChoiceCall.result, test, yesCell, noCell]
  · rw [decl]; rfl

structure Witness (r : Routine) where
  items : List Advanced.SelectItem
  plain : OutputShape.selects? r = some items
  defaults : (r.defaults.isEmpty || literalDefaults r) = true
  types : List DataType
  targets : Program r items types
  fit : (if discardResult r then [] else types) = OutputShape.outputTypes r

theorem Witness.total (w : Witness r) (f : Frame r σ) :
    ∃ row, Row f w.items row ∧ (∀ other, Row f w.items other → row = other) ∧
      (if discardResult r then [] else row.map Sigma.fst) = OutputShape.outputTypes r := by
  obtain ⟨valid,types⟩ := w.targets.correct f
  exact ⟨_,valid,fun _ other => valid.unique other,by rw [types,w.fit]⟩

def slot? (r : Routine) (e : Advanced.Expr) : Option ((t : DataType) × Slot r e t) := do
  match h : e with
  | .cast (.literal (.text s)) ⟨.text,[]⟩ => return ⟨⟨.text,[]⟩,h.symm ▸ Slot.text s⟩
  | .cast .null ⟨.int,[]⟩ => return ⟨⟨.int,[]⟩,h.symm ▸ Slot.nullInt⟩
  | .array es =>
    match arrayPlan? r es with
    | some p => return ⟨_,h.symm ▸ Slot.array p⟩
    | none => none
  | .caseExpr none [(c,yes)] (some no) =>
    match branch? r c yes no with
    | some p => return ⟨_,h.symm ▸ Slot.branch p⟩
    | none => none
  | _ =>
    match hi : OutputShape.inputPosition (inputArgs r) e with
    | none => none
    | some i =>
      match ht : (inputs r)[i]? with
      | none => none
      | some t => return ⟨t,.arg i hi ht⟩

def compile? (r : Routine) : (items : List Advanced.SelectItem) →
    Option ((types : List DataType) × Program r items types)
  | [] => some ⟨[],.nil⟩
  | .expression e none :: rest => do
    let ⟨t,s⟩ ← slot? r e
    let ⟨ts,tail⟩ ← compile? r rest
    return ⟨t::ts,.cons s tail⟩
  | _ => none

def certify (r : Routine) : Option (Witness r) := do
  match h : OutputShape.selects? r with
  | none => none
  | some items =>
    if hd : (r.defaults.isEmpty || literalDefaults r) then
      let ⟨types,targets⟩ ← compile? r items
      if fit : (if discardResult r then [] else types) = OutputShape.outputTypes r then
        return ⟨items,h,hd,types,targets,fit⟩
      else none
    else none

def report? (r : Routine) : Option Lean.Json := do
  let proof ← certify r
  let scope := "One SELECT row on entry after legal binding. Input cells retain their values including NULL."
  let scope := if proof.targets.tokens.any (·.startsWith "array:") then
    scope ++ " ARRAY requires scalar elements with a stock array type, after family coercion." else scope
  let scope := if r.defaults.isEmpty then scope else
    scope ++ " On entry omitted arguments have their declared literal defaults. An explicit NULL is a supplied cell."
  return Lean.Json.mkObj [
    ("tokens", Lean.toJson proof.targets.tokens),
    ("discarded", Lean.toJson (discardResult r)),
    ("scope", Lean.toJson scope)]

end SQLean.RoutineContract.SymbolicBody
