import SQLean.RoutineContract.Spec

/-! Target expressions over the namespace of one installed function in
FROM. A decision derives the output descriptor or refutes one. It does
not evaluate a predicate or discard rows. -/
namespace SQLean.RoutineContract.RangeProjection
open Advanced SelectContract

/-- Whole-row references retain RECORD even when the caller wrote
a one-column definition list. A single scalar range has no such list. -/
structure Source where
  namespace_ : SelectContract.Scope
  anonymous : Bool

private def whole (anonymous : Bool) (rel : RelationNamespace) (name : Name) : OutputColumn :=
  match anonymous, rel.columns with
  | false, [c] => {c with name}
  | _, _ => ⟨name,⟨.catalogAtom .anonymousRecord,false⟩,none⟩

/-- Keep the undecorated-NULL DISTINCT shortcut separate from a row
null test. Both return a total Boolean but can disagree on a row. -/
inductive Test where
  | nullTest (negated : Bool)
  | distinct (nullFirst negated : Bool)
  | truth (expected : Option Bool) (negated : Bool)
  | negate

def Test.apply (op : Test) (e : Advanced.Expr) : Advanced.Expr :=
  match op with
  | .nullTest n => .isNull e n
  | .distinct true n => .distinctFrom .null e n
  | .distinct false n => .distinctFrom e .null n
  | .truth b n => .pgScalar (.booleanTest b n) [e]
  | .negate => .unary .not e

inductive Term where
  | reference (qual : Option Name) (name : Name)
  | constant (value : Option Bool)
  | unary (op : Test) (x : Term)
  | logical (disjunction : Bool) (x y : Term)

def Term.tree : Term → Advanced.Expr
  | .reference q n => .column q n
  | .constant none => .null
  | .constant (some b) => .literal (.bool b)
  | .unary op x => op.apply x.tree
  | .logical disj x y => .binary (if disj then .or else .and) x.tree y.tree

abbrev Parsed (e : Advanced.Expr) := { t : Term // t.tree = e }

private def under (op : Test) (x : Parsed e) : Parsed (op.apply e) :=
  ⟨.unary op x.val,congrArg op.apply x.property⟩

private def both (d : Bool) (x : Parsed e) (y : Parsed f) :
    Parsed (.binary (if d then .or else .and) e f) :=
  ⟨.logical d x.val y.val,by simp only [Term.tree,x.property,y.property]⟩

/-- Every recognized operand reconstructs the actual input tree. In
particular an explicit cast of NULL cannot use the DISTINCT shortcut. -/
def readTerm? : (e : Advanced.Expr) → Option (Parsed e)
  | .column q n none => do
    guard (q.all exactIdentifier && exactIdentifier n)
    return ⟨.reference q n,rfl⟩
  | .null => some ⟨.constant none,rfl⟩
  | .literal (.bool b) => some ⟨.constant (some b),rfl⟩
  | .isNull e n => do return under (.nullTest n) (← readTerm? e)
  | .distinctFrom .null e n => do return under (.distinct true n) (← readTerm? e)
  | .distinctFrom e .null n => do return under (.distinct false n) (← readTerm? e)
  | .pgScalar (.booleanTest b n) [e] => do return under (.truth b n) (← readTerm? e)
  | .unary .not e => do return under .negate (← readTerm? e)
  | .binary .and e f => do return both false (← readTerm? e) (← readTerm? f)
  | .binary .or e f => do return both true (← readTerm? e) (← readTerm? f)
  | _ => none

private def boolean (nullable : Bool) : OutputColumn :=
  ⟨"?column?",⟨.bool,nullable⟩,none⟩

/-- Bare NULL in a SELECT list resolves to text. In a Boolean context
it is an unknown literal that can adopt the requested type. -/
private def constant : Option Bool → OutputColumn
  | none => {name := "?column?", type := ⟨.text,true⟩}
  | some _ => boolean false

def Term.booleanInput (term : Term) (col : OutputColumn) : Bool :=
  match term with
  | .constant none => true
  | _ => col.type.base == .bool

def Test.accepts (op : Test) (term : Term) (col : OutputColumn) : Bool :=
  match op with
  | .truth .. | .negate => term.booleanInput col
  | _ => true

def Test.nullable (op : Test) (col : OutputColumn) : Bool :=
  match op with
  | .negate => col.type.nullable
  | _ => false

/-- Column lookup wins over a same-named range. Boolean tests and
operators check their inputs independently of any runtime short circuit. -/
inductive Typed (s : Source) : Term → OutputColumn → Prop where
  | field (found : Resolves s.namespace_ qual n c) :
      Typed s (.reference qual n) c
  | row (absent : (s.namespace_.columns none).filter (fun c => c.name == n) = [])
      (relation : s.namespace_.matchingRelations n = [rel]) (fn : rel.origin = .tableFunction) :
      Typed s (.reference none n) (whole s.anonymous rel n)
  | literal : Typed s (.constant b) (constant b)
  | unary (op : Test) (arg : Typed s x a) (ok : op.accepts x a = true) :
      Typed s (.unary op x) (boolean (op.nullable a))
  | logical (lhs : Typed s x a) (l : x.booleanInput a = true)
      (rhs : Typed s y b) (r : y.booleanInput b = true) :
      Typed s (.logical d x y) (boolean (a.type.nullable || b.type.nullable))

theorem Typed.unique (p : Typed s term a) (q : Typed s term b) : a = b := by
  induction p generalizing b with
  | field hp =>
    unfold Resolves at hp
    cases q with
    | field hq => exact (List.cons.inj (hp.symm.trans hq)).1
    | row absent _ _ => cases hp.symm.trans absent
  | row absent rel _ =>
    cases q with
    | field hq => cases absent.symm.trans hq
    | row _ rhs _ => rw [(List.cons.inj (rel.symm.trans rhs)).1]
  | literal => cases q; rfl
  | unary _ _ _ ih => cases q with | unary _ arg _ => rw [ih arg]
  | logical _ _ _ _ ih jh => cases q with | logical l _ r _ => rw [ih l,jh r]

/-- A right-operand failure requires a well-typed left operand and
successful Boolean coercion there. -/
inductive Failed (s : Source) : Term → String → Prop where
  | relation (absent : s.namespace_.matchingRelations q = []) :
      Failed s (.reference (some q) n) "42P01"
  | field (absent : (s.namespace_.columns none).filter (fun c => c.name == n) = [])
      (noRelation : s.namespace_.matchingRelations n = []) :
      Failed s (.reference none n) "42703"
  | ambiguous (many : (s.namespace_.columns qual).filter (fun c => c.name == n) = x :: y :: xs) :
      Failed s (.reference qual n) "42702"
  | unary (bad : Failed s x code) : Failed s (.unary op x) code
  | input (op : Test) (ok : Typed s x a) (wrong : op.accepts x a = false) :
      Failed s (.unary op x) "42804"
  | left (bad : Failed s x code) : Failed s (.logical d x y) code
  | leftInput (ok : Typed s x a) (wrong : x.booleanInput a = false) :
      Failed s (.logical d x y) "42804"
  | right (ok : Typed s x a) (l : x.booleanInput a = true) (bad : Failed s y code) :
      Failed s (.logical d x y) code
  | rightInput (ok : Typed s x a) (l : x.booleanInput a = true)
      (rhs : Typed s y b) (wrong : y.booleanInput b = false) :
      Failed s (.logical d x y) "42804"

theorem Failed.excludes (m : Failed s term code) : ¬ Typed s term output := by
  intro ok
  induction m generalizing output with
  | relation absent =>
    cases ok with
    | field found => simp [Resolves,SelectContract.Scope.columns,absent] at found
  | field absent noRelation =>
    cases ok with
    | field found => cases absent.symm.trans found
    | row _ relation _ => cases noRelation.symm.trans relation
  | ambiguous many =>
    cases ok with
    | field found => cases (List.cons.inj (many.symm.trans found)).2
    | row absent _ _ => cases many.symm.trans absent
  | unary _ ih => cases ok with | unary _ arg _ => exact ih arg
  | input _ typed wrong =>
    cases ok with | unary _ arg h => rw [← typed.unique arg,wrong] at h; contradiction
  | left _ ih => cases ok with | logical lhs _ _ _ => exact ih lhs
  | leftInput typed wrong =>
    cases ok with | logical lhs h _ _ => rw [← typed.unique lhs,wrong] at h; contradiction
  | right _ _ _ ih => cases ok with | logical _ _ rhs _ => exact ih rhs
  | rightInput _ _ typed wrong =>
    cases ok with | logical _ _ rhs h => rw [← typed.unique rhs,wrong] at h; contradiction

theorem Failed.unique (m : Failed s term code) (n : Failed s term other) : code = other := by
  induction m generalizing other with
  | relation absent =>
    cases n with
    | relation => rfl
    | ambiguous many => simp [SelectContract.Scope.columns,absent] at many
  | field absent _ =>
    cases n with
    | field => rfl
    | ambiguous many => cases absent.symm.trans many
  | ambiguous many =>
    cases n with
    | relation absent => simp [SelectContract.Scope.columns,absent] at many
    | field absent _ => cases absent.symm.trans many
    | ambiguous => rfl
  | unary bad ih =>
    cases n with
    | unary h => exact ih h
    | input _ ok _ => exact False.elim (bad.excludes ok)
  | input _ ok _ =>
    cases n with
    | unary h => exact False.elim (h.excludes ok)
    | input => rfl
  | left bad ih =>
    cases n with
    | left h => exact ih h
    | leftInput ok _ | right ok _ _ | rightInput ok _ _ _ => exact False.elim (bad.excludes ok)
  | leftInput ok bad =>
    cases n with
    | left h => exact False.elim (h.excludes ok)
    | leftInput => rfl
    | rightInput => rfl
    | right l h _ => rw [← ok.unique l,bad] at h; contradiction
  | right ok h bad ih =>
    cases n with
    | left f => exact False.elim (f.excludes ok)
    | leftInput l no => rw [← ok.unique l,h] at no; contradiction
    | right _ _ f => exact ih f
    | rightInput _ _ accepted _ => exact False.elim (bad.excludes accepted)
  | rightInput ok _ accepted _ =>
    cases n with
    | left f => exact False.elim (f.excludes ok)
    | leftInput => rfl
    | right _ _ f => exact False.elim (f.excludes accepted)
    | rightInput => rfl

inductive Inference (s : Source) (term : Term) where
  | yes (col : OutputColumn) (proof : Typed s term col)
  | no (code : String) (proof : Failed s term code)

def infer? (s : Source) : (term : Term) → Option (Inference s term)
  | .reference qual n => do
    match bindings : (s.namespace_.columns qual).filter (fun (c : OutputColumn) => c.name == n) with
    | [c] => return .yes c (.field bindings)
    | x :: y :: xs => return .no _ (.ambiguous bindings)
    | [] =>
      match e : qual with
      | some q =>
        if h : s.namespace_.matchingRelations q = [] then return .no _ (e.symm ▸ Failed.relation h)
        -- A qualified miss can fall back to a single-argument function.
        none
      | none =>
        match h : s.namespace_.matchingRelations n with
        | [] => return .no _ (by subst qual; exact .field bindings h)
        | [rel] =>
          if fn : rel.origin = .tableFunction then
            return .yes (whole s.anonymous rel n) (by subst qual; exact .row bindings h fn)
          none
        | _ => none
  | .constant b => some (.yes _ .literal)
  | .unary op x => do
    match ← infer? s x with
    | .no code h => return .no code (.unary h)
    | .yes a ok =>
      if h : op.accepts x a then return .yes _ (.unary op ok h)
      else return .no _ (.input op ok (Bool.eq_false_iff.mpr h))
  | .logical _ x y => do
    match ← infer? s x with
    | .no code h => return .no code (.left h)
    | .yes a lhs =>
      if l : x.booleanInput a then
        match ← infer? s y with
        | .no code h => return .no code (.right lhs l h)
        | .yes b rhs =>
          if r : y.booleanInput b then return .yes _ (.logical lhs l rhs r)
          else return .no _ (.rightInput lhs l rhs (Bool.eq_false_iff.mpr r))
      else return .no _ (.leftInput lhs (Bool.eq_false_iff.mpr l))

end SQLean.RoutineContract.RangeProjection
