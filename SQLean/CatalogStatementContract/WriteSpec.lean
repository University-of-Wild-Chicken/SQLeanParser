import SQLean.CatalogStatementContract.RowSpec

namespace SQLean.CatalogStatementContract.Writes
open Advanced SelectContract Rows

/-- The scalar view contains exactly the ordinary columns visible to the write.
Nominal columns retain separate bindings with the same original qualifiers. -/
structure Scope where
  scalar : SelectContract.Scope
  named : Advanced.Expr → Option NominalContract.Target

def Scope.empty : Scope := ⟨.empty, fun _ => none⟩

def enumTarget (t : NominalContract.Target) := t.base matches .enumeration _

/-- The Boolean distinguishes a resolved type from an unknown string or NULL.
CASE must see a typed alternative before contextual enum input is available. -/
def enumAtom (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope)
    (t : NominalContract.Target) : Advanced.Expr → Option (Bool × List Parameter)
  | .null => some (false, [])
  | .literal (.text v) => do
    guard (!t.array && NominalContract.literalOK s t.base v)
    return (false, [])
  | .parameter (.numbered n) => do
    let b ← params.find? (·.index == n)
    guard (n > 0 && NominalContract.resolve s b.type == some t)
    return (true, [.numbered n])
  | .cast (.parameter (.numbered n)) decl => do
    let b ← params.find? (·.index == n)
    guard (n > 0 && NominalContract.resolve s decl == some t && NominalContract.bindingFits s b.type t)
    return (true, [.numbered n])
  | .cast (.literal (.text v)) decl => do
    guard (!t.array && NominalContract.resolve s decl == some t && NominalContract.literalOK s t.base v)
    return (true, [])
  | .cast (.column q n ns) decl => do
    guard (!t.array && NominalContract.resolve s decl == some t)
    let [c] := (scope.scalar.columns q ns).filter (·.name == n) | none
    guard (c.type.base == .text)
    return (true, [])
  | .cast .null decl => do
    guard (NominalContract.resolve s decl == some t)
    return (true, [])
  | e => do
    guard (scope.named e == some t)
    return (true, [])

def enumCompare (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope)
    (op : BinOp) (l r : Advanced.Expr) : Option (List Parameter) := do
  guard ([BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op)
  let t ← (scope.named l).orElse fun _ => scope.named r
  guard (!t.array && enumTarget t)
  let (_,lu) ← enumAtom s params scope t l
  let (_,ru) ← enumAtom s params scope t r
  return lu ++ ru

def enumList (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope)
    (left : Advanced.Expr) (values : List Advanced.Expr) : Option (List Parameter) := do
  let t ← scope.named left
  guard (!t.array && enumTarget t && !values.isEmpty)
  let pairs ← values.mapM (enumAtom s params scope t)
  return pairs.flatMap Prod.snd

inductive JointPredicate (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv)
    (scope : Scope) : Option Advanced.Expr → List Parameter → Prop where
  | ordinary (proof : PredicateValidCore NoSubqueries p params [] scope.scalar e uses) :
      JointPredicate p s params scope e uses
  | comparison (proof : enumCompare s params scope op l r = some uses) :
      JointPredicate p s params scope (some (.binary op l r)) uses
  | membership (checked : enumList s params scope l values = some uses) :
      JointPredicate p s params scope (some (.inList l values)) uses
  | logical (opOK : op = .and ∨ op = .or)
      (left : JointPredicate p s params scope (some l) lu) (right : JointPredicate p s params scope (some r) ru) :
      JointPredicate p s params scope (some (.binary op l r)) (lu ++ ru)
  | negate (sub : JointPredicate p s params scope (some e) u) :
      JointPredicate p s params scope (some (.unary .not e)) u

/-- A searched CASE resolves each condition as Boolean. Result expressions
and their order are preserved while checking their common type, assignment
and collation. Positive numbered/list uses come from the actual expressions. -/
def valueCase (branches : List (Advanced.Expr × Advanced.Expr)) (otherwise : Advanced.Expr) : Advanced.Expr :=
  .caseExpr none (branches.map fun b => (.literal (.bool true), b.2)) (some otherwise)

inductive Guards (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) :
    List (Advanced.Expr × Advanced.Expr) → List Parameter → Prop where
  | nil : Guards p s params scope [] []
  | cons (predicate : JointPredicate p s params scope (some guardExpr) gu)
      (result : ExprValidCore NoSubqueries params [] scope.scalar e t u)
      (tail : Guards p s params scope rest us) :
      Guards p s params scope ((guardExpr,e)::rest) (gu ++ u ++ us)

inductive EnumArms (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope)
    (t : NominalContract.Target) : List (Advanced.Expr × Advanced.Expr) → Bool → List Parameter → Prop where
  | nil : EnumArms p s params scope t [] false []
  | cons (predicate : JointPredicate p s params scope (some guardExpr) gu)
      (result : enumAtom s params scope t e = some (typed,u))
      (tail : EnumArms p s params scope t rest other us) :
      EnumArms p s params scope t ((guardExpr,e)::rest) (typed || other) (gu ++ u ++ us)

inductive Value (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) :
    Field → Advanced.Expr → List Parameter → Prop where
  | ordinary (typed : ExprValidCore NoSubqueries params [] scope.scalar e t u)
      (collated : ExprCollationValidCore NoSubqueries p params [] scope.scalar e t coll)
      (cast : MutationContract.assignable e t c.type.base = true) :
      Value p s params scope (.ordinary c) e u
  | enum (target : enumTarget c.type = true) (atom : enumAtom s params scope c.type e = some (typed,uses)) :
      Value p s params scope (.named c) e uses
  | ordinaryCase (guards : Guards p s params scope branches uses)
      (fallback : ExprValidCore NoSubqueries params [] scope.scalar no nt nu)
      (result : ExprValidCore NoSubqueries params [] scope.scalar (valueCase branches no) t resultUses)
      (collated : ExprCollationValidCore NoSubqueries p params [] scope.scalar (valueCase branches no) t coll)
      (assign : MutationContract.assignable (valueCase branches no) t c.type.base = true) :
      Value p s params scope (.ordinary c) (.caseExpr none branches (some no)) (uses ++ nu)
  | enumCase (target : enumTarget c.type = true) (present : branches ≠ [])
      (arms : EnumArms p s params scope c.type branches ty uses)
      (elseValue : enumAtom s params scope c.type no = some (tn,nu)) (context : ty || tn) :
      Value p s params scope (.named c) (.caseExpr none branches (some no)) (uses ++ nu)

inductive Values (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) :
    List Field → List Advanced.Expr → List Parameter → Prop where
  | nil : Values p s params scope [] [] []
  | cons (head : Value p s params scope c e u) (tail : Values p s params scope cs es us) :
      Values p s params scope (c::cs) (e::es) (u++us)

inductive Tuples (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope)
    (cols : List Field) : List (List Advanced.Expr) → List Parameter → Prop where
  | nil : Tuples p s params scope cols [] []
  | cons (head : Values p s params scope cols es u) (tail : Tuples p s params scope cols rest us) :
      Tuples p s params scope cols (es::rest) (u++us)

def targets (fields : List Field) (names : List Name) (width : Nat) : Option (List Field) := do
  guard (width > 0)
  if names.isEmpty then
    guard (width ≤ fields.length)
    return fields.take width
  guard (names.Nodup && names.length == width)
  names.mapM fun n => do
    let [c] := fields.filter (·.name == n) | none
    return c

end SQLean.CatalogStatementContract.Writes
