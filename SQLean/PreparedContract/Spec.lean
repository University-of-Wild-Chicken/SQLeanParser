import SQLean.SelectContract.Spec
import SQLean.MutationTreeContract.Spec
import SQLean.AssignmentContract
import SQLean.TypeModifierContract.Spec

/-! SQL prepared SELECT statements in one PostgreSQL 16 session. Bound names
and descriptors are part of the registry. Dependencies, catalog objects and
search-path resolution are stable across the represented session operations. -/
namespace SQLean.PreparedContract
open Advanced SelectContract

def profileName := "sqlean-pg16-prepared-v0.1"

/-- PrepareQuery in commands/prepare.c resolves each declared type with
typenameTypeId. LookupTypeNameExtended in parser/parse_type.c checks the
array and modifier, but the SETOF marker is irrelevant to this OID lookup.
Only PREPARE applies this convention. Keep the spelling in the AST. -/
def writtenParameter (written : RoutineTargetType) : TypeModifierContract.Result DataType := do
  let type ← match written with
    | .named t => do
      let t := {t with setOf := false}
      if t.base.modifiers.isEmpty && !(t.base.name matches .negativeScaleNumeric ..) then pure t.lookupType
      else do
        if t.base.name matches .named none _ then throw .outside
        let baseName := if t.base.name matches .negativeScaleNumeric .. then TypeName.numeric else t.base.name
        TypeModifierContract.declaration none {t with base := ⟨baseName,[]⟩} (ConversionContract.modifierExprs t.base)
    | .modified t modifiers [] => do
      if t.base.name matches .named none _ then throw .outside
      TypeModifierContract.declaration none {t with setOf := false} modifiers
    | _ => throw .outside
  let some resolved := concreteType type | throw .outside
  return resolved.unmodified.dataType

theorem named_setof_oid (t : ObjectTypeName) :
    writtenParameter (.named {t with setOf := true}) =
    writtenParameter (.named {t with setOf := false}) := rfl

theorem modified_setof_oid (t : ObjectTypeName) (args : List Advanced.Expr) :
    writtenParameter (.modified {t with setOf := true} args []) =
    writtenParameter (.modified {t with setOf := false} args []) := rfl

def writtenParameters (inputs : List RoutineTargetType) : TypeModifierContract.Result (List DataType) :=
  inputs.mapM writtenParameter

def parameters (d : PreparedQuery) : SelectContract.ParameterEnv :=
  d.types.zipIdx.map fun (type, i) => ⟨i + 1, type, true⟩

def nameSupported (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize < 64

def numbered (uses : List Parameter) : Bool :=
  uses.all (fun p => match p with | .numbered i => i > 0 | .anonymous _ => false)

inductive ParameterMode (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (tree : MutationTree) (output : List OutputColumn) : Prop where
  | closed (noneDeclared : ps = []) : ParameterMode p c ps tree output
  | positional (lowered : MutationTreeContract.ordinary tree = some stmt)
      (typed : MutationContract.BodyValid p c ps stmt output uses) (slots : numbered uses = true) :
      ParameterMode p c ps tree output

inductive BodyValid (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) : PreparedBody → List OutputColumn → Prop where
  | query (typed : QueryValid p c ps [] q out uses) (slots : numbered uses = true) : BodyValid p c ps (.query q) out
  | into (typed : QueryValid p c ps [] q out uses) (slots : numbered uses = true) :
      BodyValid p c ps (.selectInto target q) []
  | mutation (typed : MutationTreeContract.Valid p c ps tree out) (slots : ParameterMode p c ps tree out) :
      BodyValid p c ps (.mutation tree) out

structure DefinitionValid (profile : Profile) (catalog : Catalog) (d : PreparedQuery)
    (output : List OutputColumn) : Prop where
  name : nameSupported d.name = true
  spelling : d.writtenTypes = [] ∨ writtenParameters d.writtenTypes = .ok d.types
  types : d.types.all (fun t => t.modifiers.isEmpty && (concreteType t).isSome) = true
  environment : WellFormedEnvironment catalog (parameters d)
  collation : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog (parameters d)
  body : BodyValid profile catalog (parameters d) d.body output

theorem DefinitionValid.selectValid (h : DefinitionValid profile catalog d out) (kind : d.body = .query q) :
    SelectValid profile catalog (parameters d) q out := by
  have typed := kind ▸ h.body
  cases typed with
  | query valid slots =>
    refine .certified h.environment h.collation h.supported valid (Or.inl ?_)
    intro p member
    have positive := List.all_eq_true.mp slots p member
    cases p with
    | numbered n => exact of_decide_eq_true positive
    | anonymous _ => simp at positive

def descriptorOnly : PreparedBody → Bool
  | .selectInto .. => false
  | _ => true

structure Entry where
  definition : PreparedQuery
  output : List OutputColumn
  deriving Repr, BEq, Inhabited

abbrev Registry := List Entry

def named (reg : Registry) (name : Name) := reg.filter (fun e => e.definition.name == name)

structure RegistryValid (profile : Profile) (catalog : Catalog) (reg : Registry) : Prop where
  unique : (reg.map (·.definition.name)).Nodup
  plans : ∀ e ∈ reg, DefinitionValid profile catalog e.definition e.output

/-- EXECUTE transforms ordinary scalar operands with assignment coercion.
This bounded rule allows closed literals, casts and arithmetic/Boolean trees
with contextual input and built-in assignment casts. -/
inductive ClosedOperand : Advanced.Expr → Prop where
  | decimal : ClosedOperand (.decimal s)
  | literal : ClosedOperand (.literal v)
  | null : ClosedOperand .null
  | unary : ClosedOperand a → ClosedOperand (.unary op a)
  | binary : ClosedOperand a → ClosedOperand b → ClosedOperand (.binary op a b)
  | cast : ClosedOperand a → ClosedOperand (.cast a type)

/-- In EXECUTE, raw strings first undergo contextual input conversion.
Concrete numeric narrowing and output to a string target are assignment
coercions. Their value-level evaluation can still fail at execution. -/
def assignment (e : Advanced.Expr) (type : ExprType) (target : ScalarType) : LiteralInput.Outcome :=
  match e with
  | .literal (.text s) => LiteralInput.classify target s
  | _ =>
    if AssignmentContract.assignable e type target then .accepted
    else match type with
      | none => .outside
      | some source =>
        let a := source.base.unmodified
        let b := target.unmodified
        if b.isString || (a.numericRank.isSome && b.numericRank.isSome) then .accepted
        else if (a.numericRank.isSome || a == .bool || a.isString) &&
            (b.numericRank.isSome || b == .bool) then .refused "42804"
        else .outside

def assignable (e : Advanced.Expr) (type : ExprType) (target : ScalarType) : Bool :=
  decide (assignment e type target = .accepted)

inductive ArgumentsValid (profile : Profile) (catalog : Catalog) : List Advanced.Expr → List DataType → Prop where
  | nil : ArgumentsValid profile catalog [] []
  | cons (closed : ClosedOperand e)
      (typed : ExprValidCore (QueryValid profile catalog []) [] [] .empty e type [])
      (collation : ExprCollationValidCore (QueryValid profile catalog []) profile [] [] .empty e type coll)
      (target : concreteType declaration = some base) (cast : assignable e type base = true)
      (tail : ArgumentsValid profile catalog es ds) : ArgumentsValid profile catalog (e :: es) (declaration :: ds)

/-- ExecuteQuery and ExplainExecuteQuery enter parameter transformation
only when the plan declares at least one slot. Preserve every written
operand in the AST, even when the plan consumes none. -/
def effectiveOperands (types : List DataType) (args : List Advanced.Expr) : List Advanced.Expr :=
  if types.isEmpty then [] else args

theorem effectiveOperands.noParameters (args : List Advanced.Expr) :
    effectiveOperands [] args = [] := rfl

theorem effectiveOperands.nonempty (first : DataType) (rest : List DataType) (args : List Advanced.Expr) :
    effectiveOperands (first :: rest) args = args := rfl

inductive Transition (profile : Profile) (catalog : Catalog) (before : Registry) :
    PreparedCommand → List OutputColumn → Registry → Prop where
  | prepare (fresh : named before d.name = [])
      (valid : DefinitionValid profile catalog d output) :
      Transition profile catalog before (.prepare d) [] (⟨d, output⟩ :: before)
  | execute (resolved : named before name = [entry]) (noCreation : descriptorOnly entry.definition.body = true)
      (args : ArgumentsValid profile catalog (effectiveOperands entry.definition.types operands) entry.definition.types) :
      Transition profile catalog before (.execute name operands) entry.output before
  | deallocate (resolved : named before name = [entry]) :
      Transition profile catalog before (.deallocate (some name)) []
        (before.filter (fun e => e.definition.name != name))
  | all : Transition profile catalog before (.deallocate none) [] []

structure Certificate (profile : Profile) (catalog : Catalog) (before : Registry) (cmd : PreparedCommand) where
  output : List OutputColumn
  after : Registry
  validBefore : RegistryValid profile catalog before
  transition : Transition profile catalog before cmd output after
  validAfter : RegistryValid profile catalog after

end SQLean.PreparedContract
