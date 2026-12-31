import SQLean.SelectContract.Spec
import SQLean.AggregateContract.Spec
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

theorem numbered_order (slots : numbered uses = true) : ParameterOrder uses := by
  refine Or.inl ?_
  intro p member
  have positive := List.all_eq_true.mp slots p member
  cases p with
  | numbered n => exact of_decide_eq_true positive
  | anonymous _ => simp at positive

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

structure DefinitionHeader (profile : Profile) (catalog : Catalog) (d : PreparedQuery) : Prop where
  name : nameSupported d.name = true
  spelling : d.writtenTypes = [] ∨ writtenParameters d.writtenTypes = .ok d.types
  types : d.types.all (fun t => t.modifiers.isEmpty && (concreteType t).isSome) = true
  environment : WellFormedEnvironment catalog (parameters d)
  collation : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog (parameters d)

structure DefinitionValid (profile : Profile) (catalog : Catalog) (d : PreparedQuery)
    (output : List OutputColumn) : Prop extends DefinitionHeader profile catalog d where
  body : BodyValid profile catalog (parameters d) d.body output

theorem DefinitionValid.selectValid (h : DefinitionValid profile catalog d out) (kind : d.body = .query q) :
    SelectValid profile catalog (parameters d) q out := by
  have typed := kind ▸ h.body
  cases typed with
  | query valid slots => exact .certified h.environment h.collation h.supported valid (numbered_order slots)

def tableAggregate (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s => (s.source matches some (.table ..)) &&
      s.items.any AggregateContract.direct && AggregateContract.handles q
  | _ => false

def tableGrouped (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s => (s.source matches some (.table ..)) && !s.groupBy.isEmpty
  | _ => false

/-- An ordinary GROUP BY with exactly the projected scalar expressions
preserves their types. Exclude SQL92 ordinals, unbound output aliases and
grouping sets. The scalar derivation must bind each column in the input.
This rule concerns the descriptor, never the number of rows. -/
def groupedProjection? (q : Advanced.Query) : Option Advanced.Query := do
  let ⟨.select ⟨items,some (src@(.table ..)),predicate,keys,none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | none
  guard (!keys.isEmpty && keys.length ≤ 1664)
  let projected ← items.mapM fun
    | .expression e _ => some e
    | _ => none
  guard (keys == projected && keys.all fun
    | .column .. | .cast (.column ..) _ => true
    | .call f [.column ..] => builtinName f == some "length"
    | _ => false)
  return {body := .select {items,source := some src,whereClause := predicate}}

def existsJoin (kind : JoinKind) (left right : Advanced.From) (test : Advanced.Expr)
    (items : List Advanced.SelectItem) : Bool :=
  [.inner,.left,.right].contains kind && (left matches .table ..) && (right matches .table ..) &&
    CorrelatedContract.containsExists test && !items.isEmpty && items.all AggregateContract.direct

/-- In an ON predicate both inputs are visible before outer-join null
extension. Aggregate arguments see the joined row. Parameter occurrences
follow the written target list, sources and then the complete ON test. -/
inductive AggregateBody (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) :
    Advanced.Query → List OutputColumn → List Parameter → Prop where
  | table (shape : tableAggregate q = true)
      (typed : AggregateContract.Derivation p c ps q out uses) :
      AggregateBody p c ps q out uses
  | grouped (shape : groupedProjection? q = some projection)
      (typed : QueryValid p c ps [] projection out uses)
      (keys : out.all AggregateContract.sortable = true) :
      AggregateBody p c ps q out uses
  | joined (shape : existsJoin kind left right test items = true)
      (lhs : SourceValid p c ps [] (some left) l lu)
      (rhs : SourceValid p c ps [] (some right) r ru)
      (namespaces : JoinNamespacesValid l r right)
      (predicate : CorrelatedContract.Condition p c ps [l ++ r] (some test) condUses)
      (targets : AggregateContract.ItemsValid p c ps (joinScope kind l r) [] items out itemUses) :
      AggregateBody p c ps {body := .select {items, source := some (.join kind left right (.on test))}}
        out (itemUses ++ lu ++ ru ++ condUses)

structure AggregateDefinitionValid (p : Profile) (c : Catalog) (d : PreparedQuery)
    (out : List OutputColumn) : Prop extends DefinitionHeader p c d where
  body : ∃ q uses, d.body = .query q ∧ AggregateBody p c (parameters d) q out uses ∧ numbered uses = true

/-- Keep the original SELECT theorem for plan consumers with an empty
catalog. Only table-backed plans admit the additional aggregate rules. -/
def StoredDefinitionValid (p : Profile) (c : Catalog) (d : PreparedQuery) (out : List OutputColumn) : Prop :=
  match c with
  | [] => DefinitionValid p [] d out
  | t :: ts => DefinitionValid p (t :: ts) d out ∨ AggregateDefinitionValid p (t :: ts) d out

theorem StoredDefinitionValid.ofDefinition (h : DefinitionValid p c d out) :
    StoredDefinitionValid p c d out := by
  cases c with
  | nil => exact h
  | cons _ _ => exact Or.inl h

theorem StoredDefinitionValid.ofAggregate (supplied : c ≠ []) (h : AggregateDefinitionValid p c d out) :
    StoredDefinitionValid p c d out := by
  cases c with
  | nil => contradiction
  | cons _ _ => exact Or.inr h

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
  plans : ∀ e ∈ reg, StoredDefinitionValid profile catalog e.definition e.output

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
def assignment (e : Advanced.Expr) (type : SelectContract.ExprType) (target : ScalarType) : LiteralInput.Outcome :=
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

def assignable (e : Advanced.Expr) (type : SelectContract.ExprType) (target : ScalarType) : Bool :=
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
      (valid : StoredDefinitionValid profile catalog d output) :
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
