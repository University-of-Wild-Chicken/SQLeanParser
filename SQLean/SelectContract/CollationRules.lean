import SQLean.SelectContract.ExpressionSpec
import SQLean.SelectContract.CollationApplications

/-! Independent expression collation derivations. Type validity is a separate
premise. Native argument coercions and explicit/implicit merge strength are
recorded even when an operator's Boolean result has no collation. -/
namespace SQLean.SelectContract
open Advanced

/-- In the supported named scalar families only parse_ident returns a
collatable type. Only its str slot supplies a collation. -/
def namedScalarCollation (type : ExprType) (inputs : List CollationDerivation) : CollationDerivation :=
  resultCollation type ((inputs.find? fun d => d != .none).getD .none)

inductive CollationAtom : Advanced.Expr → ExprType → CollationDerivation → Prop where
  | wholeRow : CollationAtom (.column qualifier name schema)
      (some ⟨.catalogAtom .anonymousRecord,nullable⟩) .none
  | int : CollationAtom (.literal (.int value)) type .none
  | decimal : CollationAtom (.decimal value) type .none
  | bool : CollationAtom (.literal (.bool value)) type .none
  | signedInt : CollationAtom (.unary .neg (.literal (.int value))) type .none
  | text : CollationAtom (.literal (.text value)) type .none
  | null : CollationAtom .null none .none
  | context : CollationAtom (.contextValue value) (some (contextValueType value))
      (.stored (contextValueType value).base.defaultCollation)

inductive IndependentCollationChildren : Advanced.Expr → List Advanced.Expr → Prop where
  | constructedRow : IndependentCollationChildren (.row fields) fields
  | constructorProjection : IndependentCollationChildren (.fieldSelect (.row fields) name) fields
  | isNull : IndependentCollationChildren (.isNull arg negated) [arg]
  | isNullRow : IndependentCollationChildren (.isNull (.row fields) negated) fields
  | distinctNullLeft : IndependentCollationChildren (.distinctFrom .null arg negated) [arg]
  | distinctNullRight : IndependentCollationChildren (.distinctFrom arg .null negated) [arg]
  | distinctRowNullLeft : IndependentCollationChildren (.distinctFrom .null (.row fields) negated) fields
  | distinctRowNullRight : IndependentCollationChildren (.distinctFrom (.row fields) .null negated) fields

/-- Each row-comparison field has an independent selected operator and input
collation. Explicit identities in different field pairs do not conflict. -/
inductive ComparisonCollations :
    List Advanced.Expr → List ExprType → List CollationDerivation →
    List Advanced.Expr → List ExprType → List CollationDerivation →
    List FunctionOverload → Prop where
  | nil : ComparisonCollations [] [] [] [] [] [] []
  | cons (coercion : contextualCollations [a, b] [ta, tb] [da, db]
        (concreteCollationTargets selected.inputs) = some coerced)
      (merge : CollationDerivation.mergeList coerced = some input)
      (tail : ComparisonCollations as ats ads bs bts bds rest) :
      ComparisonCollations (a :: as) (ta :: ats) (da :: ads)
        (b :: bs) (tb :: bts) (db :: bds) (selected :: rest)

/-- A row comparison SubLink has one independent input-collation context per field.
The right input is a finalized child output, represented by PostgreSQL's
PARAM_SUBLINK behavior rather than by a new raw literal or scalar SubLink. -/
inductive SubqueryComparisonCollations :
    List Advanced.Expr → List ExprType → List CollationDerivation →
    List OutputColumn → List FunctionOverload → Prop where
  | nil : SubqueryComparisonCollations [] [] [] [] []
  | cons (arguments : selected.inputs = [leftType, rightType])
      (merge : CollationDerivation.merge
        (coercedCollation expr type leftType derivation)
        (knownCoercedCollation column.type.base rightType (.stored column.collation)) = some input)
      (tail : SubqueryComparisonCollations exprs types derivations columns rest) :
      SubqueryComparisonCollations (expr :: exprs) (type :: types)
        (derivation :: derivations) (column :: columns) (selected :: rest)

inductive CaseConditionCollations :
    ExactType → CollationDerivation → List Advanced.Expr →
    List ExprType → List CollationDerivation → Prop where
  | nil : CaseConditionCollations operand derivation [] [] []
  | cons (selected : equalityOverload (.known operand) (scalarInput condition type) = some signature)
      (arguments : signature.inputs = [leftType, rightType])
      (merge : CollationDerivation.merge
        (knownCoercedCollation operand.base leftType derivation)
        (coercedCollation condition type rightType conditionDerivation) = some input)
      (tail : CaseConditionCollations operand derivation conditions types derivations) :
      CaseConditionCollations operand derivation (condition :: conditions)
        (type :: types) (conditionDerivation :: derivations)

/-- Ungrouped IN members are independent equality comparisons. -/
inductive InScalarCollations (arg : Advanced.Expr) (type : ExprType) (derivation : CollationDerivation) :
    List (Advanced.Expr × ExprType × CollationDerivation) → Prop where
  | nil : InScalarCollations arg type derivation []
  | cons (selected : equalityOverload (scalarInput arg type) (scalarInput value valueType) = some signature)
      (coercions : contextualCollations [arg, value] [type, valueType] [derivation, valueDerivation]
        (concreteCollationTargets signature.inputs) = some coerced)
      (merged : CollationDerivation.mergeList coerced = some input)
      (tail : InScalarCollations arg type derivation rest) :
      InScalarCollations arg type derivation ((value, valueType, valueDerivation) :: rest)

/-- PostgreSQL combines two or more Var-free RHS members into one array
when their common type has an array type. Remaining Var-bearing members keep
independent equality contexts. -/
inductive InCollations (arg : Advanced.Expr) (type : ExprType) (derivation : CollationDerivation)
    (es : List Advanced.Expr) (types : List ExprType) (derivations : List CollationDerivation) : Prop where
  | scalar (few : (inConstantArguments es types derivations).length ≤ 1)
      (pairs : InScalarCollations arg type derivation (inCollationArguments es types derivations)) :
      InCollations arg type derivation es types derivations
  | noCommon (common : conditionalBase (scalarInput arg type ::
        (inConstantArguments es types derivations).map (fun row => scalarInput row.1 row.2.1)) = none)
      (pairs : InScalarCollations arg type derivation (inCollationArguments es types derivations)) :
      InCollations arg type derivation es types derivations
  | arrays (common : conditionalBase (scalarInput arg type ::
        (inConstantArguments es types derivations).map (fun row => scalarInput row.1 row.2.1)) = some base)
      (noArrayType : base.isArray = true)
      (pairs : InScalarCollations arg type derivation (inCollationArguments es types derivations)) :
      InCollations arg type derivation es types derivations
  | grouped (many : 1 < (inConstantArguments es types derivations).length)
      (common : conditionalBase (scalarInput arg type ::
        (inConstantArguments es types derivations).map (fun row => scalarInput row.1 row.2.1)) = some base)
      (hasArrayType : base.isArray = false)
      (coercions : coercedCollations
        ((inConstantArguments es types derivations).map Prod.fst)
        ((inConstantArguments es types derivations).map (fun row => row.2.1))
        ((inConstantArguments es types derivations).map (fun row => row.2.2))
        (List.replicate (inConstantArguments es types derivations).length base) = some coerced)
      (arrayMerge : CollationDerivation.mergeList coerced = some arrayInput)
      (selected : equalityOverload (.known ⟨base, false⟩) (.known ⟨base, false⟩) = some signature)
      (inputs : signature.inputs = [leftType, rightType])
      (merged : CollationDerivation.merge
        (knownCoercedCollation base leftType (coercedCollation arg type base derivation))
        (knownCoercedCollation base.asArray rightType.asArray (base.asArray.collationResult arrayInput)) = some input)
      (pairs : InScalarCollations arg type derivation (inVariableArguments es types derivations)) :
      InCollations arg type derivation es types derivations

set_option inductive.autoPromoteIndices false in
mutual
  inductive ExprCollationValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
      CTEEnv → Scope →
      Advanced.Expr → ExprType → CollationDerivation → Prop where
    | atom (typed : ExprValidCore subqueries params env scope expr type uses)
        (atom : CollationAtom expr type derivation) :
        ExprCollationValidCore subqueries profile params env scope expr type derivation
    | foldedInteger (typed : ExprValidCore subqueries params env scope expr type uses)
        (folded : rawIntegerValue expr = some value) :
        ExprCollationValidCore subqueries profile params env scope expr type .none
    | exists (query : subqueries (CTEEnv.nested env) child output uses) :
        ExprCollationValidCore subqueries profile params env scope (.exists child)
          (some ⟨.bool, false⟩) .none
    | scalarQuery (query : subqueries (CTEEnv.nested env) child [column] uses)
        (reentry : column.type.base.collatable = false ∨ column.collation.isSome = true) :
        ExprCollationValidCore subqueries profile params env scope (.scalarQuery child)
          (some ⟨column.type.base, true⟩) (.stored column.collation)
    | arrayQuery (query : subqueries (CTEEnv.nested env) child [column] uses)
        (reentry : column.type.base.collatable = false ∨ column.collation.isSome = true) :
        ExprCollationValidCore subqueries profile params env scope (.arrayQuery child)
          (some ⟨column.type.base.asArray, false⟩) (.stored column.collation)
    /-- PARAM_SUBLINK reentry is a stored child identity, independently of
    scalar SubLink's implicit-invalid collation boundary. -/
    | rowSubLink (operation : rowComparisonOperator binary = some op)
        (typed : ExprValidCore subqueries params env scope
          (.binary binary (.row fields) (.scalarQuery child)) result uses)
        (left : ExprCollationListValidCore subqueries profile params env scope fields types derivations)
        (query : subqueries (CTEEnv.nested env) child output queryUses)
        (selected : quantifiedRowSignature op (scalarInputs fields types)
          (output.map (fun column => ScalarInput.known column.type)) = some signatures)
        (pairs : SubqueryComparisonCollations fields types derivations output signatures) :
        ExprCollationValidCore subqueries profile params env scope
          (.binary binary (.row fields) (.scalarQuery child)) result .none
    | quantifiedRowQuery (typed : ExprValidCore subqueries params env scope
          (.quantifiedQuery op quantifier (.row fields) child) result uses)
        (left : ExprCollationListValidCore subqueries profile params env scope fields types derivations)
        (query : subqueries (CTEEnv.nested env) child output queryUses)
        (selected : quantifiedRowSignature op (scalarInputs fields types)
          (output.map (fun column => ScalarInput.known column.type)) = some signatures)
        (pairs : SubqueryComparisonCollations fields types derivations output signatures) :
        ExprCollationValidCore subqueries profile params env scope
          (.quantifiedQuery op quantifier (.row fields) child) result .none
    | quantifiedQuery (typed : ExprValidCore subqueries params env scope (.quantifiedQuery op quantifier arg child) result uses)
        (left : ExprCollationValidCore subqueries profile params env scope arg type derivation)
        (query : subqueries (CTEEnv.nested env) child [column] queryUses)
        (selected : comparisonOverload op (scalarInput arg type) (.known column.type) = some signature)
        (arguments : signature.inputs = [leftType, rightType])
        (merge : CollationDerivation.merge
          (coercedCollation arg type leftType derivation)
          (knownCoercedCollation column.type.base rightType (.stored column.collation)) = some input) :
        ExprCollationValidCore subqueries profile params env scope (.quantifiedQuery op quantifier arg child) result .none
    | inQuery (typed : ExprValidCore subqueries params env scope (.inQuery arg child) result uses)
        (left : ExprCollationValidCore subqueries profile params env scope arg type derivation)
        (query : subqueries (CTEEnv.nested env) child [column] queryUses)
        (selected : equalityOverload (scalarInput arg type) (.known column.type) = some signature)
        (arguments : signature.inputs = [leftType, rightType])
        (merge : CollationDerivation.merge
          (coercedCollation arg type leftType derivation)
          (knownCoercedCollation column.type.base rightType (.stored column.collation)) = some input) :
        ExprCollationValidCore subqueries profile params env scope (.inQuery arg child) result .none
    | inRowQuery (typed : ExprValidCore subqueries params env scope (.inQuery (.row fields) child) result uses)
        (left : ExprCollationListValidCore subqueries profile params env scope fields types derivations)
        (query : subqueries (CTEEnv.nested env) child output queryUses)
        (selected : rowDistinctSignature (scalarInputs fields types)
          (output.map (fun column => ScalarInput.known column.type)) = some signatures)
        (pairs : SubqueryComparisonCollations fields types derivations output signatures) :
        ExprCollationValidCore subqueries profile params env scope (.inQuery (.row fields) child) result .none
    | parameter (present : binding ∈ params) (identity : binding.index = parameterIndex parameter)
        (supported : concreteType binding.type = some base) :
        ExprCollationValidCore subqueries profile params env scope (.parameter parameter)
          (some ⟨base.unmodified, binding.nullable⟩) (.stored base.unmodified.defaultCollation)
    | column (resolved : Resolves scope qualifier name column schema) :
        ExprCollationValidCore subqueries profile params env scope (.column qualifier name schema)
          (some column.type) (.stored column.collation)
    | application (typed : ExprValidCore subqueries params env scope expr type uses)
        (children : ExprCollationListValidCore subqueries profile params env scope es types derivations)
        (application : CollationApplication expr es types targets)
        (coercions : contextualCollations es types derivations targets = some coerced)
        (merge : CollationDerivation.mergeList coerced = some input) :
        ExprCollationValidCore subqueries profile params env scope expr type (applicationResultCollation expr type input)
    | independent (typed : ExprValidCore subqueries params env scope expr type uses)
        (children : ExprCollationListValidCore subqueries profile params env scope es types derivations)
        (shape : IndependentCollationChildren expr es) :
        ExprCollationValidCore subqueries profile params env scope expr type .none
    | cast (typed : ExprValidCore subqueries params env scope (.cast arg target) type uses)
        (child : ExprCollationValidCore subqueries profile params env scope arg input derivation)
        (supported : collationCastTarget target = some base) :
        ExprCollationValidCore subqueries profile params env scope (.cast arg target) type
          (coercedCollation arg input base derivation)
    | collate (typed : ExprValidCore subqueries params env scope (.collate arg name) type uses)
        (child : ExprCollationValidCore subqueries profile params env scope arg type derivation)
        (resolved : profile.collations.lookup name = some entry)
        (allowed : (scalarInput arg type).base.isNone ||
          (scalarInput arg type).base.any ScalarType.collatable = true) :
        ExprCollationValidCore subqueries profile params env scope (.collate arg name) type (.explicit entry.id)
    | castArray (typed : ExprValidCore subqueries params env scope (.cast (.array es) target) type uses)
        (supported : transientType target = some base)
        (elements : ArrayCollationValidCore subqueries profile params env scope base es derivation) :
        ExprCollationValidCore subqueries profile params env scope (.cast (.array es) target) type derivation
    | subscript (typed : ExprValidCore subqueries params env scope (.subscript arg indices) type uses)
        (base : ExprCollationValidCore subqueries profile params env scope arg input derivation)
        (bounds : ExprCollationListValidCore subqueries profile params env scope
          (indices.flatMap Subscript.expressions) boundTypes boundDerivations) :
        ExprCollationValidCore subqueries profile params env scope (.subscript arg indices) type
          (resultCollation type derivation)
    | rowComparison (typed : ExprValidCore subqueries params env scope (.binary op.toBinOp (.row as) (.row bs)) type uses)
        (left : ExprCollationListValidCore subqueries profile params env scope as ats ads)
        (right : ExprCollationListValidCore subqueries profile params env scope bs bts bds)
        (selected : rowComparisonSignature op (scalarInputs as ats) (scalarInputs bs bts) = some signatures)
        (pairs : ComparisonCollations as ats ads bs bts bds signatures) :
        ExprCollationValidCore subqueries profile params env scope (.binary op.toBinOp (.row as) (.row bs)) type .none
    | rowDistinct (typed : ExprValidCore subqueries params env scope (.distinctFrom (.row as) (.row bs) negated) type uses)
        (left : ExprCollationListValidCore subqueries profile params env scope as ats ads)
        (right : ExprCollationListValidCore subqueries profile params env scope bs bts bds)
        (selected : rowDistinctSignature (scalarInputs as ats) (scalarInputs bs bts) = some signatures)
        (pairs : ComparisonCollations as ats ads bs bts bds signatures) :
        ExprCollationValidCore subqueries profile params env scope (.distinctFrom (.row as) (.row bs) negated) type .none
    | inList (typed : ExprValidCore subqueries params env scope (.inList arg es) type uses)
        (child : ExprCollationValidCore subqueries profile params env scope arg input derivation)
        (children : ExprCollationListValidCore subqueries profile params env scope es types derivations)
        (contexts : InCollations arg input derivation es types derivations) :
        ExprCollationValidCore subqueries profile params env scope (.inList arg es) type .none
    | between (typed : ExprValidCore subqueries params env scope (.between arg lower upper negated) type uses)
        (args : ExprCollationListValidCore subqueries profile params env scope [arg, lower, upper] [ta, tl, tu] [da, dl, du])
        (low : comparisonOverload .ge (scalarInput arg ta) (scalarInput lower tl) = some lowOperator)
        (high : comparisonOverload .le (scalarInput arg ta) (scalarInput upper tu) = some highOperator)
        (pairs : ComparisonCollations [arg, arg] [ta, ta] [da, da]
          [lower, upper] [tl, tu] [dl, du] [lowOperator, highOperator]) :
        ExprCollationValidCore subqueries profile params env scope (.between arg lower upper negated) type .none
    | extract (typed : ExprValidCore subqueries params env scope (.extract field arg) type uses)
        (child : ExprCollationValidCore subqueries profile params env scope arg input derivation)
        (selected : extractSignature (scalarInput arg input) = some signature) :
        ExprCollationValidCore subqueries profile params env scope (.extract field arg) type .none
    | defaultCall (typed : ExprValidCore subqueries params env scope (.call name es) type uses)
        (children : ExprCollationListValidCore subqueries profile params env scope es types derivations)
        (callee : builtinName name = some "make_interval")
        (arguments : ArgumentsBound makeIntervalParameters (es.map fun _ => none)
          (scalarInputs es types) inputs) :
        ExprCollationValidCore subqueries profile params env scope (.call name es) type .none
    | pathNamed (typed : ExprValidCore subqueries params env scope (.namedCall name args) type uses)
        (children : ExprCollationListValidCore subqueries profile params env scope
          (args.map CallArgument.expression) types derivations)
        (callee : builtinName name = some functionName)
        (signature : namedScalarSignature functionName (args.map CallArgument.name?)
          (scalarInputs (args.map CallArgument.expression) types) = some selected) :
        ExprCollationValidCore subqueries profile params env scope (.namedCall name args) type
          (namedScalarCollation type derivations)
    | namedCall (typed : ExprValidCore subqueries params env scope (.namedCall name args) type uses)
        (children : ExprCollationListValidCore subqueries profile params env scope
          (args.map CallArgument.expression) types derivations)
        (callee : builtinName name = some "make_interval")
        (arguments : ArgumentsBound makeIntervalParameters (args.map CallArgument.name?)
          (scalarInputs (args.map CallArgument.expression) types) inputs) :
        ExprCollationValidCore subqueries profile params env scope (.namedCall name args) type .none
    | substring (typed : ExprValidCore subqueries params env scope (.substring form es) type uses)
        (children : ExprCollationListValidCore subqueries profile params env scope es types derivations)
        (arguments : SubstringArguments form (scalarInputs es types) inputs)
        (selected : resolveOverload substringCatalog inputs = some signature)
        (targets : substringCollationTargets form signature.inputs = some lexicalTargets)
        (coercions : coercedCollations es types derivations lexicalTargets = some coerced)
        (merge : CollationDerivation.mergeList (substringCollationOrder form coerced) = some input) :
        ExprCollationValidCore subqueries profile params env scope (.substring form es) type (resultCollation type input)
    | searchedCase (typed : ExprValidCore subqueries params env scope (.caseExpr none branches otherwise) (some type) uses)
        (conditions : ExprCollationListValidCore subqueries profile params env scope
          (branches.map Prod.fst) conditionTypes conditionDerivations)
        (results : ExprCollationListValidCore subqueries profile params env scope
          (branches.map Prod.snd ++ otherwise.toList) resultTypes resultDerivations)
        (coercions : coercedCollations (branches.map Prod.snd ++ otherwise.toList)
          resultTypes resultDerivations
          (List.replicate (branches.length + otherwise.toList.length) type.base) = some coerced)
        (merge : CollationDerivation.mergeList coerced = some input) :
        ExprCollationValidCore subqueries profile params env scope (.caseExpr none branches otherwise)
          (some type) (type.base.collationResult input)
    | simpleCase (typed : ExprValidCore subqueries params env scope (.caseExpr (some operand) branches otherwise) (some type) uses)
        (operandValid : ExprCollationValidCore subqueries profile params env scope operand operandType operandDerivation)
        (conditions : ExprCollationListValidCore subqueries profile params env scope
          (branches.map Prod.fst) conditionTypes conditionDerivations)
        (comparisons : CaseConditionCollations (caseOperandType operandType operand)
          (.stored (coercedCollation operand operandType
            (caseOperandType operandType operand).base operandDerivation).identity)
          (branches.map Prod.fst) conditionTypes conditionDerivations)
        (results : ExprCollationListValidCore subqueries profile params env scope
          (branches.map Prod.snd ++ otherwise.toList) resultTypes resultDerivations)
        (coercions : coercedCollations (branches.map Prod.snd ++ otherwise.toList)
          resultTypes resultDerivations
          (List.replicate (branches.length + otherwise.toList.length) type.base) = some coerced)
        (merge : CollationDerivation.mergeList coerced = some input) :
        ExprCollationValidCore subqueries profile params env scope (.caseExpr (some operand) branches otherwise)
          (some type) (type.base.collationResult input)

  inductive ExprCollationListValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
      CTEEnv → Scope →
      List Advanced.Expr → List ExprType → List CollationDerivation → Prop where
    | nil : ExprCollationListValidCore subqueries profile params env scope [] [] []
    | cons (head : ExprCollationValidCore subqueries profile params env scope expr type derivation)
        (tail : ExprCollationListValidCore subqueries profile params env scope exprs types derivations) :
        ExprCollationListValidCore subqueries profile params env scope (expr :: exprs) (type :: types) (derivation :: derivations)

  /-- A direct array cast supplies one type to every raw nested constructor.
  Empty arrays therefore need no invented inference derivation. -/
  inductive ArrayCollationValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
      CTEEnv → Scope →
      ScalarType → List Advanced.Expr → CollationDerivation → Prop where
    | targeted (elements : ArrayElementsCollationValidCore subqueries profile params env scope target es ts ds)
        (coercions : coercedCollations es ts ds
          (List.replicate es.length
            (if (scalarInputs es ts).any (fun input => input.base.any ScalarType.isArray)
             then target else constructorElement target)) = some coerced)
        (merge : CollationDerivation.mergeList coerced = some input) :
        ArrayCollationValidCore subqueries profile params env scope target es (target.collationResult input)

  inductive ArrayElementsCollationValidCore (subqueries : SubqueryJudgment) (profile : Profile) (params : ParameterEnv) :
      CTEEnv → Scope →
      ScalarType → List Advanced.Expr → List ExprType → List CollationDerivation → Prop where
    | nil : ArrayElementsCollationValidCore subqueries profile params env scope target [] [] []
    | ordinary (category : OrdinaryArrayElement expr)
        (head : ExprCollationValidCore subqueries profile params env scope expr type derivation)
        (tail : ArrayElementsCollationValidCore subqueries profile params env scope target exprs types derivations) :
        ArrayElementsCollationValidCore subqueries profile params env scope target (expr :: exprs)
          (type :: types) (derivation :: derivations)
    | nested (head : ArrayCollationValidCore subqueries profile params env scope target exprs derivation)
        (tail : ArrayElementsCollationValidCore subqueries profile params env scope target rest types derivations) :
        ArrayElementsCollationValidCore subqueries profile params env scope target (.array exprs :: rest)
          (some ⟨target, false⟩ :: types) (derivation :: derivations)
end

abbrev ExprCollationValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (expr : Advanced.Expr) (type : ExprType) (derivation : CollationDerivation)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ExprCollationValidCore subqueries profile params env scope expr type derivation

namespace ExprCollationValid
export ExprCollationValidCore (atom foldedInteger «exists» scalarQuery arrayQuery inQuery quantifiedQuery quantifiedRowQuery rowSubLink inRowQuery parameter column application independent cast collate castArray subscript rowComparison rowDistinct inList between extract defaultCall pathNamed namedCall substring searchedCase simpleCase rec)
end ExprCollationValid

abbrev ExprCollationListValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (exprs : List Advanced.Expr) (types : List ExprType) (derivations : List CollationDerivation)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ExprCollationListValidCore subqueries profile params env scope exprs types derivations

namespace ExprCollationListValid
export ExprCollationListValidCore (nil cons rec)
end ExprCollationListValid

abbrev ArrayCollationValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (target : ScalarType) (exprs : List Advanced.Expr) (derivation : CollationDerivation)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ArrayCollationValidCore subqueries profile params env scope target exprs derivation

namespace ArrayCollationValid
export ArrayCollationValidCore (targeted rec)
end ArrayCollationValid

abbrev ArrayElementsCollationValid (profile : Profile) (params : ParameterEnv) (scope : Scope) (target : ScalarType) (exprs : List Advanced.Expr) (types : List ExprType) (derivations : List CollationDerivation)
    (subqueries : SubqueryJudgment := NoSubqueries) (env : CTEEnv := []) : Prop :=
  ArrayElementsCollationValidCore subqueries profile params env scope target exprs types derivations

namespace ArrayElementsCollationValid
export ArrayElementsCollationValidCore (nil ordinary nested rec)
end ArrayElementsCollationValid


end SQLean.SelectContract
