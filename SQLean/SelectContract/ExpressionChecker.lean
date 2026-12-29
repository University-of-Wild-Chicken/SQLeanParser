import SQLean.SelectContract.Spec
import SQLean.AdvancedEquality
import SQLean.InitialCatalog.Routines

/-! Proof-producing bounded implementation of the independent SELECT rules.
Every successful branch constructs a Spec derivation. Exhausted operational
fuel is Inconclusive; missing coverage is Unsupported, never validity evidence.
-/
namespace SQLean.SelectContract
open Advanced

def invalid (code message : String) : Failure := .invalid ⟨code, message⟩
def unsupported (code message : String) : Failure := .unsupported ⟨code, message⟩
def exhausted : Failure := .inconclusive ⟨"resource_limit", "SELECT contract checking exhausted its recursion budget"⟩

private instance (profile : Profile) (items : List Advanced.SelectItem) (output : List OutputColumn) (name : Name) :
    Decidable (SameOutputExpressions profile items output name) := by
  unfold SameOutputExpressions
  split <;> infer_instance

/-- PostgreSQL warns and clamps excess SECOND precision. This profile keeps
only canonical 0..6 declarations, so that boundary is missing coverage. -/
def intervalPrecisionGap (type : DataType) : Bool :=
  match type.name.inStockCatalog.scalarBase, type.modifiers with
  | .intervalRange fields, [precision] => fields.allowsPrecision && precision > 6
  | _, _ => false

/-- Used only to distinguish an unsupported precision boundary from unrelated
invalid metadata. No certificate is ever constructed for this replacement. -/
def precisionDiagnosticType (type : DataType) : DataType :=
  if intervalPrecisionGap type then {type with modifiers := [6]} else type

def precisionDiagnosticParameters (params : ParameterEnv) : ParameterEnv :=
  params.map fun binding => {binding with type := precisionDiagnosticType binding.type}

def precisionDiagnosticCatalog (catalog : Catalog) : Catalog :=
  catalog.map fun table => {table with columns := table.columns.map fun column =>
    {column with type := precisionDiagnosticType column.type}}

def intervalPrecisionFailure : Failure :=
  unsupported "interval_precision"
    "Qualified interval precision above six requires PostgreSQL warning/clamping normalization outside this profile"

def uncontextualizedString : Advanced.Expr → Bool
  | .literal (.text _) => true
  | .collate arg _ => uncontextualizedString arg
  | _ => false

def missingSignature (hasUnknownString : Bool) (code message : String) : Failure :=
  if hasUnknownString then
    unsupported "unknown_string_context" "Contextual type resolution of an uncast string literal is outside this profile"
  else invalid code message

def operatorFailure (types : List ExprType) (hasUnknownString : Bool)
    (code message : String) : Failure :=
  if types.any (fun type => type.any (fun type => type.base.arrayOperatorGap)) then
    unsupported "array_element_operator"
      "This array element type has no certified comparison operator; PostgreSQL may defer that check until execution"
  else missingSignature hasUnknownString code message

def hasUncoveredArithmetic : ExprType → Bool
  | none => false
  | some type => match type.base with
    | .date | .time _ | .timeTZ _ | .timestamp _ | .timestampTZ _
    | .interval _ | .intervalRange .. | .jsonb => true
    | .catalogAtom atom => atom.stockInput
    | _ => false

def binaryFailure (op : BinOp) (a b : Advanced.Expr) (ta tb : ExprType) : Failure :=
  if op == .sub && ta.any (fun t => t.base == .date) &&
      tb.any (fun t => t.base.unmodified == .timeTZ []) then
    invalid "postgresql.42883" "PostgreSQL has no date minus time with time zone operator"
  else if op == .add && (scalarInput a ta).base.isNone && (scalarInput b tb).base.isNone then
    invalid "binary_signature" "Addition of two unresolved operands has no unique native operator"
  else if uncontextualizedString a || uncontextualizedString b then
    missingSignature true "" ""
  else match op with
    | .add | .sub | .mul | .div | .mod =>
        if hasUncoveredArithmetic ta || hasUncoveredArithmetic tb then
          unsupported "operator_signature" "This operator needs additional PostgreSQL overload rules"
        else invalid "operator_signature" "Binary operands have no applicable PostgreSQL scalar signature"
    | .eq | .ne | .lt | .le | .gt | .ge =>
        operatorFailure [ta, tb] false "operator_signature"
        "Binary operands have no applicable PostgreSQL scalar signature"
    | .and | .or => invalid "operator_signature" "Boolean operators require Boolean operands"

structure SubqueryCertificate (subqueries : SubqueryJudgment) (env : CTEEnv) (query : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  valid : subqueries env query output uses

abbrev SubqueryChecker (subqueries : SubqueryJudgment) (env : CTEEnv) :=
  (query : Advanced.Query) → Except Failure (SubqueryCertificate subqueries (CTEEnv.nested env) query)

def noSubqueryChecker : SubqueryChecker NoSubqueries env := fun _ =>
  .error (unsupported "subquery" "This entry point has no certified query context")

structure ExprLabelCertificate (subqueries : SubqueryJudgment) (env : CTEEnv) (expr : Advanced.Expr) where
  label : Nat × Name
  valid : ExprLabelValidCore subqueries env expr label

def checkExprLabel (subqueries : SubqueryJudgment) (env : CTEEnv)
    (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (expr : Advanced.Expr) :
    Except Failure (ExprLabelCertificate subqueries env expr) :=
  match fuel with
  | 0 => .error exhausted
  | fuel + 1 =>
    if closed : labelNeedsSubquery expr = false then
      .ok ⟨outputLabel expr, .ordinary closed⟩
    else match expr with
    | .scalarQuery child => do
      let checked ← checkSubquery child
      match width : checked.output with
      | [column] => .ok ⟨(2, column.name), .scalarQuery (width ▸ checked.valid)⟩
      | _ => .error (invalid "scalar_subquery_arity" "A scalar subquery must expose exactly one column")
    | .cast arg target => do
      let child ← checkExprLabel subqueries env checkSubquery fuel arg
      .ok ⟨if child.label.1 ≤ 1 then (1, typeNameLabel target.name) else child.label, .cast child.valid⟩
    | .subscript arg _indices => do
      let child ← checkExprLabel subqueries env checkSubquery fuel arg
      .ok ⟨child.label, .subscript child.valid⟩
    | .collate arg _name => do
      let child ← checkExprLabel subqueries env checkSubquery fuel arg
      .ok ⟨child.label, .collate child.valid⟩
    | .caseExpr _operand _branches (some arg) => do
      let child ← checkExprLabel subqueries env checkSubquery fuel arg
      .ok ⟨if child.label.1 ≤ 1 then (1, "case") else child.label, .caseExpr child.valid⟩
    | _ => .error (unsupported "subquery_label" "The subquery-dependent output label has no independent derivation")

structure ExprCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope) (expr : Advanced.Expr) where
  type : ExprType
  uses : List Parameter
  valid : ExprValidCore subqueries params env scope expr type uses

structure ExprListCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope) (exprs : List Advanced.Expr) where
  types : List ExprType
  uses : List Parameter
  valid : ExprListValidCore subqueries params env scope exprs types uses

structure OptionalExprCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope) (expr : Option Advanced.Expr) where
  type : ExprType
  uses : List Parameter
  valid : OptionalExprValidCore subqueries params env scope expr type uses

structure BranchesCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope)
    (branches : List (Advanced.Expr × Advanced.Expr)) where
  conditions : List ExprType
  results : List ExprType
  uses : List Parameter
  valid : BranchesValidCore subqueries params env scope branches conditions results uses

structure ArrayCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope)
    (target : ScalarType) (exprs : List Advanced.Expr) where
  uses : List Parameter
  valid : ArrayValidCore subqueries params env scope target exprs uses

structure ArrayElementsCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope)
    (target : ScalarType) (exprs : List Advanced.Expr) where
  types : List ExprType
  uses : List Parameter
  valid : ArrayElementsValidCore subqueries params env scope target exprs types uses

structure SubscriptsCertificateCore (subqueries : SubqueryJudgment) (env : CTEEnv) (params : ParameterEnv) (scope : Scope)
    (indices : List Advanced.Subscript) where
  uses : List Parameter
  valid : SubscriptsValidCore subqueries params env scope indices uses

/-- Namespace errors precede column lookup. Missing legacy schema provenance
and PostgreSQL's whole-row function notation remain explicit coverage gaps. -/
def checkNamespace (scope : Scope) (qualifier : Option Name)
    (schema : Option Name) : Except Failure Unit :=
  if schema == some "pg_temp" then
    .error (unsupported "namespace_alias" "The pg_temp schema alias requires explicit schema-alias resolution")
  else
  match qualifier, schema with
  | none, none => .ok ()
  | none, some _ => .error (invalid "qualified_reference_shape" "A schema-qualified column or star requires a relation name")
  | some qualifier, schema =>
    match scope.matchingRelations qualifier schema with
    | [_] => .ok ()
    | [] =>
      if schema.isSome && scope.relations.any (fun relation => !relation.aliased &&
          relation.origin.base?.any (fun origin => origin.schema.isNone && origin.name == qualifier)) then
        .error (unsupported "relation_schema_metadata" "The legacy relation binding has no schema provenance")
      else .error (invalid "relation_reference" "No visible relation has this qualified name")
    | _ => .error (invalid "ambiguous_relation_reference" "The relation qualifier identifies multiple visible namespaces")

def pgDiagnostic (_witness : PgFormRefuted subqueries params env scope form es code) : Failure :=
  invalid ("postgresql." ++ code) "PostgreSQL rejects the signature, operand type or literal input for this expression"

def checkSubstringArguments (form : Advanced.SubstringForm) (args : List ScalarInput) :
    Except Failure {callInputs // SubstringArguments form args callInputs} :=
  match form, args with
  | .from, [subject, start] => .ok ⟨[subject, start], .from⟩
  | .fromFor, [subject, start, length] => .ok ⟨[subject, start, length], .fromFor⟩
  | .forFrom, [subject, length, start] => .ok ⟨[subject, start, length], .forFrom⟩
  | .similar, [subject, pattern, escape] => .ok ⟨[subject, pattern, escape], .similar⟩
  | .forOnly, [subject, .unknown nullable] =>
      .ok ⟨[subject, .known ⟨.int32, false⟩, .known ⟨.int32, nullable⟩], .forOnly (.unknown nullable)⟩
  | .forOnly, [subject, .known input] =>
      if allowed : explicitCastAllowed input.base .int32 = true then
        match result : castSignature (some input) .int32 with
        | some target => .ok ⟨[subject, .known ⟨.int32, false⟩, .known target],
            .forOnly (.known allowed result)⟩
        | none => .error (invalid "substring_length_cast" "SUBSTRING FOR-only requires an explicit INT32 cast")
      else .error (invalid "substring_length_cast" "SUBSTRING FOR-only length has no explicit INT32 cast")
  | _, _ => .error (invalid "substring_arity" "SUBSTRING special syntax has the wrong number of arguments")

def findArgumentIndex (parameters : List Name) (name : Name) :
    Option {index : Nat // parameters[index]? = some name} :=
  match parameters with
  | [] => none
  | parameter :: parameters =>
      if identity : parameter = name then some ⟨0, by simp [identity]⟩
      else match findArgumentIndex parameters name with
      | none => none
      | some found => some ⟨found.val + 1, by simpa using found.property⟩

def checkArgumentAssignments (parameters : List Name) (next : Nat) (namedSeen : Bool)
    (names : List (Option Name)) (inputs : List ScalarInput) :
    Except Failure {assignments // ArgumentAssignments parameters next namedSeen names inputs assignments} :=
  match names, inputs with
  | [], [] => .ok ⟨[], .nil⟩
  | none :: names, input :: inputs => do
      if order : namedSeen = false then
        if range : next < parameters.length then
          let tail ← checkArgumentAssignments parameters (next + 1) false names inputs
          .ok ⟨(next, input) :: tail.val, by subst namedSeen; exact .positional range tail.property⟩
        else .error (invalid "function_arity" "Too many positional arguments for the declared function")
      else .error (invalid "named_argument_order" "Positional arguments cannot follow named arguments")
  | some name :: names, input :: inputs => do
      match findArgumentIndex parameters name with
      | none => .error (invalid "named_argument_name" "No declared function parameter has this exact name")
      | some index =>
          let tail ← checkArgumentAssignments parameters next true names inputs
          .ok ⟨(index.val, input) :: tail.val, .named index.property tail.property⟩
  | _, _ => .error (invalid "named_argument_shape" "Argument metadata and lexical inputs have different lengths")

def checkArgumentSlots (assignments : List (Nat × ScalarInput)) (next : Nat)
    (parameters : List FunctionParameter) :
    Except Failure {inputs // ArgumentSlots assignments next parameters inputs} :=
  match parameters with
  | [] => .ok ⟨[], .nil⟩
  | parameter :: parameters => do
      let tail ← checkArgumentSlots assignments (next + 1) parameters
      match found : assignments.find? (fun entry => entry.1 == next) with
      | some (index, input) =>
          if identity : index = next then
            .ok ⟨input :: tail.val, .cons (.supplied (by simpa [identity] using found)) tail.property⟩
          else .error (invalid "argument_slot" "Argument assignment has an inconsistent slot index")
      | none => match defaultValue : parameter.defaultValue with
          | none => .error (invalid "missing_argument" "A required function argument is absent")
          | some value =>
              .ok ⟨value.input :: tail.val, .cons (.defaulted found defaultValue) tail.property⟩

/-- Successful binding exposes independent evidence, not a bare acceptance bit. -/
def checkArguments (parameters : List FunctionParameter)
    (names : List (Option Name)) (inputs : List ScalarInput) :
    Except Failure {callInputs // ArgumentsBound parameters names inputs callInputs} := do
  let assignments ← checkArgumentAssignments (parameters.map FunctionParameter.name) 0 false names inputs
  if unique : (assignments.val.map Prod.fst).Nodup then
    let slots ← checkArgumentSlots assignments.val 0 parameters
    pure ⟨slots.val, .intro assignments.property unique slots.property⟩
  else .error (invalid "duplicate_argument" "A function parameter is supplied more than once")

def checkLiteralInputs (inputs : LiteralInput.Outcome) :
    Except Failure {_u : Unit // inputs = .accepted} :=
  match inputs with
  | .accepted => .ok ⟨(),rfl⟩
  | .refused "42804" => .error (invalid "postgresql.42804"
      "The operand does not have the required input type")
  | .refused code => .error (invalid ("postgresql." ++ code)
      "The unknown string cannot be converted to the selected input type")
  | .outside => .error (unsupported "literal_input"
      "The selected contextual type requires additional input rules")

/-- Missing collations can fail before conversion. Only report the input
error directly when every wrapper names a built-in collation. -/
private def builtinCollationsOnly : Advanced.Expr → Bool
  | .collate child path =>
    ([["C"],["POSIX"],["default"],["pg_catalog","C"],["pg_catalog","POSIX"],["pg_catalog","default"]].contains path) &&
      builtinCollationsOnly child
  | _ => true

mutual
  def checkExprCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope) (expr : Advanced.Expr) :
      Except Failure (ExprCertificateCore subqueries env params scope expr) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => match expr with
      | .literal (.int n) =>
          if range : n ≤ 2147483647 then
            .ok ⟨some ⟨.int32, false⟩, [], .int range⟩
          else if bigRange : n ≤ 9223372036854775807 then
            .ok ⟨some ⟨.int64, false⟩, [], .bigInt (by omega) bigRange⟩
          else .ok ⟨some ⟨.numeric [], false⟩, [], .numericInt (by omega)⟩
      | .literal (.text _) => .ok ⟨some ⟨.text, false⟩, [], .text⟩
      | .literal (.bool _) => .ok ⟨some ⟨.bool, false⟩, [], .bool⟩
      | .setToDefault => .error (invalid "postgresql.42601" "DEFAULT is not allowed in this expression")
      | .null => .ok ⟨none, [], .null⟩
      | .fieldSelect (.row fields) name => do
          let args ← checkExprListCore subqueries env checkSubquery fuel params scope fields
          if width : fields.length ≤ 1664 then
            match field : constructorField name (scalarInputs fields args.types) with
            | some t => .ok ⟨some t,args.uses,.constructorProjection args.valid width field⟩
            | none =>
              -- Function notation is also legal for a composite argument.
              -- A missing fN is not a rejection when a function can bind.
              if fields.zipIdx.any (fun item => name == "f" ++ toString (item.2+1)) ||
                  name.utf8ByteSize > 63 || (name != "text" && InitialCatalog.routineNames.contains name) then
                .error (unsupported "composite_field" "This projection requires a field descriptor or function resolution")
              else .error (invalid "postgresql.42703" "No such constructor field or applicable stock function")
          else .error (invalid "postgresql.54011" "ROW cannot have more than 1664 entries")
      | .fieldSelect .. => .error (unsupported "composite_field" "Field selection requires a registered composite type")
      | .rowNumber _ => .error (unsupported "window_context" "This expression requires a window projection contract")
      | .contextValue value => .ok ⟨some (contextValueType value), [], .contextValue⟩
      | .decimal lexeme =>
          if lexical : decimalLexeme lexeme = true then
            if fits : LiteralInput.numericFits lexeme = true then
              .ok ⟨some ⟨.numeric [], false⟩, [], .decimal lexical fits⟩
            else .error (invalid "postgresql.22003" "Decimal literal exceeds PostgreSQL numeric storage limits")
          else .error (invalid "decimal_literal" "Malformed decimal/exponent lexeme in the AST")
      | .parameter parameter => do
          -- A missing positive binding can still be inferred by PREPARE.
          -- No list of SQL parameter types can supply the zero slot.
          if let .numbered 0 := parameter then
            throw (invalid "postgresql.42P02" "There is no parameter $0")
          match found : params.filter (fun binding => binding.index == parameterIndex parameter) with
          | [binding] =>
              have member : binding ∈ params.filter (fun b => b.index == parameterIndex parameter) := by
                rw [found]; simp
              have facts := List.mem_filter.mp member
              match supported : concreteType binding.type with
              | none => .error (unsupported "parameter_type" "Parameter type is outside the concrete PostgreSQL scalar profile")
              | some base => .ok ⟨some ⟨base.unmodified, binding.nullable⟩, [parameter],
                  .parameter facts.1 (by simpa using facts.2) supported⟩
          | _ => .error (invalid "parameter_binding" "Parameter must resolve to exactly one declared binding")
      | .column qualifier name schema => do
          checkNamespace scope qualifier schema
          if qualifier.isNone &&
              ["ctid", "tableoid", "xmin", "xmax", "cmin", "cmax"].contains name &&
              scope.relations.any (fun relation => relation.origin.isBase &&
                !relation.columns.any (fun column => column.name == name)) then
            throw (unsupported "system_column"
              "Implicit PostgreSQL system columns may participate in unqualified name resolution")
          match found : (scope.columns qualifier schema).filter (fun (col : OutputColumn) => col.name == name) with
          | [column] => .ok ⟨some column.type, [], .column found⟩
          | [] =>
              if qualifier.isSome then .error (unsupported "whole_row_function"
                "A missing qualified scalar column may denote PostgreSQL function-on-row notation")
              else match scope.matchingRelations name with
                | [_] =>
                  match binding : anonymousWholeRow scope qualifier name schema with
                  | some t => .ok ⟨some t,[],.wholeRow binding⟩
                  | none => .error (unsupported "whole_row_reference"
                    "This whole-row reference requires a named or function result descriptor")
                | [] => .error (invalid "column_binding" s!"Column '{name}' has no visible binding")
                | _ => .error (invalid "ambiguous_relation_reference"
                    "A whole-row reference identifies multiple visible relation namespaces")
          | _ => .error (invalid (if scope.relations.any (fun r => match r.origin with | .traversalCTE _ => true | _ => false) then "postgresql.42702" else "column_binding") s!"Column '{name}' must resolve to exactly one visible binding")
      | .binary op (.row left) (.row right) =>
          match op with
          | .eq => checkRowComparisonCore subqueries env checkSubquery fuel params scope .eq left right
          | .ne => checkRowComparisonCore subqueries env checkSubquery fuel params scope .ne left right
          | .lt => checkRowComparisonCore subqueries env checkSubquery fuel params scope .lt left right
          | .le => checkRowComparisonCore subqueries env checkSubquery fuel params scope .le left right
          | .gt => checkRowComparisonCore subqueries env checkSubquery fuel params scope .gt left right
          | .ge => checkRowComparisonCore subqueries env checkSubquery fuel params scope .ge left right
          | _ => .error (invalid "row_operator"
              "Constructor-pair rows require one of the six comparison operators")
      | .binary op (.row fields) (.scalarQuery child) => do
          let left ← checkExprListCore subqueries env checkSubquery fuel params scope fields
          let checked ← checkSubquery child
          let some comparison := rowComparisonOperator op | throw (unsupported "row_sublink" "Expected a comparison operator")
          if operation : rowComparisonOperator op = some comparison then
            if arity : fields.length = checked.output.length then
              if nonempty : fields ≠ [] then
                match signature : quantifiedRowSignature comparison (scalarInputs fields left.types)
                    (checked.output.map (fun column => ScalarInput.known column.type)) with
                | some selected =>
                  let literals ← checkLiteralInputs (rowLiteralInputs selected (fields.map functionStringLiteral) (fields.map fun _ => none))
                  .ok ⟨some ⟨.bool, true⟩, left.uses ++ checked.uses,
                    .rowSubLink operation left.valid checked.valid nonempty arity signature literals.property⟩
                | none =>
                  let types := left.types ++ checked.output.map (fun column => some column.type)
                  let closed := types.all (fun t => t.any (fun value =>
                    [ScalarType.smallInt,.int32,.int64,.bool,.text,.json,.catalogAtom .anonymousRecord].contains value.base))
                  if closed && !fields.any uncontextualizedString then
                    .error (invalid "postgresql.42883" "No comparison operator for corresponding row and subquery fields")
                  else .error (unsupported "row_sublink" "Row comparison requires a wider operator catalog")
              else .error (invalid "postgresql.0A000" "Cannot compare zero-length rows")
            else .error (invalid "postgresql.42601" "Expected one subquery output per left row field")
          else .error (unsupported "row_sublink" "Expected a comparison operator")
      | .binary op a b => do
          let left ← checkExprCore subqueries env checkSubquery fuel params scope a
          if logical : op = .and ∨ op = .or then
            let first ← checkLiteralInputs (booleanOperand (functionStringLiteral a) left.type)
            let right ← checkExprCore subqueries env checkSubquery fuel params scope b
            let second ← checkLiteralInputs (booleanOperand (functionStringLiteral b) right.type)
            return ⟨some ⟨.bool, left.type.nullable || right.type.nullable⟩, left.uses ++ right.uses,
              .logical logical left.valid right.valid first.property second.property⟩
          let right ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : binarySignature op left.type right.type with
          | none =>
            match input : literalComparisonInput op (pgStringLiteral a) (pgStringLiteral b) left.type right.type with
            | .accepted => .ok ⟨some ⟨.bool, left.type.nullable || right.type.nullable⟩,
                left.uses ++ right.uses, .literalComparison left.valid right.valid input⟩
            | .refused code => .error (invalid ("postgresql." ++ code)
                "The comparison literal is invalid for the other operand's type")
            | .outside =>
              match range : literalArithmeticSignature op (pgStringLiteral a) (pgStringLiteral b) left.type right.type with
              | some base => .ok ⟨some ⟨base, left.type.nullable || right.type.nullable⟩,
                  left.uses ++ right.uses, .literalArithmetic left.valid right.valid range⟩
              | none =>
                match arithmeticInput op (pgStringLiteral a) (pgStringLiteral b) left.type right.type with
                | some (_, .refused state) => .error (invalid ("postgresql." ++ state)
                    "The arithmetic literal is invalid for the known operand type")
                | _ => .error (binaryFailure op a b left.type right.type)
          | some type =>
            if ordinary : (rowConstructor a && rowComparisonRight b) = false then
              .ok ⟨type, left.uses ++ right.uses, .binary left.valid right.valid ordinary signature⟩
            else .error (unsupported "row_operator" "Constructor pairs need per-field operator selection")
      | .distinctFrom (.row args) .null negated => do
          let typed ← checkExprListCore subqueries env checkSubquery fuel params scope args
          .ok ⟨some ⟨.bool, false⟩, typed.uses, .distinctRowNullRight (negated := negated) typed.valid⟩
      | .distinctFrom .null (.row args) negated => do
          let typed ← checkExprListCore subqueries env checkSubquery fuel params scope args
          .ok ⟨some ⟨.bool, false⟩, typed.uses, .distinctRowNullLeft (negated := negated) typed.valid⟩
      | .distinctFrom .null arg negated => do
          let typed ← checkExprCore subqueries env checkSubquery fuel params scope arg
          .ok ⟨some ⟨.bool, false⟩, typed.uses, .distinctNullLeft (negated := negated) typed.valid⟩
      | .distinctFrom arg .null negated => do
          let typed ← checkExprCore subqueries env checkSubquery fuel params scope arg
          .ok ⟨some ⟨.bool, false⟩, typed.uses, .distinctNullRight (negated := negated) typed.valid⟩
      | .distinctFrom (.row left) (.row right) negated => do
          if left.length != right.length then
            .error (invalid "distinct_row_arity" "DISTINCT row constructors require equal field counts")
          else
            let leftTyped ← checkExprListCore subqueries env checkSubquery fuel params scope left
            let rightTyped ← checkExprListCore subqueries env checkSubquery fuel params scope right
            let leftInputs := scalarInputs left leftTyped.types
            let rightInputs := scalarInputs right rightTyped.types
            match signature : rowDistinctSignature leftInputs rightInputs with
            | some selected => do
              let literals ← checkLiteralInputs (rowLiteralInputs selected (left.map functionStringLiteral) (right.map functionStringLiteral))
              .ok ⟨some ⟨.bool, false⟩, leftTyped.uses ++ rightTyped.uses,
                .distinctRows (negated := negated) leftTyped.valid rightTyped.valid signature literals.property⟩
            | none => .error (if (leftInputs.zip rightInputs).any
                  (fun pair => arrayPredicateMissingEquality pair.1 pair.2) then
                unsupported "array_element_operator"
                  "Array field equality requires a certified element operator"
              else invalid "distinct_signature" "Row fields have no admitted exact Boolean equality operator")
      | .distinctFrom left right negated => do
          if ordinaryLeft : OrdinaryDistinctOperand left then
            if ordinaryRight : OrdinaryDistinctOperand right then
              let leftTyped ← checkExprCore subqueries env checkSubquery fuel params scope left
              let rightTyped ← checkExprCore subqueries env checkSubquery fuel params scope right
              if identityRowCast left && identityRowCast right then
                throw (unsupported "distinct_composite" "Identity casts can retain two direct row constructors")
              match signature : distinctScalarOperator left right (distinctSignature
                  (scalarInput left leftTyped.type) (scalarInput right rightTyped.type)) with
              | some selected => do
                  let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false
                    (functionStringLiteral left) (functionStringLiteral right))
                  .ok ⟨some ⟨.bool, false⟩, leftTyped.uses ++ rightTyped.uses,
                    .distinctScalar (negated := negated) leftTyped.valid rightTyped.valid ordinaryLeft ordinaryRight signature literals.property⟩
              | none => .error (if arrayPredicateMissingEquality
                    (scalarInput left leftTyped.type) (scalarInput right rightTyped.type) then
                  unsupported "array_element_operator"
                    "Array equality requires a certified element operator"
                else invalid "distinct_signature" "Operands have no admitted exact Boolean equality operator")
            else .error (unsupported "distinct_composite"
              "Composite values outside direct flat-row pairs require a separate record type contract")
          else .error (unsupported "distinct_composite"
            "Composite values outside direct flat-row pairs require a separate record type contract")
      | .concat a b => do
          let left ← checkExprCore subqueries env checkSubquery fuel params scope a
          let right ← checkExprCore subqueries env checkSubquery fuel params scope b
          if deferredConcat (scalarInput a left.type) || deferredConcat (scalarInput b right.type) then
            throw (unsupported "catalog_concatenation" "This catalog type needs the full PostgreSQL operator lookup")
          match signature : concatSignature (scalarInput a left.type) (scalarInput b right.type) with
          | some selected => do
            let inputs ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b))
            .ok ⟨some ⟨selected.output,
                (scalarInput a left.type).nullable || (scalarInput b right.type).nullable⟩,
              left.uses ++ right.uses, .concat left.valid right.valid signature inputs.property⟩
          | none =>
              match arraySignature :
                  arrayConcatSignature (scalarInput a left.type) (scalarInput b right.type) with
              | some selected => do
                  let inputs ← checkLiteralInputs (commonLiteralInputs selected.output [pgStringLiteral a, pgStringLiteral b])
                  .ok ⟨some ⟨selected.output,
                    selected.operator.nullable (scalarInput a left.type).nullable
                      (scalarInput b right.type).nullable⟩, left.uses ++ right.uses,
                  .arrayConcat left.valid right.valid arraySignature inputs.property⟩
              | none => .error (invalid "concatenation_signature"
                  "No admitted PostgreSQL scalar or compatible-array concatenation operator accepts these input types")
      | .unary .not (.literal (.text raw)) =>
          if accepted : LiteralInput.boolean raw = true then .ok ⟨_, [], .notLiteral accepted⟩
          else .error (invalid "postgresql.22P02" "Invalid input syntax for type boolean")
      | .unary op a => do
          match folded : rawIntegerValue (.unary op a) with
          | some value => .ok ⟨some ⟨foldedIntegerType value, false⟩, [], .foldedInteger folded⟩
          | none =>
            if ordinary : OrdinaryUnary op a then
              let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
              match signature : unarySignature op arg.type with
              | none => .error (missingSignature (uncontextualizedString a)
                  "operator_signature" "Unary overload resolution is outside the explicit profile signatures")
              | some type => .ok ⟨type, arg.uses, .unary arg.valid signature ordinary⟩
            else .error (unsupported "signed_integer_boundary" "Raw signed integer syntax requires literal folding")
      | .isNull (.row args) negated => do
          let typed ← checkExprListCore subqueries env checkSubquery fuel params scope args
          .ok ⟨some ⟨.bool, false⟩, typed.uses, .isNullRow (negated := negated) typed.valid⟩
      | .isNull a negated => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          .ok ⟨some ⟨.bool, false⟩, arg.uses, .isNull (negated := negated) arg.valid⟩
      | .pattern a b false => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          let pattern ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : patternSignature arg.type pattern.type with
          | none => .error (missingSignature (uncontextualizedString a || uncontextualizedString b)
              "pattern_signature" "LIKE requires compatible string or BYTEA operands")
          | some type => .ok ⟨type, arg.uses ++ pattern.uses, .pattern arg.valid pattern.valid signature⟩
      | .pattern a b true => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          let pattern ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : stringMatchSignature (scalarInput a arg.type) (scalarInput b pattern.type) with
          | none => .error (invalid "ilike_signature" "ILIKE requires string or contextually typed unknown operands")
          | some _selected => .ok ⟨some ⟨.bool,
                (scalarInput a arg.type).nullable || (scalarInput b pattern.type).nullable⟩,
              arg.uses ++ pattern.uses, .ilike arg.valid pattern.valid signature⟩
      | .regex a b insensitive negated => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          let pattern ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : stringMatchSignature (scalarInput a arg.type) (scalarInput b pattern.type) with
          | none => .error (invalid "regex_signature" "Regex matching requires string or contextually typed unknown operands")
          | some _selected => .ok ⟨some ⟨.bool,
                (scalarInput a arg.type).nullable || (scalarInput b pattern.type).nullable⟩,
              arg.uses ++ pattern.uses,
              .regex (insensitive := insensitive) (negated := negated) arg.valid pattern.valid signature⟩
      | .extract field a => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          match signature : extractSignature (scalarInput a arg.type) with
          | none => .error (invalid "extract_signature"
              "EXTRACT requires an unambiguous DATE, TIME, TIMETZ, TIMESTAMP, TIMESTAMPTZ or INTERVAL input")
          | some selected => .ok ⟨some ⟨selected.output, extractNullable (scalarInput a arg.type)⟩,
              arg.uses, .extract (field := field) arg.valid signature⟩
      | .jsonAccess op a b => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          let key ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : jsonAccessSignature op (scalarInput a arg.type) (scalarInput b key.type) with
          | none => .error (invalid "json_extraction_signature"
              "JSON extraction requires an unambiguous JSON/JSONB input and a compatible INTEGER/TEXT key or TEXT[] path")
          | some selected => do
            let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b))
            .ok ⟨some ⟨selected.output, true⟩, arg.uses ++ key.uses,
              .jsonAccess arg.valid key.valid signature literals.property⟩
      | .jsonExistence op a b => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          let keys ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : jsonExistenceSignature op (scalarInput a arg.type) (scalarInput b keys.type) with
          | none => .error (invalid "json_existence_signature"
              "JSONB existence requires JSONB and a TEXT key or TEXT[] keys; two unknown operands are ambiguous for ?|")
          | some selected => do
            let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b))
            .ok ⟨some ⟨selected.output,
                (scalarInput a arg.type).nullable || (scalarInput b keys.type).nullable⟩,
                arg.uses ++ keys.uses, .jsonExistence arg.valid keys.valid signature literals.property⟩
      | .containment a b containedBy => do
          let left ← checkExprCore subqueries env checkSubquery fuel params scope a
          let right ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : jsonContainmentSignature (scalarInput a left.type) (scalarInput b right.type) with
          | some selected => do
            let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b))
            .ok ⟨some ⟨.bool,
                (scalarInput a left.type).nullable || (scalarInput b right.type).nullable⟩,
              left.uses ++ right.uses,
              .containment (containedBy := containedBy) left.valid right.valid signature literals.property⟩
          | none =>
              match arraySignature :
                  collectionPredicateSignature (some containedBy) (scalarInput a left.type) (scalarInput b right.type) with
              | some selected => do
                let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b))
                .ok ⟨some ⟨.bool,
                    (scalarInput a left.type).nullable || (scalarInput b right.type).nullable⟩,
                  left.uses ++ right.uses,
                  .arrayContainment (containedBy := containedBy) left.valid right.valid arraySignature literals.property⟩
              | none => .error (if arrayPredicateMissingEquality
                    (scalarInput a left.type) (scalarInput b right.type) then
                  unsupported "array_element_equality"
                    "The generic array predicate lacks an admitted element equality implementation"
                else invalid "json_containment_signature"
                  "Containment requires compatible JSONB operands or matching concrete array element types")
      | .overlap a b => do
          let left ← checkExprCore subqueries env checkSubquery fuel params scope a
          let right ← checkExprCore subqueries env checkSubquery fuel params scope b
          match signature : collectionPredicateSignature none (scalarInput a left.type) (scalarInput b right.type) with
          | some selected => do
            let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (pgStringLiteral a) (pgStringLiteral b))
            .ok ⟨some ⟨selected.output,
                (scalarInput a left.type).nullable || (scalarInput b right.type).nullable⟩,
              left.uses ++ right.uses, .overlap left.valid right.valid signature literals.property⟩
          | none => .error (if arrayPredicateMissingEquality
                (scalarInput a left.type) (scalarInput b right.type) then
              unsupported "array_element_equality"
                "The generic array predicate lacks an admitted element equality implementation"
            else invalid "array_overlap_signature"
              "Array overlap requires matching concrete array element types and a known array context")
      | .collate a name => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          .ok ⟨arg.type, arg.uses, .collate arg.valid⟩
      | .cast a target => do
          if intervalPrecisionGap target then throw intervalPrecisionFailure
          if recordTarget target && !target.modifiers.isEmpty then
            throw (invalid "postgresql.42601" "RECORD has no type modifier")
          if declaration : DataTypeWellFormed target then
            match supported : transientType target with
            | none =>
                if stock : isRegclassTarget target = true then
                  let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
                  if typed : (scalarInput a arg.type).base = some .text then
                    .ok ⟨castSignature arg.type (.catalogAtom .regclass), arg.uses,
                      .regclassCast arg.valid typed declaration stock⟩
                  else .error (unsupported "cast_type" "This regclass input requires nominal catalog resolution")
                else .error (unsupported "cast_type" "Cast target is outside the concrete PostgreSQL scalar profile")
            | some base =>
                if ordinary : OrdinaryCast a target then
                  let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
                  if allowed : expressionCastAllowed arg.type (scalarInput a arg.type) base = true then
                    .ok ⟨castSignature arg.type base, arg.uses,
                      .cast arg.valid supported declaration allowed ordinary⟩
                  else if base.arrayElement == .catalogAtom .anonymousRecord then
                    if scalarInput a arg.type == .unknown false then
                      if base.isArray then .error (unsupported "record_array_input"
                        "An unknown array literal needs its own record element parser")
                      else .error (invalid "postgresql.0A000" "Input of anonymous composite types is not implemented")
                    else .error (invalid "postgresql.42846" "The expression cannot be cast to this record type")
                  else .error (invalid "cast_signature" "PostgreSQL has no explicit cast between these concrete scalar types")
                else match shape : a with
                  | .collate child _ =>
                    match collatedCastInput child target with
                    | .refused code =>
                      if builtinCollationsOnly a then
                        .error (invalid ("postgresql." ++ code) "PostgreSQL rejects this literal during input conversion")
                      else .error (unsupported "literal_input" "Resolve the collation before converting this literal")
                    | _ => .error (unsupported "literal_input" "The collated literal requires additional input rules")
                  | .array elements =>
                    let args ← checkArrayCore subqueries env checkSubquery fuel params scope base elements
                    .ok ⟨some ⟨base, false⟩, args.uses,
                      by simpa only [shape] using ExprValid.castArray args.valid supported declaration⟩
                  | .literal (.text s) => .error (if (match base with | .catalogAtom a => a.geometry | _ => false) then
                      unsupported "geometric_input" "The supplied geometric literal needs its native type input grammar"
                    else if base == .catalogAtom .tid then
                      unsupported "tid_input" "This spelling requires additional PostgreSQL tuple identifier input rules"
                    else if target.name.scalarBase == .named (some "pg_catalog") "xml" then
                      unsupported "xml_input" "XML content requires a checked XML input"
                    else if base.arrayElement.isBitString then
                      if target.name.isArray then unsupported "bit_array_input" "Array text requires the PostgreSQL array input parser"
                      else invalid "postgresql.22P02" "Invalid bit string input"
                    else match LiteralInput.classify base s with
                      | .refused code => invalid ("postgresql." ++ code) "PostgreSQL rejects this literal during input conversion"
                      | _ => unsupported "literal_input" "This spelling requires additional PostgreSQL type input rules")
                  | _ => .error (invalid "cast_category" "Unclassified contextual cast")
          else .error (invalid "type_declaration" "Cast target has invalid type modifiers")
      | .array elements => do
          let args ← checkExprListCore subqueries env checkSubquery fuel params scope elements
          match signature : arraySignature (scalarInputs elements args.types) with
          | none => .error (invalid "array_constructor_type"
              "An inferred array requires nonempty elements with a common implicit type; empty arrays require a direct array cast")
          | some result => do
              let inputs ← checkLiteralInputs (arrayLiteralInputs result.base (scalarInputs elements args.types) (elements.map pgStringLiteral))
              .ok ⟨some result, args.uses, .array args.valid signature inputs.property⟩
      | .row fields => do
          let args ← checkExprListCore subqueries env checkSubquery fuel params scope fields
          if width : fields.length ≤ 1664 then
            .ok ⟨some ⟨.catalogAtom .anonymousRecord,false⟩,args.uses,.constructedRow args.valid width⟩
          else .error (invalid "postgresql.54011" "ROW cannot have more than 1664 entries")
      | .pgScalar form es => do
          let typed ← checkExprListCore subqueries env checkSubquery fuel params scope es
          match selected : pgFormSelection form (scalarInputs es typed.types) (es.map pgStringLiteral) (es.map pgColumnName) with
          | .ok result => .ok ⟨some result.result,typed.uses,.pgScalar typed.valid selected⟩
          | .error reason =>
            match status : reason.sqlstate with
            | some code => .error (pgDiagnostic (PgFormRefuted.mk ⟨_,_,_,typed.valid,selected,status⟩))
            | none => .error (unsupported "pg_scalar_operands" "Additional PostgreSQL type or literal conversion evidence is required")
      | .substring form args => do
          if args.length != form.arity then
            throw (invalid "substring_arity" "SUBSTRING special syntax has the wrong number of arguments")
          let argsTyped ← checkExprListCore subqueries env checkSubquery fuel params scope args
          let arguments ← checkSubstringArguments form (scalarInputs args argsTyped.types)
          match signature : resolveOverload substringCatalog arguments.val with
          | none => .error (invalid "substring_signature"
              "SUBSTRING has no unique applicable TEXT/BYTEA/BIT positional or TEXT regex overload")
          | some selected => do
              let literals ← checkLiteralInputs (substringLiteralInputs form selected.inputs (args.map pgStringLiteral))
              .ok ⟨some ⟨selected.output, substringNullable selected arguments.val⟩,
                argsTyped.uses, .substring argsTyped.valid arguments.property signature literals.property⟩
      | .call name args => do
          let argsTyped ← checkExprListCore subqueries env checkSubquery fuel params scope args
          if callee : builtinName name = some "make_interval" then
            let binding ← checkArguments makeIntervalParameters (args.map fun _ => none)
              (scalarInputs args argsTyped.types)
            match signature : makeIntervalSignature binding.val with
            | none => .error (invalid "function_signature"
                "make_interval arguments require implicit coercion to six INTEGER fields and DOUBLE PRECISION seconds")
            | some result => do
                let literals ← checkLiteralInputs (intervalLiteralInputs (args.map fun _ => none) (args.map pgStringLiteral))
                .ok ⟨some result, argsTyped.uses,
                  .defaultCall argsTyped.valid callee binding.property signature literals.property⟩
          else
            match signature : callSignature name (scalarInputs args argsTyped.types) with
            | none => .error (if builtinName name == some "ts_headline" &&
                (scalarInputs args argsTyped.types matches [.unknown _, .unknown _, .unknown _]) then
                invalid "postgresql.42725" "Three unknown arguments do not disambiguate the text search configuration and options overloads"
              else if let some state := (builtinName name).bind (fun fn =>
                  populateRecordError? fn (scalarInputs args argsTyped.types) (args.map functionStringLiteral)) then
                invalid ("postgresql." ++ state) "Invalid JSON record argument or literal input"
              else if let some (code,message) := stockCallFailure? name (scalarInputs args argsTyped.types) then
                invalid ("postgresql." ++ code) message
              else if builtinName name == some "width_bucket" &&
                  (argsTyped.types matches [some ⟨.text,_⟩,some ⟨.array .int32,_⟩]) then
                invalid "postgresql.42883" "Text and integer thresholds have no common compatible element type"
              else if builtinName name == some "text" && (args matches [.row _]) then
                invalid "postgresql.42883" "Function-call notation does not apply a record-to-string I/O cast"
              else if (builtinName name).any functionNames.contains then
                invalid "function_signature" "Built-in function has no unique applicable overload for these arguments"
              else if knownFunction name then unsupported "function_signature"
                "These arguments require inference outside the exact built-in signature profile"
              else unsupported "function_signature"
                "User-defined functions and other built-ins require a separate signature profile")
            | some result => do
                let literals ← checkLiteralInputs (functionLiteralInputs name (scalarInputs args argsTyped.types)
                  (args.map functionStringLiteral) (args.all castOperand))
                .ok ⟨some result, argsTyped.uses, .call argsTyped.valid signature literals.property⟩
      | .namedCall name args => do
          if callee : builtinName name = some "make_interval" then
            let argsTyped ← checkExprListCore subqueries env checkSubquery fuel params scope (args.map CallArgument.expression)
            let binding ← checkArguments makeIntervalParameters (args.map CallArgument.name?)
              (scalarInputs (args.map CallArgument.expression) argsTyped.types)
            match signature : makeIntervalSignature binding.val with
            | none => .error (invalid "function_signature"
                "make_interval arguments require implicit coercion to six INTEGER fields and DOUBLE PRECISION seconds")
            | some result => do
                let literals ← checkLiteralInputs (intervalLiteralInputs (args.map CallArgument.name?)
                  ((args.map CallArgument.expression).map pgStringLiteral))
                .ok ⟨some result, argsTyped.uses,
                  .namedCall argsTyped.valid callee binding.property signature literals.property⟩
          else
            let failure := unsupported "named_function_signature"
              "Named arguments require an explicit parameter-name and default-value declaration"
            match h : builtinName name with
            | none => throw failure
            | some functionName =>
              unless functionName == "parse_ident" || (pathFunction? functionName).any (fun p => !p.1) do throw failure
              let es := args.map CallArgument.expression
              let typed ← checkExprListCore subqueries env checkSubquery fuel params scope es
              match signature : namedScalarSignature functionName (args.map CallArgument.name?) (scalarInputs es typed.types) with
              | none => throw failure
              | some selected =>
                let literals ← checkLiteralInputs (positionalLiteralInputs selected.inputs (es.map pgStringLiteral))
                return ⟨_,typed.uses,.pathNamed typed.valid h signature literals.property⟩
      | .coalesce args => do
          let argsTyped ← checkExprListCore subqueries env checkSubquery fuel params scope args
          match signature : coalesceSignature (scalarInputs args argsTyped.types) with
          | none => .error (invalid "conditional_signature" "COALESCE requires nonempty, implicitly compatible arguments")
          | some result => do
              let inputs ← checkLiteralInputs (commonLiteralInputs result.base (args.map pgStringLiteral))
              .ok ⟨some result, argsTyped.uses, .coalesce argsTyped.valid signature inputs.property⟩
      | .greatest args => do
          let argsTyped ← checkExprListCore subqueries env checkSubquery fuel params scope args
          match signature : extremumSignature (scalarInputs args argsTyped.types) with
          | none => .error (operatorFailure argsTyped.types false "conditional_signature"
              "GREATEST requires a nonempty common orderable type")
          | some result => do
              let inputs ← checkLiteralInputs (commonLiteralInputs result.base (args.map pgStringLiteral))
              .ok ⟨some result, argsTyped.uses, .greatest argsTyped.valid signature inputs.property⟩
      | .least args => do
          let argsTyped ← checkExprListCore subqueries env checkSubquery fuel params scope args
          match signature : extremumSignature (scalarInputs args argsTyped.types) with
          | none => .error (operatorFailure argsTyped.types false "conditional_signature"
              "LEAST requires a nonempty common orderable type")
          | some result => do
              let inputs ← checkLiteralInputs (commonLiteralInputs result.base (args.map pgStringLiteral))
              .ok ⟨some result, argsTyped.uses, .least argsTyped.valid signature inputs.property⟩
      | .nullIf left right => do
          let leftTyped ← checkExprCore subqueries env checkSubquery fuel params scope left
          let rightTyped ← checkExprCore subqueries env checkSubquery fuel params scope right
          match signature : nullIfSignature (scalarInput left leftTyped.type) (scalarInput right rightTyped.type) with
          | none => .error (operatorFailure [leftTyped.type, rightTyped.type] false
              "conditional_signature" "NULLIF requires a unique equality operator")
          | some result => do
              let inputs ← checkLiteralInputs (commonLiteralInputs result.base [pgStringLiteral left, pgStringLiteral right])
              .ok ⟨some result, leftTyped.uses ++ rightTyped.uses,
                .nullIf leftTyped.valid rightTyped.valid signature inputs.property⟩
      | .caseExpr operand branches otherwise => do
          let operandTyped ← checkOptionalExprCore subqueries env checkSubquery fuel params scope operand
          let branchesTyped ← checkBranchesCore subqueries env checkSubquery fuel params scope branches
          let otherwiseTyped ← checkOptionalExprCore subqueries env checkSubquery fuel params scope otherwise
          match signature : caseSignature (operand.map fun expr => scalarInput expr operandTyped.type)
              (scalarInputs (branches.map Prod.fst) branchesTyped.conditions)
              (scalarInputs (branches.map Prod.snd) branchesTyped.results)
              ((otherwise.map fun expr => scalarInput expr otherwiseTyped.type).getD (.unknown true)) with
          | none => .error (if operand.isSome then
              operatorFailure (operandTyped.type :: branchesTyped.conditions) false "case_signature"
                "CASE requires valid conditions and branches with one implicit common result type"
            else invalid "case_signature"
              "CASE requires Boolean conditions and branches with one implicit common result type")
          | some result => do
              let inputs ← checkLiteralInputs (caseLiteralInputs (operand.map fun expr => scalarInput expr operandTyped.type)
                (branches.map fun pair => pgStringLiteral pair.1) result.base (otherwise.bind pgStringLiteral)
                (branches.map fun pair => pgStringLiteral pair.2))
              .ok ⟨some result, operandTyped.uses ++ branchesTyped.uses ++ otherwiseTyped.uses,
                .caseExpr operandTyped.valid branchesTyped.valid otherwiseTyped.valid signature inputs.property⟩
      | .quantifiedComparison op quantifier left right => do
          let leftTyped ← checkExprCore subqueries env checkSubquery fuel params scope left
          let rightTyped ← checkExprCore subqueries env checkSubquery fuel params scope right
          match signature : quantifiedComparisonSignature op
              (scalarInput left leftTyped.type) (scalarInput right rightTyped.type) with
          | none => .error (invalid "quantified_comparison_signature"
              "ANY/SOME/ALL requires a scalar Boolean comparison operator and an array or contextually typed unknown RHS")
          | some selected => do
              let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs true
                (pgStringLiteral left) (pgStringLiteral right))
              .ok ⟨some ⟨.bool, true⟩, leftTyped.uses ++ rightTyped.uses,
                .quantifiedComparison (quantifier := quantifier) leftTyped.valid rightTyped.valid signature literals.property⟩
      | .subscript base indices => do
          if nonempty : indices ≠ [] then
            if dimensions : indices.length ≤ 6 then
              let baseTyped ← checkExprCore subqueries env checkSubquery fuel params scope base
              match shape : baseTyped.type with
              | some ⟨.array element, nullable⟩ =>
                  let bounds ← checkSubscriptsCore subqueries env checkSubquery fuel params scope indices
                  .ok ⟨some ⟨if indices.any Advanced.Subscript.isSlice then .array element else element, true⟩,
                    baseTyped.uses ++ bounds.uses,
                    .subscript (shape ▸ baseTyped.valid) bounds.valid nonempty dimensions⟩
              | some ⟨.jsonb, _⟩ => .error (unsupported "jsonb_subscript"
                  "JSONB subscripting requires its own container and bound rules")
              | _ => .error (invalid "subscript_container"
                  "Array subscripting requires a concrete array expression")
            else .error (unsupported "subscript_dimensions"
              "PostgreSQL 16 array subscripting supports at most six adjacent dimensions")
          else .error (invalid "empty_subscripts" "A subscript group requires at least one dimension")
      | .inList a values => do
          if nonempty : values ≠ [] then
            let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
            let items ← checkExprListCore subqueries env checkSubquery fuel params scope values
            match signature : comparisonListSignature (arg.type :: items.types) with
            | none => .error (operatorFailure (arg.type :: items.types) (uncontextualizedString a || values.any uncontextualizedString)
                "comparison_signature" "IN operands have no covered common comparison signature")
            | some type =>
              if shape : comparisonListShape (a :: values) (arg.type :: items.types) = true then
                .ok ⟨type, arg.uses ++ items.uses, .inList arg.valid items.valid nonempty shape signature⟩
              else .error (unsupported "record_comparison" "IN on rows needs per-field equality operators")
          else .error (invalid "empty_in_list" "IN requires at least one value")
      | .between a b c negated => do
          let arg ← checkExprCore subqueries env checkSubquery fuel params scope a
          let lower ← checkExprCore subqueries env checkSubquery fuel params scope b
          let upper ← checkExprCore subqueries env checkSubquery fuel params scope c
          match signature : comparisonListSignature [arg.type, lower.type, upper.type] with
          | none => .error (operatorFailure [arg.type, lower.type, upper.type]
              (uncontextualizedString a || uncontextualizedString b || uncontextualizedString c)
              "comparison_signature" "BETWEEN operands have no covered common comparison signature")
          | some type =>
            if shape : comparisonListShape [a,b,c] [arg.type,lower.type,upper.type] = true then
              .ok ⟨type, arg.uses ++ lower.uses ++ upper.uses,
                .between (negated := negated) arg.valid lower.valid upper.valid shape signature⟩
            else .error (unsupported "record_comparison" "BETWEEN on rows needs per-field ordering operators")
      | .countAll | .aggregate .. | .filteredAggregate .. =>
          .error (unsupported "aggregate" "Independent aggregate and grouped-query rules are not implemented yet")
      | .exists child => do
          let checked ← checkSubquery child
          .ok ⟨some ⟨.bool, false⟩, checked.uses, .exists checked.valid⟩
      | .scalarQuery child => do
          let checked ← checkSubquery child
          match width : checked.output with
          | [column] => .ok ⟨some ⟨column.type.base, true⟩, checked.uses,
              .scalarQuery (width ▸ checked.valid)⟩
          | _ => .error (invalid "scalar_subquery_arity" "A scalar subquery must expose exactly one column")
      | .arrayQuery child => do
          let checked ← checkSubquery child
          match width : checked.output with
          | [column] =>
            if column.type.base == .catalogAtom .nodeTree then
              .error (invalid "postgresql.42704" "pg_node_tree has no array type")
            else .ok ⟨some ⟨column.type.base.asArray, false⟩, checked.uses,
              .arrayQuery (width ▸ checked.valid)⟩
          | _ => .error (invalid "array_subquery_arity" "An ARRAY subquery must expose exactly one column")
      | .quantifiedQuery op quantifier (.row fields) child => do
          if nonempty : fields ≠ [] then
            let left ← checkExprListCore subqueries env checkSubquery fuel params scope fields
            let checked ← checkSubquery child
            if arity : fields.length = checked.output.length then
              match signature : quantifiedRowSignature op (scalarInputs fields left.types)
                  (checked.output.map (fun column => ScalarInput.known column.type)) with
              | some selected => do
                let literals ← checkLiteralInputs (rowLiteralInputs selected (fields.map functionStringLiteral) (fields.map fun _ => none))
                .ok ⟨some ⟨.bool, true⟩, left.uses ++ checked.uses,
                  .quantifiedRowQuery left.valid checked.valid nonempty arity signature literals.property⟩
              | none => .error (operatorFailure
                  (left.types ++ checked.output.map (fun column => some column.type))
                  (fields.any uncontextualizedString) "quantified_row_subquery_signature"
                  "Quantified row fields require compatible scalar comparisons and ordering strategy families")
            else .error (invalid "quantified_row_subquery_arity" "A quantified row query must expose one column per left field")
          else .error (invalid "quantified_row_subquery_arity" "A quantified row query requires at least one left field")
      | .quantifiedQuery op quantifier arg child => do
            if identityRowCast arg then
              throw (unsupported "row_sublink" "Identity casts can retain a direct row constructor")
            let left ← checkExprCore subqueries env checkSubquery fuel params scope arg
            let checked ← checkSubquery child
            match width : checked.output with
            | [column] =>
              match signature : scalarSubqueryOperator arg (comparisonOverload op (scalarInput arg left.type) (.known column.type)) with
              | none => .error (operatorFailure [left.type, some column.type] (uncontextualizedString arg)
                  "quantified_subquery_signature" "Quantified query operands have no covered comparison signature")
              | some selected => do
                let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (functionStringLiteral arg) none)
                .ok ⟨some ⟨.bool, (scalarInput arg left.type).nullable || column.type.nullable⟩,
                  left.uses ++ checked.uses, .quantifiedQuery left.valid (width ▸ checked.valid) signature literals.property⟩
            | _ => .error (invalid "quantified_subquery_arity" "A scalar quantified query must expose exactly one column")
      | .inQuery (.row fields) child => do
          if nonempty : fields ≠ [] then
            let left ← checkExprListCore subqueries env checkSubquery fuel params scope fields
            let checked ← checkSubquery child
            if arity : fields.length = checked.output.length then
              match signature : rowDistinctSignature (scalarInputs fields left.types)
                  (checked.output.map (fun column => ScalarInput.known column.type)) with
              | some selected => do
                let literals ← checkLiteralInputs (rowLiteralInputs selected (fields.map functionStringLiteral) (fields.map fun _ => none))
                .ok ⟨some ⟨.bool, true⟩, left.uses ++ checked.uses,
                  .inRowQuery left.valid checked.valid nonempty arity signature literals.property⟩
              | none => .error (operatorFailure
                  (left.types ++ checked.output.map (fun column => some column.type))
                  (fields.any uncontextualizedString) "in_row_subquery_signature"
                  "Row IN fields require compatible equality operators for each child output column")
            else .error (invalid "in_row_subquery_arity" "A row IN subquery must expose exactly one column per left field")
          else .error (invalid "in_row_subquery_arity" "A row IN subquery requires at least one left field")
      | .inQuery arg child => do
            if identityRowCast arg then
              throw (unsupported "row_sublink" "Identity casts can retain a direct row constructor")
            let left ← checkExprCore subqueries env checkSubquery fuel params scope arg
            let checked ← checkSubquery child
            match width : checked.output with
            | [column] =>
              match signature : scalarSubqueryOperator arg (equalityOverload (scalarInput arg left.type) (.known column.type)) with
              | none => .error (operatorFailure [left.type, some column.type] (uncontextualizedString arg)
                  "in_subquery_signature" "IN subquery operands have no covered equality signature")
              | some selected => do
                let literals ← checkLiteralInputs (comparisonLiteralInputs selected.inputs false (functionStringLiteral arg) none)
                .ok ⟨some ⟨.bool, (scalarInput arg left.type).nullable || column.type.nullable⟩,
                  left.uses ++ checked.uses, .inQuery left.valid (width ▸ checked.valid) signature literals.property⟩
            | _ => .error (invalid "in_subquery_arity" "A scalar IN subquery must expose exactly one column")

  def checkExprListCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope) (exprs : List Advanced.Expr) :
      Except Failure (ExprListCertificateCore subqueries env params scope exprs) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => match exprs with
      | [] => .ok ⟨[], [], .nil⟩
      | expr :: exprs => do
          let head ← checkExprCore subqueries env checkSubquery fuel params scope expr
          let tail ← checkExprListCore subqueries env checkSubquery fuel params scope exprs
          .ok ⟨head.type :: tail.types, head.uses ++ tail.uses, .cons head.valid tail.valid⟩

  def checkRowComparisonCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope)
      (op : Advanced.ComparisonOp) (left right : List Advanced.Expr) :
      Except Failure (ExprCertificateCore subqueries env params scope (.binary op.toBinOp (.row left) (.row right))) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => do
      if left.isEmpty || left.length != right.length then
        .error (invalid "row_comparison_arity" "Row comparison requires equal positive field counts")
      else
        let leftTyped ← checkExprListCore subqueries env checkSubquery fuel params scope left
        let rightTyped ← checkExprListCore subqueries env checkSubquery fuel params scope right
        match signature : rowComparisonSignature op
            (scalarInputs left leftTyped.types) (scalarInputs right rightTyped.types) with
        | some selected => do
          let literals ← checkLiteralInputs (rowLiteralInputs selected (left.map functionStringLiteral) (right.map functionStringLiteral))
          .ok ⟨some ⟨.bool, true⟩, leftTyped.uses ++ rightTyped.uses,
            .rowComparison leftTyped.valid rightTyped.valid signature literals.property⟩
        | none => .error (operatorFailure (leftTyped.types ++ rightTyped.types) false
            "row_comparison_signature" "Row fields require compatible scalar comparison operators with admitted B-tree strategies")

  /-- Direct target-directed array construction; target context follows only
  nested raw constructors. It never crosses a function/conditional/cast node. -/
  def checkArrayCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope)
      (target : ScalarType) (exprs : List Advanced.Expr) :
      Except Failure (ArrayCertificateCore subqueries env params scope target exprs) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => do
      let args ← checkArrayElementsCore subqueries env checkSubquery fuel params scope target exprs
      if signature : expressionArrayCast target (scalarInputs exprs args.types) = true then
        let inputs ← checkLiteralInputs (arrayLiteralInputs target (scalarInputs exprs args.types) (exprs.map pgStringLiteral))
        .ok ⟨args.uses, .targeted args.valid signature inputs.property⟩
      else if target.arrayElement == .catalogAtom .anonymousRecord then
        let inputs := scalarInputs exprs args.types
        if inputs.contains (.unknown false) then
          if inputs.any (fun a => a.base.any ScalarType.isArray) then
            .error (unsupported "record_array_input" "An array element needs record array input")
          else if inputs.all (fun a => a == .unknown false || recordInput a target.arrayElement) then
            .error (invalid "postgresql.0A000" "Input of anonymous composite types is not implemented")
          else .error (unsupported "record_array_input" "Multiple element conversions may fail")
        else .error (invalid "postgresql.42846" "The element cannot be cast to this record type")
      else if (vectorElement? target).isSome then
        if exprs.length == 1 && args.types.any (fun a => a.any fun t => t.base == .bool) then
          .error (invalid "postgresql.42846" "A Boolean cannot be used as a PostgreSQL vector member")
        else .error (unsupported "vector_elements" "This vector needs further element conversion rules")
      else if target.arrayElement.isBitString && exprs.any uncontextualizedString then
        .error (unsupported "bit_array_input" "Raw string elements require bit array input rules")
      else .error (invalid "array_constructor_cast"
        "Array constructor elements cannot be explicitly coerced to the direct cast target")

  def checkArrayElementsCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope)
      (target : ScalarType) (exprs : List Advanced.Expr) :
      Except Failure (ArrayElementsCertificateCore subqueries env params scope target exprs) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => match exprs with
      | [] => .ok ⟨[], [], .nil⟩
      | .array elements :: rest => do
          let head ← checkArrayCore subqueries env checkSubquery fuel params scope target elements
          let tail ← checkArrayElementsCore subqueries env checkSubquery fuel params scope target rest
          .ok ⟨some ⟨target, false⟩ :: tail.types, head.uses ++ tail.uses,
            .nested head.valid tail.valid⟩
      | expr :: exprs => do
          if category : OrdinaryArrayElement expr then
            let head ← checkExprCore subqueries env checkSubquery fuel params scope expr
            let tail ← checkArrayElementsCore subqueries env checkSubquery fuel params scope target exprs
            .ok ⟨head.type :: tail.types, head.uses ++ tail.uses,
              .ordinary category head.valid tail.valid⟩
          else .error (invalid "array_element_category" "Unclassified array constructor child")

  def checkOptionalExprCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope) (expr : Option Advanced.Expr) :
      Except Failure (OptionalExprCertificateCore subqueries env params scope expr) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => match expr with
      | none => .ok ⟨none, [], .absent⟩
      | some expr => do
          let typed ← checkExprCore subqueries env checkSubquery fuel params scope expr
          .ok ⟨typed.type, typed.uses, .present typed.valid⟩

  def checkSubscriptsCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope)
      (indices : List Advanced.Subscript) :
      Except Failure (SubscriptsCertificateCore subqueries env params scope indices) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => match indices with
      | [] => .ok ⟨[], .nil⟩
      | .index expr :: rest => do
          let bound ← checkExprCore subqueries env checkSubquery fuel params scope expr
          if signature : subscriptBoundSignature (scalarInput expr bound.type) = true then
            let input ← checkLiteralInputs (commonLiteralInputs .int32 [functionStringLiteral expr])
            let tail ← checkSubscriptsCore subqueries env checkSubquery fuel params scope rest
            .ok ⟨bound.uses ++ tail.uses, .index bound.valid signature input.property tail.valid⟩
          else .error (invalid "subscript_bound"
            "Array bounds require assignment coercion to INTEGER; concrete numeric types or unknown inputs are admitted")
      | .slice lo hi :: rest => do
          let lower ← checkOptionalExprCore subqueries env checkSubquery fuel params scope lo
          if lowerSignature : optionalSubscriptBoundSignature lo lower.type = true then
            let loInput ← checkLiteralInputs (commonLiteralInputs .int32 [lo.bind functionStringLiteral])
            let upper ← checkOptionalExprCore subqueries env checkSubquery fuel params scope hi
            if upperSignature : optionalSubscriptBoundSignature hi upper.type = true then
              let hiInput ← checkLiteralInputs (commonLiteralInputs .int32 [hi.bind functionStringLiteral])
              let tail ← checkSubscriptsCore subqueries env checkSubquery fuel params scope rest
              .ok ⟨lower.uses ++ upper.uses ++ tail.uses,
                .slice lower.valid upper.valid lowerSignature upperSignature loInput.property hiInput.property tail.valid⟩
            else .error (invalid "subscript_bound" "Array upper bound has no assignment coercion to INTEGER")
          else .error (invalid "subscript_bound" "Array lower bound has no assignment coercion to INTEGER")

  def checkBranchesCore (subqueries : SubqueryJudgment) (env : CTEEnv)
      (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (params : ParameterEnv) (scope : Scope)
      (branches : List (Advanced.Expr × Advanced.Expr)) :
      Except Failure (BranchesCertificateCore subqueries env params scope branches) :=
    match fuel with
    | 0 => .error exhausted
    | fuel + 1 => match branches with
      | [] => .ok ⟨[], [], [], .nil⟩
      | (condition, result) :: branches => do
          let conditionTyped ← checkExprCore subqueries env checkSubquery fuel params scope condition
          let resultTyped ← checkExprCore subqueries env checkSubquery fuel params scope result
          let tail ← checkBranchesCore subqueries env checkSubquery fuel params scope branches
          .ok ⟨conditionTyped.type :: tail.conditions, resultTyped.type :: tail.results,
            conditionTyped.uses ++ resultTyped.uses ++ tail.uses,
            .cons conditionTyped.valid resultTyped.valid tail.valid⟩
end


abbrev ExprCertificate := ExprCertificateCore NoSubqueries []
abbrev ExprListCertificate := ExprListCertificateCore NoSubqueries []
abbrev OptionalExprCertificate := OptionalExprCertificateCore NoSubqueries []
abbrev BranchesCertificate := BranchesCertificateCore NoSubqueries []
abbrev ArrayCertificate := ArrayCertificateCore NoSubqueries []
abbrev ArrayElementsCertificate := ArrayElementsCertificateCore NoSubqueries []
abbrev SubscriptsCertificate := SubscriptsCertificateCore NoSubqueries []
abbrev checkExpr := checkExprCore NoSubqueries [] noSubqueryChecker
abbrev checkExprList := checkExprListCore NoSubqueries [] noSubqueryChecker
abbrev checkRowComparison := checkRowComparisonCore NoSubqueries [] noSubqueryChecker
abbrev checkArray := checkArrayCore NoSubqueries [] noSubqueryChecker
abbrev checkArrayElements := checkArrayElementsCore NoSubqueries [] noSubqueryChecker
abbrev checkOptionalExpr := checkOptionalExprCore NoSubqueries [] noSubqueryChecker
abbrev checkSubscripts := checkSubscriptsCore NoSubqueries [] noSubqueryChecker
abbrev checkBranches := checkBranchesCore NoSubqueries [] noSubqueryChecker

end SQLean.SelectContract
