import SQLean.RenderContract.CollationPreservation

/-! Parameter translation preserves the independent basic SELECT judgment.

The derivations below do not import the parser, renderer, executable checker,
or render certificate. They preserve the exact output labels, concrete types,
nullability, and index-keyed parameter environment for every valid basic SELECT.
This is a static preservation theorem, not an interpretation of database
execution or a claim that every advanced construct has basic-tier validity.
-/
namespace SQLean.RenderContract
open Advanced SelectContract
set_option maxHeartbeats 1000000

@[simp] theorem translateExpr_case (operand : Option Advanced.Expr)
    (branches : List (Advanced.Expr × Advanced.Expr)) (otherwise : Option Advanced.Expr) :
    translateExpr (.caseExpr operand branches otherwise) =
      .caseExpr (operand.map translateExpr)
        (branches.map fun pair => (translateExpr pair.1, translateExpr pair.2))
        (otherwise.map translateExpr) := by
  rw [translateExpr.eq_def]
  simp only [List.attach_map_val (f := fun pair : Advanced.Expr × Advanced.Expr =>
    (translateExpr pair.1, translateExpr pair.2))]
  cases operand <;> cases otherwise <;> rfl

@[simp] theorem translateParameter_index (parameter : Parameter) :
    parameterIndex (translateParameter parameter) = parameterIndex parameter := by
  cases parameter <;> rfl

@[simp] theorem raw_integer_value_translated (expr : Advanced.Expr) :
    rawIntegerValue (translateExpr expr) = rawIntegerValue expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, rawIntegerValue]
  rename_i op arg
  cases op <;> simp only [rawIntegerValue]
  rw [raw_integer_value_translated arg]
termination_by sizeOf expr
decreasing_by all_goals (simp_all <;> omega)

@[simp] theorem row_constructor_translated (expr : Advanced.Expr) :
    rowConstructor (translateExpr expr) = rowConstructor expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, rowConstructor]

@[simp] theorem row_comparison_right_translated (expr : Advanced.Expr) :
    rowComparisonRight (translateExpr expr) = rowComparisonRight expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, rowComparisonRight]

@[simp] theorem possible_row_source_translated (expr : Advanced.Expr) :
    possibleRowSource (translateExpr expr) = possibleRowSource expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, possibleRowSource]

@[simp] theorem identity_row_cast_translated (expr : Advanced.Expr) :
    identityRowCast (translateExpr expr) = identityRowCast expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, identityRowCast, possible_row_source_translated]

@[simp] theorem row_integer_literal_translated (expr : Advanced.Expr) :
    rowIntegerLiteral (translateExpr expr) = rowIntegerLiteral expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, rowIntegerLiteral]

@[simp] theorem integer_row_field_translated (expr : Advanced.Expr) :
    integerRowField (translateExpr expr) = integerRowField expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, integerRowField, row_integer_literal_translated] <;> rfl

@[simp] theorem integer_row_width_translated (expr : Advanced.Expr) :
    integerRowWidth (translateExpr expr) = integerRowWidth expr := by
  cases expr <;> simp only [translateExpr, translateExpr_case, integerRowWidth]
  simp only [List.attach_map_val, List.length_map, List.isEmpty_map, List.all_map,
    Function.comp_def, integer_row_field_translated]

@[simp] theorem comparison_list_shape_translated (es : List Advanced.Expr) (types : List ExprType) :
    comparisonListShape (es.map translateExpr) types = comparisonListShape es types := by
  simp only [comparisonListShape, List.map_map, Function.comp_def, integer_row_width_translated]

@[simp] theorem ordinary_unary_translated (op : UnOp) (expr : Advanced.Expr) :
    OrdinaryUnary op (translateExpr expr) ↔ OrdinaryUnary op expr := by
  cases op <;> simp only [OrdinaryUnary, raw_integer_value_translated]

@[simp] theorem ordinary_array_element_translated (expr : Advanced.Expr) :
    OrdinaryArrayElement (translateExpr expr) ↔ OrdinaryArrayElement expr := by
  cases expr <;> simp only [OrdinaryArrayElement, translateExpr, translateExpr_case]

@[simp] theorem ordinary_distinct_operand_translated (expr : Advanced.Expr) :
    OrdinaryDistinctOperand (translateExpr expr) ↔ OrdinaryDistinctOperand expr := by
  cases expr <;> simp only [OrdinaryDistinctOperand, translateExpr, translateExpr_case]

@[simp] theorem scalar_input_translated (expr : Advanced.Expr) (type : ExprType) :
    scalarInput (translateExpr expr) type = scalarInput expr type := by
  exact collation_scalar_input_translated expr type

@[simp] theorem function_string_literal_translated (e : Advanced.Expr) :
    functionStringLiteral (translateExpr e) = functionStringLiteral e := by
  cases e <;> simp only [translateExpr, translateExpr_case, functionStringLiteral, pgStringLiteral]
  exact function_string_literal_translated _
termination_by sizeOf e
decreasing_by all_goals (simp_all <;> omega)

@[simp] theorem ordinary_cast_translated (expr : Advanced.Expr) (target : DataType) :
    OrdinaryCast (translateExpr expr) target ↔ OrdinaryCast expr target := by
  cases expr <;> simp only [OrdinaryCast, translateExpr, translateExpr_case, collatedCastInput,
    function_string_literal_translated]

@[simp] theorem function_string_literals_translated (es : List Advanced.Expr) :
    (es.map translateExpr).map functionStringLiteral = es.map functionStringLiteral := by
  simp only [List.map_map, Function.comp_def, function_string_literal_translated]

@[simp] theorem cast_operands_translated (es : List Advanced.Expr) :
    (es.map translateExpr).all castOperand = es.all castOperand := by
  have h (e : Advanced.Expr) : castOperand (translateExpr e) = castOperand e := by
    cases e <;> simp only [translateExpr, translateExpr_case, castOperand]
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.all_cons, h, ih]

@[simp] theorem scalar_inputs_translated (exprs : List Advanced.Expr) (types : List ExprType) :
    scalarInputs (exprs.map translateExpr) types = scalarInputs exprs types := by
  induction exprs generalizing types with
  | nil => cases types <;> rfl
  | cons expr exprs ih =>
    cases types with
    | nil => rfl
    | cons type types =>
      simpa only [scalarInputs, List.zip_cons_cons, List.map_cons, scalar_input_translated] using
        congrArg (scalarInput expr type :: ·) (ih types)

@[simp] theorem translateSubscript_slice (lower upper : Option Advanced.Expr) :
    translateSubscript (.slice lower upper) =
      .slice (lower.map translateExpr) (upper.map translateExpr) := by
  rw [translateSubscript.eq_def]
  cases lower <;> cases upper <;> rfl

@[simp] theorem subscript_isSlice_translated (subscript : Advanced.Subscript) :
    (translateSubscript subscript).isSlice = subscript.isSlice := by
  cases subscript <;> simp only [translateSubscript_slice, translateSubscript,
    Advanced.Subscript.isSlice]

@[simp] theorem subscripts_any_slice_translated (subscripts : List Advanced.Subscript) :
    (subscripts.map translateSubscript).any Advanced.Subscript.isSlice =
      subscripts.any Advanced.Subscript.isSlice := by
  simp only [List.any_map, Function.comp_def, subscript_isSlice_translated]

@[simp] theorem optional_subscript_bound_translated (expr : Option Advanced.Expr) (type : ExprType) :
    optionalSubscriptBoundSignature (expr.map translateExpr) type =
      optionalSubscriptBoundSignature expr type := by
  cases expr <;> simp only [Option.map, optionalSubscriptBoundSignature, scalar_input_translated]

@[simp] theorem optional_bound_literal_translated (expr : Option Advanced.Expr) :
    (expr.map translateExpr).bind functionStringLiteral = expr.bind functionStringLiteral := by
  cases expr <;> simp

private theorem call_arguments_size (args : List CallArgument) :
    sizeOf (args.map CallArgument.expression) ≤ sizeOf args := by
  induction args with
  | nil => simp
  | cons arg args ih => cases arg <;> simp_all [CallArgument.expression] <;> omega


/-- Only child queries smaller than the current AST bound are assumed to have
parameter-translation derivations. The outer query proof discharges these
premises by well-founded recursion; no checker result is used. -/
def SubqueriesTranslated (subqueries : SubqueryJudgment) (bound : Nat) : Prop :=
  ∀ env query output uses, sizeOf query < bound → subqueries env query output uses →
    subqueries env (translateParameters query) output (uses.map translateParameter)

private theorem no_subqueries_translated (bound : Nat) :
    SubqueriesTranslated NoSubqueries bound := by
  intro env query output uses small impossible
  exact False.elim impossible

mutual
  /-- Each scalar typing derivation survives the explicit parameter translation,
  with parameter occurrences translated in their original order. -/
  theorem expr_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : ExprValidCore sq params env scope expr type uses)
      (small : sizeOf expr ≤ bound := by simp_all <;> omega) :
      ExprValidCore sq params env scope (translateExpr expr) type (uses.map translateParameter) := by
    cases valid with
    | int range => simpa only [translateExpr, List.map_nil] using ExprValid.int range
    | bigInt large range => simpa only [translateExpr, List.map_nil] using ExprValid.bigInt large range
    | numericInt large => simpa only [translateExpr, List.map_nil] using ExprValid.numericInt large
    | decimal lexical fits => simpa only [translateExpr, List.map_nil] using ExprValid.decimal lexical fits
    | minInt32 => simpa only [translateExpr, List.map_nil] using ExprValid.minInt32
    | minInt64 => simpa only [translateExpr, List.map_nil] using ExprValid.minInt64
    | foldedInteger folded =>
        exact .foldedInteger (by simpa only [raw_integer_value_translated] using folded)
    | text => simpa only [translateExpr, List.map_nil] using ExprValid.text
    | bool => simpa only [translateExpr, List.map_nil] using ExprValid.bool
    | null => simpa only [translateExpr, List.map_nil] using ExprValid.null
    | contextValue => simpa only [translateExpr, List.map_nil] using ExprValid.contextValue
    | parameter present identity supported =>
        simpa only [translateExpr, List.map_cons, List.map_nil] using
          ExprValid.parameter present
            (identity.trans (translateParameter_index _).symm) supported
    | column resolved =>
        simpa only [translateExpr, List.map_nil] using ExprValid.column resolved
    | wholeRow binding =>
        simpa only [translateExpr, List.map_nil] using ExprValid.wholeRow binding
    | constructedRow args width =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.constructedRow (expr_list_valid_translated_core preserved args) (by simpa using width)
    | constructorProjection args width field =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.constructorProjection (expr_list_valid_translated_core preserved args) (by simpa using width)
            (by simpa only [scalar_inputs_translated] using field)
    | binary left right ordinary signature =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.binary (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [row_constructor_translated,row_comparison_right_translated] using ordinary) signature
    | logical opValid left right first second =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.logical opValid (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [function_string_literal_translated] using first)
            (by simpa only [function_string_literal_translated] using second)
    | notLiteral admitted =>
        simp only [translateExpr, List.map]
        exact .notLiteral admitted
    | literalArithmetic left right signature =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.literalArithmetic (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [pg_string_literal_translated] using signature)
    | literalComparison left right signature =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.literalComparison (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [pg_string_literal_translated] using signature)
    | concat left right signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.concat (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | arrayConcat left right signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.arrayConcat (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [scalar_input_translated] using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
    | rowComparison left right signature literals =>
        simpa only [translateExpr, List.attach_map_val, List.map_append] using
          ExprValid.rowComparison (expr_list_valid_translated_core preserved left) (expr_list_valid_translated_core preserved right)
            (by simpa only [scalar_inputs_translated] using signature)
            (by simpa only [function_string_literals_translated] using literals)
    | distinctScalar left right ordinaryLeft ordinaryRight signature literals =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.distinctScalar (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            ((ordinary_distinct_operand_translated _).mpr ordinaryLeft)
            ((ordinary_distinct_operand_translated _).mpr ordinaryRight)
            (by simpa only [distinctScalarOperator,identity_row_cast_translated,scalar_input_translated] using signature)
            (by simpa only [function_string_literal_translated] using literals)
    | distinctNullLeft arg =>
        simpa only [translateExpr] using ExprValid.distinctNullLeft (expr_valid_translated_core preserved arg)
    | distinctNullRight arg =>
        simpa only [translateExpr] using ExprValid.distinctNullRight (expr_valid_translated_core preserved arg)
    | distinctRows left right signature literals =>
        simpa only [translateExpr, List.attach_map_val, List.map_append] using
          ExprValid.distinctRows (expr_list_valid_translated_core preserved left) (expr_list_valid_translated_core preserved right)
            (by simpa only [scalar_inputs_translated] using signature)
            (by simpa only [function_string_literals_translated] using literals)
    | distinctRowNullLeft args =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.distinctRowNullLeft (expr_list_valid_translated_core preserved args)
    | distinctRowNullRight args =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.distinctRowNullRight (expr_list_valid_translated_core preserved args)
    | quantifiedComparison left right signature literals =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.quantifiedComparison (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | subscript base bounds nonempty dimensions =>
        simpa only [translateExpr, List.attach_map_val, List.map_append,
          subscripts_any_slice_translated] using
          ExprValid.subscript (expr_valid_translated_core preserved base) (subscripts_valid_translated_core preserved bounds)
            (by simpa using nonempty) (by simpa using dimensions)
    | unary arg signature ordinary =>
        simpa only [translateExpr] using ExprValid.unary (expr_valid_translated_core preserved arg) signature
          ((ordinary_unary_translated _ _).mpr ordinary)
    | isNull arg =>
        simpa only [translateExpr] using ExprValid.isNull (expr_valid_translated_core preserved arg)
    | isNullRow args =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.isNullRow (expr_list_valid_translated_core preserved args)
    | pattern arg pattern signature =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.pattern (expr_valid_translated_core preserved arg) (expr_valid_translated_core preserved pattern) signature
    | ilike arg pattern signature =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.ilike (expr_valid_translated_core preserved arg) (expr_valid_translated_core preserved pattern)
            (by simpa only [scalar_input_translated] using signature)
    | regex arg pattern signature =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.regex (expr_valid_translated_core preserved arg) (expr_valid_translated_core preserved pattern)
            (by simpa only [scalar_input_translated] using signature)
    | jsonAccess arg key signature literals =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.jsonAccess (expr_valid_translated_core preserved arg) (expr_valid_translated_core preserved key)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | jsonExistence arg key signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.jsonExistence (expr_valid_translated_core preserved arg) (expr_valid_translated_core preserved key)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | containment left right signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.containment (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | arrayContainment left right signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.arrayContainment (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | overlap left right signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.overlap (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [pg_string_literal_translated] using literals)
    | extract arg signature =>
        simpa only [translateExpr, scalar_input_translated] using
          ExprValid.extract (expr_valid_translated_core preserved arg)
            (by simpa only [scalar_input_translated] using signature)
    | regclassCast arg typed declaration stock =>
        simpa only [translateExpr] using ExprValid.regclassCast (expr_valid_translated_core preserved arg)
          (by simpa only [scalar_input_translated] using typed) declaration stock
    | cast arg supported declaration allowed ordinary =>
        simpa only [translateExpr] using ExprValid.cast (expr_valid_translated_core preserved arg)
          supported declaration (by simpa only [scalar_input_translated] using allowed)
          ((ordinary_cast_translated _ _).mpr ordinary)
    | collate arg =>
        simpa only [translateExpr] using ExprValid.collate (expr_valid_translated_core preserved arg)
    | array args signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.array (expr_list_valid_translated_core preserved args) (by simpa using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
    | castArray args supported declaration =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.castArray (array_valid_translated_core preserved args) supported declaration
    | defaultCall args callee binding signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.defaultCall (expr_list_valid_translated_core preserved args) callee
            (by simpa only [List.map_map, Function.comp_def, scalar_inputs_translated] using binding)
            signature
            (by simpa only [pg_string_literals_translated, List.map_map, Function.comp_def, pg_string_literal_translated] using literals)
    | @pathNamed _ _ ts uses name functionName selected arguments args callee signature literals =>
        have sizeBound := call_arguments_size arguments
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.pathNamed
            (by simpa only [translated_call_expressions] using expr_list_valid_translated_core preserved args)
            callee
            (by simpa only [translated_call_names, translated_call_expressions, scalar_inputs_translated] using signature)
            (by simpa only [translated_call_expressions, pg_string_literals_translated] using literals)
    | @namedCall _ _ ts uses name callInputs result arguments args callee binding signature literals =>
        have sizeBound := call_arguments_size arguments
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.namedCall
            (by simpa only [translated_call_expressions] using expr_list_valid_translated_core preserved args)
            callee
            (by simpa only [translated_call_names, translated_call_expressions,
              scalar_inputs_translated] using binding) signature
            (by simpa only [translated_call_names, translated_call_expressions, pg_string_literals_translated] using literals)
    | call args signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.call (expr_list_valid_translated_core preserved args) (by simpa using signature)
            (by simpa only [scalar_inputs_translated, function_string_literals_translated,
              cast_operands_translated] using literals)
    | pgScalar args signature =>
        simpa only [translateExpr,List.attach_map_val] using
          ExprValid.pgScalar (expr_list_valid_translated_core preserved args)
            (by simpa only [scalar_inputs_translated,pg_string_literals_translated,pg_column_names_translated] using signature)
    | substring args arguments signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.substring (expr_list_valid_translated_core preserved args)
            (by simpa only [scalar_inputs_translated] using arguments) signature
            (by simpa only [pg_string_literals_translated] using literals)
    | coalesce args signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.coalesce (expr_list_valid_translated_core preserved args) (by simpa using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
    | greatest args signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.greatest (expr_list_valid_translated_core preserved args) (by simpa using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
    | least args signature literals =>
        simpa only [translateExpr, List.attach_map_val] using
          ExprValid.least (expr_list_valid_translated_core preserved args) (by simpa using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
    | nullIf left right signature literals =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.nullIf (expr_valid_translated_core preserved left) (expr_valid_translated_core preserved right)
            (by simpa using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
    | @caseExpr _ _ operand ta ua branches conditions results ub otherwise te ue result
        operandValid branchesValid otherwiseValid signature literals =>
        have transformedSignature :
            caseSignature ((operand.map translateExpr).map fun expr => scalarInput expr ta)
              (scalarInputs ((branches.map fun pair => (translateExpr pair.1, translateExpr pair.2)).map Prod.fst) conditions)
              (scalarInputs ((branches.map fun pair => (translateExpr pair.1, translateExpr pair.2)).map Prod.snd) results)
              (((otherwise.map translateExpr).map fun expr => scalarInput expr te).getD (.unknown true)) =
              some result := by
          have fstMap :
              (branches.map (fun pair => (translateExpr pair.1, translateExpr pair.2))).map Prod.fst =
                (branches.map Prod.fst).map translateExpr := by simp only [List.map_map, Function.comp_def]
          have sndMap :
              (branches.map (fun pair => (translateExpr pair.1, translateExpr pair.2))).map Prod.snd =
                (branches.map Prod.snd).map translateExpr := by simp only [List.map_map, Function.comp_def]
          simpa only [fstMap, sndMap, scalar_inputs_translated, Option.map_map, Function.comp_def,
            scalar_input_translated] using signature
        have resultValid := ExprValid.caseExpr
          (optional_expr_valid_translated_core preserved operandValid) (branches_valid_translated_core preserved branchesValid)
          (optional_expr_valid_translated_core preserved otherwiseValid) transformedSignature
          (by cases operand <;> cases otherwise <;> simpa only [Option.map_map, Option.map, Option.bind, Function.comp_def,
              List.map_map, scalar_input_translated, pg_string_literal_translated] using literals)
        simpa only [translateExpr_case, List.map_append] using resultValid
    | inList arg values nonempty shape signature =>
        simpa only [translateExpr, List.attach_map_val, List.map_append] using
          ExprValid.inList (expr_valid_translated_core preserved arg) (expr_list_valid_translated_core preserved values)
            (by simpa using nonempty)
            (by rw [← comparison_list_shape_translated] at shape; simpa only [List.map_cons] using shape) signature
    | «exists» child =>
        simpa only [translateExpr] using
          ExprValid.exists (preserved _ _ _ _ (by simp_all; omega) child)
    | scalarQuery child =>
        simpa only [translateExpr] using
          ExprValid.scalarQuery (preserved _ _ _ _ (by simp_all; omega) child)
    | arrayQuery child =>
        simpa only [translateExpr] using
          ExprValid.arrayQuery (preserved _ _ _ _ (by simp_all; omega) child)
    | rowSubLink operation args child nonempty arity signature literals =>
        simpa only [translateExpr, List.attach_map_val, List.map_append] using
          ExprValid.rowSubLink operation (expr_list_valid_translated_core preserved args)
            (preserved _ _ _ _ (by simp_all; omega) child)
            (by simpa using nonempty) (by simpa using arity)
            (by simpa only [scalar_inputs_translated] using signature)
            (by simpa only [List.map_map, Function.comp_def, function_string_literal_translated] using literals)
    | quantifiedRowQuery args child nonempty arity signature literals =>
        simpa only [translateExpr, List.attach_map_val, List.map_append] using
          ExprValid.quantifiedRowQuery (expr_list_valid_translated_core preserved args)
            (preserved _ _ _ _ (by simp_all; omega) child)
            (by simpa using nonempty) (by simpa using arity)
            (by simpa only [scalar_inputs_translated] using signature)
            (by simpa only [List.map_map, Function.comp_def, function_string_literal_translated] using literals)
    | quantifiedQuery arg child signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.quantifiedQuery (expr_valid_translated_core preserved arg)
            (preserved _ _ _ _ (by simp_all; omega) child)
            (by simpa only [scalarSubqueryOperator,row_constructor_translated,identity_row_cast_translated,scalar_input_translated] using signature)
            (by simpa only [function_string_literal_translated] using literals)
    | inQuery arg child signature literals =>
        simpa only [translateExpr, List.map_append, scalar_input_translated] using
          ExprValid.inQuery (expr_valid_translated_core preserved arg)
            (preserved _ _ _ _ (by simp_all; omega) child)
            (by simpa only [scalarSubqueryOperator,row_constructor_translated,identity_row_cast_translated,scalar_input_translated] using signature)
            (by simpa only [function_string_literal_translated] using literals)
    | inRowQuery args child nonempty arity signature literals =>
        simpa only [translateExpr, List.attach_map_val, List.map_append] using
          ExprValid.inRowQuery (expr_list_valid_translated_core preserved args)
            (preserved _ _ _ _ (by simp_all; omega) child)
            (by simpa using nonempty) (by simpa using arity)
            (by simpa only [scalar_inputs_translated] using signature)
            (by simpa only [List.map_map, Function.comp_def, function_string_literal_translated] using literals)
    | between arg lower upper shape signature =>
        simpa only [translateExpr, List.map_append] using
          ExprValid.between (expr_valid_translated_core preserved arg) (expr_valid_translated_core preserved lower)
            (expr_valid_translated_core preserved upper)
            (by rw [← comparison_list_shape_translated] at shape
                simpa only [List.map_cons, List.map_nil] using shape) signature
  termination_by sizeOf expr
  decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega

  theorem expr_list_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : ExprListValidCore sq params env scope exprs types uses)
      (small : sizeOf exprs ≤ bound := by simp_all <;> omega) :
      ExprListValidCore sq params env scope (exprs.map translateExpr) types
        (uses.map translateParameter) := by
    cases valid with
    | nil => exact ExprListValid.nil
    | cons head tail =>
        simpa only [List.map_cons, List.map_append] using
          ExprListValid.cons (expr_valid_translated_core preserved head) (expr_list_valid_translated_core preserved tail)
  termination_by sizeOf exprs
  decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega

  /-- Target-directed array elaboration preserves the exact target declaration
  and original occurrence sequence, including nested empty constructors. -/
  theorem array_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : ArrayValidCore sq params env scope target exprs uses)
      (small : sizeOf exprs ≤ bound := by simp_all <;> omega) :
      ArrayValidCore sq params env scope target (exprs.map translateExpr)
        (uses.map translateParameter) := by
    cases valid with
    | targeted args signature literals =>
        exact ArrayValid.targeted (array_elements_valid_translated_core preserved args)
          (by simpa only [scalar_inputs_translated] using signature)
          (by simpa only [scalar_inputs_translated, pg_string_literals_translated, pg_string_literal_translated] using literals)
  termination_by sizeOf exprs + 1
  decreasing_by subst_vars; omega

  theorem array_elements_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : ArrayElementsValidCore sq params env scope target exprs types uses)
      (small : sizeOf exprs ≤ bound := by simp_all <;> omega) :
      ArrayElementsValidCore sq params env scope target (exprs.map translateExpr) types
        (uses.map translateParameter) := by
    cases valid with
    | nil => exact ArrayElementsValid.nil
    | ordinary category head tail =>
        simpa only [List.map_cons, List.map_append] using
          ArrayElementsValid.ordinary ((ordinary_array_element_translated _).mpr category)
            (expr_valid_translated_core preserved head) (array_elements_valid_translated_core preserved tail)
    | nested head tail =>
        simpa only [List.map_cons, List.map_append, translateExpr, List.attach_map_val] using
          ArrayElementsValid.nested (array_valid_translated_core preserved head)
            (array_elements_valid_translated_core preserved tail)
  termination_by sizeOf exprs
  decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega

  theorem optional_expr_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : OptionalExprValidCore sq params env scope expr type uses)
      (small : sizeOf expr ≤ bound := by simp_all <;> omega) :
      OptionalExprValidCore sq params env scope (expr.map translateExpr) type (uses.map translateParameter) := by
    cases valid with
    | absent => exact OptionalExprValid.absent
    | present typed => exact OptionalExprValid.present (expr_valid_translated_core preserved typed)
  termination_by sizeOf expr
  decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega

  /-- Group boundaries, omitted endpoints and lower-before-upper occurrence
  order survive the parameter-only transformation. -/
  theorem subscripts_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : SubscriptsValidCore sq params env scope subscripts uses)
      (small : sizeOf subscripts ≤ bound := by simp_all <;> omega) :
      SubscriptsValidCore sq params env scope (subscripts.map translateSubscript)
        (uses.map translateParameter) := by
    cases valid with
    | nil => exact SubscriptsValid.nil
    | index bound signature literal tail =>
        simpa only [List.map_cons, translateSubscript, List.map_append] using
          SubscriptsValid.index (expr_valid_translated_core preserved bound)
            (by simpa only [scalar_input_translated] using signature)
            (by simpa only [function_string_literal_translated] using literal)
            (subscripts_valid_translated_core preserved tail)
    | slice lower upper lowerSignature upperSignature loInput hiInput tail =>
        simpa only [List.map_cons, translateSubscript_slice, List.map_append] using
          SubscriptsValid.slice (optional_expr_valid_translated_core preserved lower)
            (optional_expr_valid_translated_core preserved upper)
            (by simpa only [optional_subscript_bound_translated] using lowerSignature)
            (by simpa only [optional_subscript_bound_translated] using upperSignature)
            (by simpa only [optional_bound_literal_translated] using loInput)
            (by simpa only [optional_bound_literal_translated] using hiInput)
            (subscripts_valid_translated_core preserved tail)
  termination_by sizeOf subscripts
  decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega

  theorem branches_valid_translated_core
      (preserved : SubqueriesTranslated sq bound)
      (valid : BranchesValidCore sq params env scope branches conditions results uses)
      (small : sizeOf branches ≤ bound := by simp_all <;> omega) :
      BranchesValidCore sq params env scope
        (branches.map fun branch => (translateExpr branch.1, translateExpr branch.2))
        conditions results (uses.map translateParameter) := by
    cases valid with
    | nil => exact BranchesValid.nil
    | cons conditionTyped resultTyped tail =>
      simpa only [List.map_cons, List.map_append] using
        BranchesValid.cons (expr_valid_translated_core preserved conditionTyped) (expr_valid_translated_core preserved resultTyped)
          (branches_valid_translated_core preserved tail)
  termination_by sizeOf branches
  decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega
end

/-- Compatibility entry point for the original expression-only judgment. -/
theorem expr_valid_translated (valid : ExprValid params scope expr type uses) :
    ExprValid params scope (translateExpr expr) type (uses.map translateParameter) :=
  expr_valid_translated_core (no_subqueries_translated (sizeOf expr)) valid

theorem expr_list_valid_translated (valid : ExprListValid params scope exprs types uses) :
    ExprListValid params scope (exprs.map translateExpr) types (uses.map translateParameter) :=
  expr_list_valid_translated_core (no_subqueries_translated (sizeOf exprs)) valid

theorem array_valid_translated (valid : ArrayValid params scope target exprs uses) :
    ArrayValid params scope target (exprs.map translateExpr) (uses.map translateParameter) :=
  array_valid_translated_core (no_subqueries_translated (sizeOf exprs)) valid

theorem array_elements_valid_translated
    (valid : ArrayElementsValid params scope target exprs types uses) :
    ArrayElementsValid params scope target (exprs.map translateExpr) types (uses.map translateParameter) :=
  array_elements_valid_translated_core (no_subqueries_translated (sizeOf exprs)) valid

theorem optional_expr_valid_translated (valid : OptionalExprValid params scope expr type uses) :
    OptionalExprValid params scope (expr.map translateExpr) type (uses.map translateParameter) :=
  optional_expr_valid_translated_core (no_subqueries_translated (sizeOf expr)) valid

theorem subscripts_valid_translated (valid : SubscriptsValid params scope subscripts uses) :
    SubscriptsValid params scope (subscripts.map translateSubscript) (uses.map translateParameter) :=
  subscripts_valid_translated_core (no_subqueries_translated (sizeOf subscripts)) valid

theorem branches_valid_translated
    (valid : BranchesValid params scope branches conditions results uses) :
    BranchesValid params scope (branches.map fun branch => (translateExpr branch.1, translateExpr branch.2))
      conditions results (uses.map translateParameter) :=
  branches_valid_translated_core (no_subqueries_translated (sizeOf branches)) valid

end SQLean.RenderContract
