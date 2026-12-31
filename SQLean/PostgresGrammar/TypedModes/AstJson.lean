import Lean
import SQLean.AdvancedSyntax

namespace SQLean.PostgresGrammar.TypedModes
open Advanced Lean

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/- The metadata enums derive their standard Lean JSON encodings. Query nodes
use named fields so consumers can distinguish recursive terms directly. -/

deriving instance ToJson for SQLean.Value, SQLean.BinOp, SQLean.UnOp, SQLean.JoinKind, SQLean.AggregateFn

deriving instance ToJson for Advanced.IntervalFields, Advanced.SubstringForm, Advanced.NormalForm, Advanced.JsonTestKind
deriving instance ToJson for Advanced.JsonKeyClause, Advanced.ContextValue, Advanced.NamedArgumentNotation, Advanced.TypeName
deriving instance ToJson for Advanced.DataType, Advanced.ObjectTypeName, Advanced.CycleConstant, Advanced.CTESearch
deriving instance ToJson for Advanced.CTECycle, Advanced.CTEOptions, Advanced.FunctionResultColumn, Advanced.FunctionTable
deriving instance ToJson for Advanced.JsonFormat, Advanced.JsonReturning, Advanced.JsonPairNotation, Advanced.JsonConstructor
deriving instance ToJson for Advanced.XmlPassing, Advanced.XmlColumnOption, Advanced.XmlTableColumn, Advanced.XmlTableSpec
deriving instance ToJson for Advanced.XmlStandalone, Advanced.XmlForm, Advanced.WindowColumn, Advanced.WindowSort
deriving instance ToJson for Advanced.RowNumberWindow, Advanced.WindowMode, Advanced.FrameBound, Advanced.WindowExclusion
deriving instance ToJson for Advanced.WindowFrame, Advanced.WindowFn, Advanced.WindowApplication, Advanced.ExpressionOperator
deriving instance ToJson for Advanced.SortDirection, Advanced.WindowSortClause, Advanced.WindowSpecification, Advanced.NamedWindow
deriving instance ToJson for Advanced.WindowInvocation, Advanced.AggregateCallStyle, Advanced.GroupingForm, Advanced.JsonAggregateForm
deriving instance ToJson for Advanced.ArrayQuantifier, Advanced.PgScalarForm, Advanced.Parameter, Advanced.SetOp
deriving instance ToJson for Advanced.ComparisonOp, Advanced.JsonAccessOp, Advanced.JsonExistenceOp, Advanced.LockStrength
deriving instance ToJson for Advanced.LockWaitPolicy, Advanced.LockingClause, Advanced.RangeDecoration

private def node (tag : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("constructor",toJson tag) :: fields)

/- JSON follows the typed syntax, with constructor-specific named operands.
The recursive serializers descend into strict subterms of the query AST. -/
mutual
  private def encodeExpr (value : Advanced.Expr) : Json :=
    match value with
    | .rowNumber window => node "rowNumber" [
        ("window", toJson window)]
    | .literal value => node "literal" [
        ("value", toJson value)]
    | .null => node "null"
    | .setToDefault => node "setToDefault"
    | .contextValue value => node "contextValue" [
        ("value", toJson value)]
    | .decimal lexeme => node "decimal" [
        ("lexeme", toJson lexeme)]
    | .parameter parameter => node "parameter" [
        ("parameter", toJson parameter)]
    | .column qualifier name schema => node "column" [
        ("qualifier", toJson qualifier),
        ("name", toJson name),
        ("schema", toJson schema)]
    | .binary op left right => node "binary" [
        ("op", toJson op),
        ("left", encodeExpr left),
        ("right", encodeExpr right)]
    | .concat left right => node "concat" [
        ("left", encodeExpr left),
        ("right", encodeExpr right)]
    | .unary op arg => node "unary" [
        ("op", toJson op),
        ("arg", encodeExpr arg)]
    | .countAll => node "countAll"
    | .aggregate fn arg distinct => node "aggregate" [
        ("fn", toJson fn),
        ("arg", encodeExpr arg),
        ("distinct", toJson distinct)]
    | .fieldSelect base fieldName => node "fieldSelect" [
        ("base", encodeExpr base),
        ("fieldName", toJson fieldName)]
    | .isNull arg negated => node "isNull" [
        ("arg", encodeExpr arg),
        ("negated", toJson negated)]
    | .distinctFrom left right negated => node "distinctFrom" [
        ("left", encodeExpr left),
        ("right", encodeExpr right),
        ("negated", toJson negated)]
    | .pattern arg pattern insensitive => node "pattern" [
        ("arg", encodeExpr arg),
        ("pattern", encodeExpr pattern),
        ("insensitive", toJson insensitive)]
    | .regex arg pattern insensitive negated => node "regex" [
        ("arg", encodeExpr arg),
        ("pattern", encodeExpr pattern),
        ("insensitive", toJson insensitive),
        ("negated", toJson negated)]
    | .jsonAccess op arg key => node "jsonAccess" [
        ("op", toJson op),
        ("arg", encodeExpr arg),
        ("key", encodeExpr key)]
    | .jsonExistence op arg keys => node "jsonExistence" [
        ("op", toJson op),
        ("arg", encodeExpr arg),
        ("keys", encodeExpr keys)]
    | .containment left right containedBy => node "containment" [
        ("left", encodeExpr left),
        ("right", encodeExpr right),
        ("containedBy", toJson containedBy)]
    | .overlap left right => node "overlap" [
        ("left", encodeExpr left),
        ("right", encodeExpr right)]
    | .extract field arg => node "extract" [
        ("field", toJson field),
        ("arg", encodeExpr arg)]
    | .pgScalar form args => node "pgScalar" [
        ("form", toJson form),
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .substring form args => node "substring" [
        ("form", toJson form),
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .cast arg target => node "cast" [
        ("arg", encodeExpr arg),
        ("target", toJson target)]
    | .collate arg name => node "collate" [
        ("arg", encodeExpr arg),
        ("name", toJson name)]
    | .array elements => node "array" [
        ("elements", toJson (elements.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .row elements => node "row" [
        ("elements", toJson (elements.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .quantifiedComparison op quantifier left right => node "quantifiedComparison" [
        ("op", toJson op),
        ("quantifier", toJson quantifier),
        ("left", encodeExpr left),
        ("right", encodeExpr right)]
    | .subscript base indices => node "subscript" [
        ("base", encodeExpr base),
        ("indices", toJson (indices.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeSubscript e.val))]
    | .call name args => node "call" [
        ("name", toJson name),
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .namedCall name args => node "namedCall" [
        ("name", toJson name),
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeCallArgument e.val))]
    | .caseExpr operand branches otherwise => node "caseExpr" [
        ("operand", (match _h : operand with | none => Json.null | some y => encodeExpr y)),
        ("branches", toJson (branches.attach.map fun (e : {x : Advanced.Expr × Advanced.Expr // x ∈ branches}) =>
          have := List.sizeOf_lt_of_mem e.property
          have : sizeOf e.val.1 < sizeOf e.val := by cases e.val; simp; omega
          have : sizeOf e.val.2 < sizeOf e.val := by cases e.val; simp; omega
          (encodeExpr e.val.1,encodeExpr e.val.2))),
        ("otherwise", (match _h : otherwise with | none => Json.null | some y => encodeExpr y))]
    | .coalesce args => node "coalesce" [
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .nullIf left right => node "nullIf" [
        ("left", encodeExpr left),
        ("right", encodeExpr right)]
    | .greatest args => node "greatest" [
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .least args => node "least" [
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .filteredAggregate aggregate predicate => node "filteredAggregate" [
        ("aggregate", encodeExpr aggregate),
        ("predicate", encodeExpr predicate)]
    | .inList arg «values» => node "inList" [
        ("arg", encodeExpr arg),
        ("values", toJson («values».attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .between arg lower upper negated => node "between" [
        ("arg", encodeExpr arg),
        ("lower", encodeExpr lower),
        ("upper", encodeExpr upper),
        ("negated", toJson negated)]
    | .quantifiedQuery op quantifier arg query => node "quantifiedQuery" [
        ("op", toJson op),
        ("quantifier", toJson quantifier),
        ("arg", encodeExpr arg),
        ("query", encodeQuery query)]
    | .inQuery arg query => node "inQuery" [
        ("arg", encodeExpr arg),
        ("query", encodeQuery query)]
    | .exists query => node "exists" [
        ("query", encodeQuery query)]
    | .scalarQuery query => node "scalarQuery" [
        ("query", encodeQuery query)]
    | .arrayQuery query => node "arrayQuery" [
        ("query", encodeQuery query)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeCallArgument (value : Advanced.CallArgument) : Json :=
    match value with
    | .positional value => node "positional" [
        ("value", encodeExpr value)]
    | .named name value spelling => node "named" [
        ("name", toJson name),
        ("value", encodeExpr value),
        ("spelling", toJson spelling)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeSubscript (value : Advanced.Subscript) : Json :=
    match value with
    | .index expr => node "index" [
        ("expr", encodeExpr expr)]
    | .slice lower upper => node "slice" [
        ("lower", (match _h : lower with | none => Json.null | some y => encodeExpr y)),
        ("upper", (match _h : upper with | none => Json.null | some y => encodeExpr y))]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeSelectItem (value : Advanced.SelectItem) : Json :=
    match value with
    | .all qualifier schema => node "all" [
        ("qualifier", toJson qualifier),
        ("schema", toJson schema)]
    | .expression expr «alias» => node "expression" [
        ("expr", encodeExpr expr),
        ("alias", toJson «alias»)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeOrderBy (value : Advanced.OrderBy) : Json :=
    match value with
    | ⟨expr,direction,nullsFirst⟩ => node "OrderBy" [
        ("expr", encodeExpr expr),
        ("direction", toJson direction),
        ("nullsFirst", toJson nullsFirst)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeJoinCondition (value : Advanced.JoinCondition) : Json :=
    match value with
    | .none => node "none"
    | .on expr => node "on" [
        ("expr", encodeExpr expr)]
    | .using columns => node "using" [
        ("columns", toJson columns)]
    | .natural => node "natural"
    | .comma => node "comma"
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeFrom (value : Advanced.From) : Json :=
    match value with
    | .decorated base modifier arguments => node "decorated" [
        ("base", encodeFrom base),
        ("modifier", toJson modifier),
        ("arguments", toJson (arguments.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .table name «alias» columns schema => node "table" [
        ("name", toJson name),
        ("alias", toJson «alias»),
        ("columns", toJson columns),
        ("schema", toJson schema)]
    | .xmlTable spec args «alias» columns lateral => node "xmlTable" [
        ("spec", toJson spec),
        ("args", toJson (args.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val)),
        ("alias", toJson «alias»),
        ("columns", toJson columns),
        ("lateral", toJson lateral)]
    | .functionTable spec calls => node "functionTable" [
        ("spec", toJson spec),
        ("calls", toJson (calls.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .rangeFunction call «alias» columns lateral ordinality => node "rangeFunction" [
        ("call", encodeExpr call),
        ("alias", toJson «alias»),
        ("columns", toJson columns),
        ("lateral", toJson lateral),
        ("ordinality", toJson ordinality)]
    | .derivedAnonymous query lateral => node "derivedAnonymous" [
        ("query", encodeQuery query),
        ("lateral", toJson lateral)]
    | .derived query «alias» columns lateral => node "derived" [
        ("query", encodeQuery query),
        ("alias", toJson «alias»),
        ("columns", toJson columns),
        ("lateral", toJson lateral)]
    | .join kind left right condition => node "join" [
        ("kind", toJson kind),
        ("left", encodeFrom left),
        ("right", encodeFrom right),
        ("condition", encodeJoinCondition condition)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeSelect (value : Advanced.Select) : Json :=
    match value with
    | ⟨items,source,whereClause,groupBy,having,distinct,distinctOn⟩ => node "Select" [
        ("items", toJson (items.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeSelectItem e.val)),
        ("source", (match _h : source with | none => Json.null | some y => encodeFrom y)),
        ("whereClause", (match _h : whereClause with | none => Json.null | some y => encodeExpr y)),
        ("groupBy", toJson (groupBy.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val)),
        ("having", (match _h : having with | none => Json.null | some y => encodeExpr y)),
        ("distinct", toJson distinct),
        ("distinctOn", toJson (distinctOn.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeQueryBody (value : Advanced.QueryBody) : Json :=
    match value with
    | .fetchWithTies ordered => node "fetchWithTies" [
        ("ordered", encodeQuery ordered)]
    | .namedWindows «select» declarations arguments => node "namedWindows" [
        ("select", encodeSelect «select»),
        ("declarations", toJson declarations),
        ("arguments", toJson (arguments.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .values rows => node "values" [
        ("rows", toJson (rows.attach.map fun row => have := List.sizeOf_lt_of_mem row.property; row.val.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeExpr e.val))]
    | .select «select» => node "select" [
        ("select", encodeSelect «select»)]
    | .set op all left right => node "set" [
        ("op", toJson op),
        ("all", toJson all),
        ("left", encodeQuery left),
        ("right", encodeQuery right)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeQuery (value : Advanced.Query) : Json :=
    match value with
    | ⟨body,ctes,recursive,orderBy,limit,offset,locking,offsetFirst⟩ => node "Query" [
        ("body", encodeQueryBody body),
        ("ctes", toJson (ctes.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeCTE e.val)),
        ("recursive", toJson recursive),
        ("orderBy", toJson (orderBy.attach.map fun e => have := List.sizeOf_lt_of_mem e.property; encodeOrderBy e.val)),
        ("limit", (match _h : limit with | none => Json.null | some y => encodeExpr y)),
        ("offset", (match _h : offset with | none => Json.null | some y => encodeExpr y)),
        ("locking", toJson locking),
        ("offsetFirst", toJson offsetFirst)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

  private def encodeCTE (value : Advanced.CTE) : Json :=
    match value with
    | ⟨name,query,columns,options⟩ => node "CTE" [
        ("name", toJson name),
        ("query", encodeQuery query),
        ("columns", toJson columns),
        ("options", toJson options)]
  termination_by sizeOf value
  decreasing_by all_goals (simp_all <;> omega)

end

instance : ToJson Advanced.Expr := ⟨encodeExpr⟩
instance : ToJson Advanced.CallArgument := ⟨encodeCallArgument⟩
instance : ToJson Advanced.Subscript := ⟨encodeSubscript⟩
instance : ToJson Advanced.SelectItem := ⟨encodeSelectItem⟩
instance : ToJson Advanced.OrderBy := ⟨encodeOrderBy⟩
instance : ToJson Advanced.JoinCondition := ⟨encodeJoinCondition⟩
instance : ToJson Advanced.From := ⟨encodeFrom⟩
instance : ToJson Advanced.Select := ⟨encodeSelect⟩
instance : ToJson Advanced.QueryBody := ⟨encodeQueryBody⟩
instance : ToJson Advanced.Query := ⟨encodeQuery⟩
instance : ToJson Advanced.CTE := ⟨encodeCTE⟩

deriving instance ToJson for Advanced.RoutineTargetType, Advanced.RoutineNameStep

end SQLean.PostgresGrammar.TypedModes
