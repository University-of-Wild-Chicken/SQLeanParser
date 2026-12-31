import SQLean.RenderContract.ValuesPreservation
import SQLean.RenderContract.LabelPreservation
import SQLean.RenderContract.RecursionPreservation
import SQLean.SelectContract.Spec

namespace SQLean.RenderContract
open Advanced SelectContract
set_option maxHeartbeats 1000000

private theorem rawNullCount_translated (q : Advanced.Query) :
    rawNullCount q.limit = rawNullCount (translateParameters q).limit := by
  rw [translateParameters]
  cases q.limit with
  | none => simp [rawNullCount]
  | some e => cases e <;> simp [translateExpr, rawNullCount]

@[simp] theorem array_origin_translated (expr : Advanced.Expr) :
    arrayOrigin (translateExpr expr) = arrayOrigin expr := by
  cases expr with
  | cast arg target =>
      simp only [translateExpr, arrayOrigin, array_origin_translated arg]
  | _ => simp only [translateExpr, translateExpr_case, arrayOrigin]
termination_by sizeOf expr
decreasing_by all_goals (simp_all <;> omega)

@[simp] theorem translated_output_name (expr : Advanced.Expr) (alias : Option Name) :
    outputName (translateExpr expr) alias = outputName expr alias := by
  simp only [outputName, output_label_translated]

theorem items_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : ItemsValidCore sq profile params env scope items output uses)
    (small : sizeOf items ≤ ceiling := by simp_all <;> omega) :
    ItemsValidCore sq profile params env scope (items.map translateSelectItem) output
      (uses.map translateParameter) := by
  cases valid with
  | nil => exact ItemsValid.nil
  | expression typed collation labelValid aliasValid tail =>
      simpa only [List.map_cons, translateSelectItem, List.map_append, translated_output_name, projected_collation_translated] using
        ItemsValid.expression (expr_valid_translated_core preserved typed) (expr_collation_valid_translated_core preserved collation) (expr_label_valid_translated_core preserved labelValid) aliasValid (items_valid_translated_core preserved tail)
  | all bindings nonempty tail =>
      simpa only [List.map_cons, translateSelectItem] using ItemsValid.all bindings nonempty (items_valid_translated_core preserved tail)
termination_by sizeOf items
decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega


theorem items_input_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : ItemsInputValidCore sq profile params env scope items output uses)
    (small : sizeOf items ≤ ceiling := by simp_all <;> omega) :
    ItemsInputValidCore sq profile params env scope (items.map translateSelectItem) output
      (uses.map translateParameter) := by
  cases valid with
  | nil => exact .nil
  | expression typed collation labelValid aliasValid tail =>
      simpa only [List.map_cons, translateSelectItem, List.map_append,
        translated_output_name, scalar_input_translated, pending_origin_translated,
        unknown_collation_sort_key_translated] using
        ItemsInputValid.expression (expr_valid_translated_core preserved typed) (expr_collation_valid_translated_core preserved collation) (expr_label_valid_translated_core preserved labelValid) aliasValid (items_input_valid_translated_core preserved tail)
  | all bindings nonempty tail =>
      simpa only [List.map_cons, translateSelectItem] using ItemsInputValid.all bindings nonempty (items_input_valid_translated_core preserved tail)
termination_by sizeOf items
decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega


@[simp] theorem projection_expressions_translated (items : List Advanced.SelectItem) (names : List Name) (name : Name) :
    projectionExpressions (items.map translateSelectItem) names name =
      (projectionExpressions items names name).map translateExpr := by
  induction items generalizing names with
  | nil => rfl
  | cons item items ih =>
    cases names with
    | nil => rfl
    | cons column names =>
      simp [projectionExpressions] at ih
      cases item with
      | all qualifier schema =>
        simpa [projectionExpressions, translateSelectItem] using ih names
      | expression expr alias =>
        by_cases matched : column = name <;>
          simp [projectionExpressions, translateSelectItem, ih, matched]

@[simp] theorem pure_projection_translated (items : List Advanced.SelectItem) :
    pureProjection (items.map translateSelectItem) = pureProjection items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item <;> simp_all [pureProjection, translateSelectItem]

theorem same_output_expressions_translated (same : SameOutputExpressions profile items output name) :
    SameOutputExpressions profile (items.map translateSelectItem) output name := by
  obtain ⟨pure, same⟩ := same
  refine ⟨by simpa using pure, ?_⟩
  rw [projection_expressions_translated]
  cases found : projectionExpressions items (output.map OutputColumn.name) name with
  | nil => simp_all
  | cons first rest =>
    simp only [found] at same
    simp only [List.map_cons]
    intro expr member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    rcases same original present with identical | normalized
    · exact Or.inl (congrArg translateExpr identical)
    · exact Or.inr (by simpa only [unknown_collation_sort_key_translated] using normalized)

theorem predicate_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : PredicateValidCore sq profile params env scope predicate uses)
    (small : sizeOf predicate ≤ ceiling := by simp_all <;> omega) :
    PredicateValidCore sq profile params env scope (predicate.map translateExpr)
      (uses.map translateParameter) := by
  cases valid with
  | absent => exact PredicateValid.absent
  | booleanInput typed collation literal ok =>
      exact .booleanInput (expr_valid_translated_core preserved typed)
        (expr_collation_valid_translated_core preserved collation)
        (by simpa only [function_string_literal_translated] using literal) ok
  | present typed collation boolean =>
      exact PredicateValid.present (expr_valid_translated_core preserved typed) (expr_collation_valid_translated_core preserved collation) boolean

/-- Relation identity and NULL-extension ancestry do not depend on parameter
notation, including for sources outside the independent validity fragment. -/
@[simp] theorem is_range_scalar_translated (expr : Advanced.Expr) :
    isRangeScalar (translateExpr expr) = isRangeScalar expr := by
  cases expr <;> simp only [translateExpr_case, translateExpr, isRangeScalar]
  case pgScalar form _ => cases form <;> rfl

@[simp] theorem range_scalar_name_translated (expr : Advanced.Expr) :
    rangeScalarName? (translateExpr expr) = rangeScalarName? expr := by
  simp only [rangeScalarName?, is_range_scalar_translated, output_label_translated]

@[simp] theorem range_function_name_translated (expr : Advanced.Expr) :
    rangeFunctionName (translateExpr expr) = rangeFunctionName expr := by
  have named : namedFunctionLabel? (translateExpr expr) = namedFunctionLabel? expr := by
    cases expr <;> simp [translateExpr, namedFunctionLabel?]
  simp only [rangeFunctionName, named, range_scalar_name_translated]

@[simp] theorem from_relations_translated (source : Advanced.From) :
    fromRelations (translateSource source) = fromRelations source := by
  cases source with
  | decorated base modif args => cases modif <;> simp only [translateSource, fromRelations, from_relations_translated base]
  | table name alias columns schema => simp only [translateSource, fromRelations]
  | functionTable spec args =>
    cases args <;> simp [fromRelations, range_function_name_translated]
  | xmlTable spec args alias cols lateral => simp only [translateSource, fromRelations]
  | rangeFunction call alias cols lateral ord => simp only [translateSource, fromRelations, rangeFunctionAlias, range_function_name_translated]
  | derivedAnonymous query lateral => simp only [translateSource, fromRelations]
  | derived query alias columns lateral => simp only [translateSource, fromRelations]
  | join kind left right condition =>
      simp only [translateSource, fromRelations,
        from_relations_translated left, from_relations_translated right]
termination_by sizeOf source
decreasing_by all_goals (simp_all <;> omega)

@[simp] theorem source_relations_translated (source : Option Advanced.From) :
    sourceRelations (source.map translateSource) = sourceRelations source := by
  cases source <;> simp [sourceRelations]

@[simp] theorem from_derived_names_translated (source : Advanced.From) :
    fromDerivedNames (translateSource source) = fromDerivedNames source := by
  cases source with
  | decorated base modif args => cases modif <;> simp only [translateSource, fromDerivedNames, from_derived_names_translated base]
  | table name alias columns schema => simp only [translateSource, fromDerivedNames]
  | functionTable spec args => simp only [translateSource, fromDerivedNames]
  | xmlTable spec args alias cols lateral => simp only [translateSource, fromDerivedNames]
  | rangeFunction call alias cols lateral ord => simp only [translateSource, fromDerivedNames]
  | derivedAnonymous query lateral => simp only [translateSource, fromDerivedNames]
  | derived query alias columns lateral => simp only [translateSource, fromDerivedNames]
  | join kind left right condition =>
      simp only [translateSource, fromDerivedNames,
        from_derived_names_translated left, from_derived_names_translated right]
termination_by sizeOf source
decreasing_by all_goals (simp_all <;> omega)

@[simp] theorem source_derived_names_translated (source : Option Advanced.From) :
    sourceDerivedNames (source.map translateSource) = sourceDerivedNames source := by
  cases source <;> simp [sourceDerivedNames]

@[simp] theorem sort_syntax_translated (expr : Advanced.Expr) :
    sortSyntax (translateExpr expr) = sortSyntax expr := by
  cases expr with
  | unary op arg =>
      cases op <;> simp only [translateExpr, sortSyntax]
      rw [sort_syntax_translated arg]
  | _ => simp only [translateExpr, translateExpr_case, sortSyntax]
termination_by sizeOf expr

@[simp] theorem translated_sort_expression (expr : Advanced.Expr) :
    SortExpression (translateExpr expr) ↔ SortExpression expr := by
  unfold SortExpression
  rw [sort_syntax_translated]
  cases expr <;> simp only [translateExpr, translateExpr_case]


theorem sort_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : SortValidCore sq profile params env scope projection output distinct expr uses)
    (small : sizeOf expr ≤ ceiling := by simp_all <;> omega) :
    SortValidCore sq profile params env scope (projection.map translateSelectItem) output distinct (translateExpr expr)
      (uses.map translateParameter) := by
  cases valid with
  | ordinal constant positive inRange orderable =>
      exact SortValid.ordinal (by simpa only [sort_syntax_translated] using constant)
        positive inRange orderable
  | outputName resolved orderable =>
      simpa only [translateExpr, List.map_nil] using SortValid.outputName resolved orderable
  | repeatedName same resolved orderable =>
      simpa only [translateExpr, List.map_nil] using
        SortValid.repeatedName (same_output_expressions_translated same) resolved orderable
  | inputName noOutput ordinary typed orderable =>
      simpa only [translateExpr] using
        SortValid.inputName noOutput ordinary
          (by simpa only [translateExpr] using expr_valid_translated_core preserved typed) orderable
  | expression ordinary typed category orderable =>
      exact SortValid.expression ordinary (expr_valid_translated_core preserved typed)
        ((translated_sort_expression _).mpr category) orderable

theorem sort_collation_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling)
    (valid : SortCollationValidCore sq profile params env scope pending expr)
    (small : sizeOf expr ≤ ceiling := by simp_all <;> omega) :
    SortCollationValidCore sq profile params env scope pending (translateExpr expr) := by
  cases valid with
  | ordinal constant resolved determinate =>
      exact .ordinal (by simpa only [sort_syntax_translated] using constant) resolved determinate
  | outputName resolved determinate =>
      simpa only [translateExpr] using SortCollationValid.outputName resolved determinate
  | inputName noOutput collation determinate =>
      simpa only [translateExpr] using SortCollationValid.inputName noOutput
        (by simpa only [translateExpr] using expr_collation_valid_translated_core preserved collation) determinate
  | expression category collation determinate =>
      exact .expression ((translated_sort_expression _).mpr category)
        (expr_collation_valid_translated_core preserved collation) determinate

theorem orders_collation_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling)
    (valid : OrdersCollationValidCore sq profile params env scope pending orders)
    (small : sizeOf orders ≤ ceiling := by simp_all <;> omega) :
    OrdersCollationValidCore sq profile params env scope pending (orders.map translateOrderBy) := by
  cases valid with
  | nil => exact .nil
  | @cons _ _ _ _ item head tail =>
      cases item
      simpa only [List.map_cons, translateOrderBy] using
        OrdersCollationValid.cons (sort_collation_valid_translated_core preserved head) (orders_collation_valid_translated_core preserved tail)
termination_by sizeOf orders
decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega


@[simp] theorem unknown_sort_key_translated (profile : Profile) (expr : Advanced.Expr) :
    unknownSortKey profile (translateExpr expr) = unknownSortKey profile expr := by
  exact unknown_collation_sort_key_translated profile expr

@[simp] theorem projection_sort_keys_translated (profile : Profile) (items : List Advanced.SelectItem)
    (output : List OutputColumn) :
    projectionSortKeys profile (items.map translateSelectItem) output = projectionSortKeys profile items output := by
  induction items generalizing output with
  | nil => rfl
  | cons item items ih =>
    cases output with
    | nil => rfl
    | cons column output =>
      simp only [projectionSortKeys] at ih
      cases item <;> simp [projectionSortKeys, translateSelectItem, unknown_sort_key_translated, ih]

@[simp] theorem distinct_on_target_translated (pending : List PendingColumn) (expr : Advanced.Expr) :
    distinctOnTarget pending (translateExpr expr) = distinctOnTarget pending expr := by
  unfold distinctOnTarget
  rw [sort_syntax_translated]
  cases sortSyntax expr <;> try rfl
  all_goals cases expr <;> simp only [translateExpr, translateExpr_case]

@[simp] theorem distinct_on_targets_translated (pending : List PendingColumn) (keys : List Advanced.Expr) :
    distinctOnTargets pending (keys.map translateExpr) = distinctOnTargets pending keys := by
  induction keys with
  | nil => rfl
  | cons head tail ih =>
    simp only [distinctOnTargets, List.map_cons, List.mapM_cons, distinct_on_target_translated] at *
    rw [ih]

theorem distinct_on_valid_translated {distinct : Bool} {locking : List Advanced.LockingClause}
    {pending : List PendingColumn} {orders : List Advanced.OrderBy} {keys : List Advanced.Expr}
    (valid : DistinctOnValid distinct locking pending orders keys) :
    DistinctOnValid distinct locking pending (orders.map translateOrderBy) (keys.map translateExpr) := by
  have ordersEq : (orders.map translateOrderBy).map Advanced.OrderBy.expr =
      (orders.map Advanced.OrderBy.expr).map translateExpr := by
    simp [List.map_map, Function.comp_def, translateOrderBy]
  cases keys with
  | nil => rfl
  | cons head tail =>
    simp only [DistinctOnValid, List.map_cons, ordersEq, distinct_on_targets_translated] at *
    rw [← List.map_cons (f := translateExpr), distinct_on_targets_translated]
    exact valid

@[simp] theorem sort_target_index_translated (profile : Profile)
    (keys : List (Name × Option UnknownSortValue)) (resolved : List Nat)
    (expr : Advanced.Expr) :
    sortTargetIndex profile keys resolved (translateExpr expr) =
      sortTargetIndex profile keys resolved expr := by
  unfold sortTargetIndex
  rw [sort_syntax_translated]
  cases sortSyntax expr <;> try rfl
  all_goals cases expr <;> simp only [translateExpr, translateExpr_case,
    unknownSortKey, unknownCollationSortKey, unknown_collation_sort_key_translated]

@[simp] theorem order_sequence_safe_translated (profile : Profile)
    (keys : List (Name × Option UnknownSortValue)) (resolved : List Nat)
    (orders : List Advanced.OrderBy) :
    orderSequenceSafe profile keys resolved (orders.map translateOrderBy) =
      orderSequenceSafe profile keys resolved orders := by
  induction orders generalizing resolved with
  | nil => rfl
  | cons order orders ih =>
    simp only [List.map_cons, orderSequenceSafe, translateOrderBy, sort_target_index_translated, ih]
    cases order.expr <;> simp only [translateExpr, translateExpr_case]

@[simp] theorem order_resolved_indices_translated (profile : Profile)
    (keys : List (Name × Option UnknownSortValue)) (resolved : List Nat)
    (orders : List Advanced.OrderBy) :
    orderResolvedIndices profile keys resolved (orders.map translateOrderBy) =
      orderResolvedIndices profile keys resolved orders := by
  induction orders generalizing resolved with
  | nil => rfl
  | cons order orders ih =>
    simp only [List.map_cons, orderResolvedIndices, translateOrderBy, sort_target_index_translated, ih]

theorem order_sequence_valid_translated (safe : OrderSequenceSafe profile projection output orders) :
    OrderSequenceSafe profile (projection.map translateSelectItem) output (orders.map translateOrderBy) := by
  simpa only [OrderSequenceSafe, pure_projection_translated, projection_sort_keys_translated,
    order_sequence_safe_translated] using safe

theorem sort_list_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : SortListValidCore sq profile params env scope projection output distinct orders uses)
    (small : sizeOf orders ≤ ceiling := by simp_all <;> omega) :
    SortListValidCore sq profile params env scope (projection.map translateSelectItem) output distinct (orders.map translateOrderBy)
      (uses.map translateParameter) := by
  cases valid with
  | nil => exact .nil
  | @cons _ _ _ _ _ _ _ _ item direction head tail =>
      have bound : (translateOrderBy item).direction.stock = true := by simpa only [translateOrderBy] using direction
      cases item
      simpa only [List.map_cons, List.map_append, translateOrderBy] using
        SortListValid.cons (item := translateOrderBy _) bound (by simpa only [translateOrderBy] using sort_valid_translated_core preserved head) (sort_list_valid_translated_core preserved tail)
termination_by sizeOf orders
decreasing_by all_goals subst_vars; all_goals (try simp); all_goals omega


theorem orders_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : OrdersValidCore sq profile params env scope projection output distinct orders uses)
    (small : sizeOf orders ≤ ceiling := by simp_all <;> omega) :
    OrdersValidCore sq profile params env scope (projection.map translateSelectItem) output distinct (orders.map translateOrderBy)
      (uses.map translateParameter) := by
  cases valid with
  | nil => exact .nil
  | checked items sequence =>
    exact .checked (sort_list_valid_translated_core preserved items) (order_sequence_valid_translated sequence)

@[simp] theorem resolve_leaf_inputs_translated (profile : Profile) (distinct : Bool)
    (orders : List Advanced.OrderBy) (columns : List PendingColumn) :
    resolveLeafInputs profile distinct (orders.map translateOrderBy) columns =
      resolveLeafInputs profile distinct orders columns := by
  simp only [resolveLeafInputs, order_resolved_indices_translated]

theorem set_sort_valid_translated (valid : SetSortValid output expr) :
    SetSortValid output (translateExpr expr) := by
  cases valid with
  | ordinal constant positive inRange orderable =>
    exact .ordinal (by simpa using constant) positive inRange orderable
  | outputName resolved orderable =>
    simpa only [translateExpr] using SetSortValid.outputName resolved orderable

theorem set_orders_valid_translated (valid : SetOrdersValid output orders) :
    SetOrdersValid output (orders.map translateOrderBy) := by
  induction valid with
  | nil => exact .nil
  | @cons items item direction head tail ih =>
    have bound : (translateOrderBy item).direction.stock = true := by simpa only [translateOrderBy] using direction
    simpa only [List.map_cons, translateOrderBy] using SetOrdersValid.cons (item := translateOrderBy item) bound (by simpa only [translateOrderBy] using set_sort_valid_translated head) ih

theorem parameter_order_translated (ordered : ParameterOrder uses) :
    ParameterOrder (uses.map translateParameter) := by
  apply Or.inl
  intro parameter member
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  rcases ordered with numbered | anonymous
  · have positive := numbered original present
    cases original with
    | numbered _ => exact positive
    | anonymous _ => exact False.elim positive
  · rw [anonymous] at present
    obtain ⟨index, inRange, rfl⟩ := List.mem_map.mp present
    simp only [translateParameter, NumberedPositive]
    omega

/-- Translation preserves closed pagination typing and its contextual widening. -/
theorem pagination_valid_translated_core
    (preserved : SubqueriesTranslated sq ceiling) (valid : PaginationValidCore sq profile params env bound uses)
    (small : sizeOf bound ≤ ceiling := by simp_all <;> omega) :
    PaginationValidCore sq profile params env (bound.map translateExpr) (uses.map translateParameter) := by
  cases valid with
  | absent => exact .absent
  | int8Input typed collation literal ok =>
      exact .int8Input (expr_valid_translated_core preserved typed)
        (expr_collation_valid_translated_core preserved collation)
        (by simpa only [function_string_literal_translated] using literal) ok
  | present typed collation coercion =>
      exact .present (expr_valid_translated_core preserved typed) (expr_collation_valid_translated_core preserved collation) coercion

theorem pagination_valid_translated (valid : PaginationValid profile params bound uses) :
    PaginationValid profile params (bound.map translateExpr) (uses.map translateParameter) :=
  pagination_valid_translated_core
    (by intro env query output uses small impossible; exact False.elim impossible)
    valid (Nat.le_refl (sizeOf bound))

/-- The local pagination certificate remains useful independently of coverage
for the query body, while parameter identities and occurrence order survive. -/
theorem pagination_bounds_valid_translated
    (valid : PaginationBoundsValid profile params query limitUses offsetUses) :
    PaginationBoundsValid profile params (translateParameters query)
      (limitUses.map translateParameter) (offsetUses.map translateParameter) := by
  cases valid with
  | bounds environment collations limitValid offsetValid =>
      apply PaginationBoundsValid.bounds environment collations
      · have translated := pagination_valid_translated limitValid
        simp only [translateParameters]
        split <;> simp_all
      · have translated := pagination_valid_translated offsetValid
        simp only [translateParameters]
        split <;> simp_all

private theorem closed_subqueries_translated (ceiling : Nat) :
    SubqueriesTranslated NoSubqueries ceiling := by
  intro env query output uses small impossible
  exact False.elim impossible

theorem items_valid_translated (valid : ItemsValid profile params scope items output uses) :
    ItemsValid profile params scope (items.map translateSelectItem) output (uses.map translateParameter) :=
  items_valid_translated_core (closed_subqueries_translated (sizeOf items)) valid

theorem items_input_valid_translated (valid : ItemsInputValid profile params scope items output uses) :
    ItemsInputValid profile params scope (items.map translateSelectItem) output (uses.map translateParameter) :=
  items_input_valid_translated_core (closed_subqueries_translated (sizeOf items)) valid

theorem predicate_valid_translated (valid : PredicateValid profile params scope predicate uses) :
    PredicateValid profile params scope (predicate.map translateExpr) (uses.map translateParameter) :=
  predicate_valid_translated_core (closed_subqueries_translated (sizeOf predicate)) valid

theorem sort_valid_translated (valid : SortValid profile params scope projection output distinct expr uses) :
    SortValid profile params scope (projection.map translateSelectItem) output distinct (translateExpr expr)
      (uses.map translateParameter) :=
  sort_valid_translated_core (closed_subqueries_translated (sizeOf expr)) valid

theorem sort_collation_valid_translated (valid : SortCollationValid profile params scope pending expr) :
    SortCollationValid profile params scope pending (translateExpr expr) :=
  sort_collation_valid_translated_core (closed_subqueries_translated (sizeOf expr)) valid

theorem orders_collation_valid_translated (valid : OrdersCollationValid profile params scope pending orders) :
    OrdersCollationValid profile params scope pending (orders.map translateOrderBy) :=
  orders_collation_valid_translated_core (closed_subqueries_translated (sizeOf orders)) valid

theorem sort_list_valid_translated (valid : SortListValid profile params scope projection output distinct orders uses) :
    SortListValid profile params scope (projection.map translateSelectItem) output distinct
      (orders.map translateOrderBy) (uses.map translateParameter) :=
  sort_list_valid_translated_core (closed_subqueries_translated (sizeOf orders)) valid

theorem orders_valid_translated (valid : OrdersValid profile params scope projection output distinct orders uses) :
    OrdersValid profile params scope (projection.map translateSelectItem) output distinct
      (orders.map translateOrderBy) (uses.map translateParameter) :=
  orders_valid_translated_core (closed_subqueries_translated (sizeOf orders)) valid

/- Source transport below preserves the exact scope, including namespace
identity, aliases, order and NULL-extension flags. Locking premises therefore
remain the same propositions; no name is re-resolved after translation. -/

@[simp] theorem without_with_translated (query : Advanced.Query) :
    withoutWith (translateParameters query) = translateParameters (withoutWith query) := by
  cases query
  simp [withoutWith, translateParameters]


private theorem translated_query_ctes (query : Advanced.Query) :
    (translateParameters query).ctes = query.ctes.map translateCTE := by
  rw [translateParameters]
  simp only [List.attach_map_val]

private theorem translated_query_recursive (query : Advanced.Query) :
    (translateParameters query).recursive = query.recursive := by
  rw [translateParameters]

private theorem translated_cte_query (cte : Advanced.CTE) :
    (translateCTE cte).query = translateParameters cte.query := by rw [translateCTE]
private theorem translated_cte_name (cte : Advanced.CTE) :
    (translateCTE cte).name = cte.name := by rw [translateCTE]
private theorem translated_cte_options (cte : Advanced.CTE) :
    (translateCTE cte).options = cte.options := by rw [translateCTE]
private theorem translated_cte_columns (cte : Advanced.CTE) :
    (translateCTE cte).columns = cte.columns := by rw [translateCTE]

private theorem cte_names_valid_translated (ctes : List Advanced.CTE)
    (valid : CTENamesValid ctes) : CTENamesValid (ctes.map translateCTE) := by
  simpa only [CTENamesValid, recursive_cte_names_translated, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, translated_cte_name] using valid

private theorem query_ctes_size_lt (query : Advanced.Query) :
    sizeOf query.ctes < sizeOf query := by cases query; simp; omega

private theorem without_with_size_lt (query : Advanced.Query) (nonempty : query.ctes ≠ []) :
    sizeOf (withoutWith query) < sizeOf query := by
  cases query with
  | mk body ctes recursive orderBy limit offset locking offsetFirst =>
    cases ctes with
    | nil => exact False.elim (nonempty rfl)
    | cons head tail => cases head; simp [withoutWith]; omega


@[simp] theorem contains_xml_table_translated (src : Advanced.From) :
    containsXmlTable (translateSource src) = containsXmlTable src := by
  cases src <;> simp only [translateSource,containsXmlTable]
  case decorated base _ _ => exact contains_xml_table_translated base
  case join k l r c => rw [contains_xml_table_translated l,contains_xml_table_translated r]
termination_by sizeOf src
decreasing_by all_goals (simp_all <;> omega)

@[simp] theorem independent_join_right_translated (src : Advanced.From) :
    independentJoinRight (translateSource src) = independentJoinRight src := by
  cases src <;> simp only [translateSource,independentJoinRight,contains_xml_table_translated]

private theorem traversal_range_translated (name : Name) (src : Advanced.From) :
    traversalRange name (translateSource src) = traversalRange name src := by
  cases src with
  | join kind left right cond =>
    simp only [translateSource, traversalRange, traversal_range_translated name left, traversal_range_translated name right]
  | _ => simp only [translateSource, traversalRange]
termination_by sizeOf src
decreasing_by all_goals simp <;> omega

private theorem traversal_leaf_translated (q : Advanced.Query) :
    traversalLeaf (translateParameters q) = traversalLeaf q := by
  cases q with
  | mk body _ _ _ _ _ _ _ => cases body <;> simp only [traversalLeaf, translateParameters, translateQueryBody]

private theorem traversal_range_named_translated (n : Name) (q : Advanced.Query) :
    traversalRangeNamed n (translateParameters q) = traversalRangeNamed n q := by
  cases q with
  | mk body _ _ _ _ _ _ _ =>
    cases body <;> simp only [traversalRangeNamed, translateParameters, translateQueryBody]
    case select s =>
      cases s with
      | mk items src w g h d ds => cases src <;> simp only [translateSelect, Option.any, traversal_range_translated]

private theorem traversal_operands_translated (opts : CTEOptions) (name : Name) (l r : Advanced.Query) :
    traversalOperands opts name (translateParameters l) (translateParameters r) = traversalOperands opts name l r := by
  simp only [traversalOperands, traversalShape, traversal_leaf_translated, traversal_range_named_translated,
    translated_query_ctes, recursive_cte_names_translated]

theorem table_calls_valid_translated (w : TableCallsValid profile params scope es inputs uses) :
    TableCallsValid profile params scope (es.map translateExpr) inputs (uses.map translateParameter) := by
  induction w with
  | nil => exact .nil
  | pathQuery callee typed cs shape _ ih =>
    simp only [List.map_cons, translateExpr, List.attach_map_val, List.map_append]
    exact TableCallsValid.pathQuery callee (expr_list_valid_translated typed)
      (expr_collation_list_valid_translated cs)
      (by simpa only [scalar_inputs_translated, pg_string_literals_translated, List.map_map, Function.comp_def, pg_string_literal_translated] using shape) ih
  | pathNamed callee typed cs shape _ ih =>
    simp only [List.map_cons, translateExpr, List.attach_map_val, List.map_append]
    apply TableCallsValid.pathNamed callee
      (by simpa only [translated_call_expressions] using expr_list_valid_translated typed)
      (by simpa only [translated_call_expressions] using expr_collation_list_valid_translated cs)
      _ ih
    simpa only [translated_call_names, translated_call_expressions, scalar_inputs_translated,
      pg_string_literals_translated] using shape
  | cons typed cs _ ih =>
    simpa only [List.map_cons, translateExpr, List.attach_map_val, List.map_append,
      scalar_inputs_translated, function_string_literals_translated] using
      TableCallsValid.cons (expr_list_valid_translated typed) (expr_collation_list_valid_translated cs) ih
  | scalar name typed coll _ ih =>
    simpa only [List.map_cons, List.map_append, projected_collation_translated] using
      TableCallsValid.scalar (name := (range_scalar_name_translated _).trans name)
        (expr_valid_translated typed) (expr_collation_valid_translated coll) ih

theorem xml_table_valid_translated (w : XmlTableValid profile params outerScope spec args alias names scope uses) :
    XmlTableValid profile params outerScope spec (args.map translateExpr) alias names scope (uses.map translateParameter) := by
  obtain ⟨⟨_,_,_,typed,cs,shape⟩⟩ := w
  exact ⟨⟨_,_,_,expr_list_valid_translated typed,expr_collation_list_valid_translated cs,
    by simpa only [scalar_inputs_translated,pg_string_literals_translated] using shape⟩⟩

theorem xml_tail_translated (route : XmlTail l r earlier x) :
    XmlTail (translateSource l) (translateSource r) (translateSource earlier) (translateSource x) := by
  induction route with
  | last => simp only [translateSource]; exact .last
  | nested _ ih =>
    simp only [translateSource,translateJoinCondition] at ih ⊢
    exact .nested ih

/-- A comma derivation first visits its ordinary product with the same
tree size. The second component decreases exactly on that step. -/
private def listPhase : Option Advanced.From → Fin 2
  | some (.join _ _ _ .comma) => 1
  | _ => 0

set_option maxHeartbeats 3000000 in
mutual
  /-- The complete source derivation survives translation: ON predicates retain
  their child scope, outer joins retain exact output nullability, USING/NATURAL
  retain both qualified order and merged row order, and occurrences remain in
  left-source, right-source, ON order. Implicit key comparisons add no parameters. -/
  theorem source_valid_translated (valid : SourceValid profile catalog params env source scope uses) :
      SourceValid profile catalog params env (source.map translateSource) scope
        (uses.map translateParameter) := by
    have preserved : SubqueriesTranslated (QueryValid profile catalog params) (sizeOf source) := by
      intro childEnv child childOutput childUses smaller childValid
      exact query_valid_translated childValid
    cases valid with
    | empty => exact SourceValid.empty
    | joinAlias bound plain good aliases =>
      simp only [Option.map_some, translateSource]
      exact .joinAlias (by simpa only [Option.map_some, translateSource] using source_valid_translated bound)
        plain good aliases
    | usingAlias bound fresh =>
      simpa [translateSource,translateJoinCondition] using SourceValid.usingAlias
        (by simpa [translateSource,translateJoinCondition] using source_valid_translated bound) fresh
    | inheritance bound =>
      simpa [translateSource] using SourceValid.inheritance (by simpa [translateSource] using source_valid_translated bound)
    | table unshadowed present sameName aliasValid columns =>
        simpa only [Option.map_some, translateSource, List.map_nil] using
          SourceValid.table unshadowed present sameName aliasValid columns
    | tableRenamed unshadowed present resolved aliasValid columns aliasesValid =>
        simpa only [Option.map_some, translateSource, List.map_nil] using
          SourceValid.tableRenamed unshadowed present resolved aliasValid columns aliasesValid
    | cte resolved aliasValid columnsValid aliasRequired =>
        simpa only [Option.map_some, translateSource, List.map_nil] using
          SourceValid.cte resolved aliasValid columnsValid aliasRequired
    | comma product =>
        simp only [Option.map_some, translateSource, translateJoinCondition]
        exact .comma (by simpa only [Option.map_some, translateSource, translateJoinCondition] using
          source_valid_translated product)
    | cross leftValid rightValid namespaces =>
        simpa only [Option.map_some, translateSource, translateJoinCondition, List.map_append] using
          SourceValid.cross (source_valid_translated leftValid) (source_valid_translated rightValid)
            ⟨namespaces.1,by simpa only [independent_join_right_translated] using namespaces.2⟩
    | on leftValid rightValid namespaces kindValid condition =>
        simpa only [Option.map_some, translateSource, translateJoinCondition, List.map_append] using
          SourceValid.on (source_valid_translated leftValid) (source_valid_translated rightValid)
            ⟨namespaces.1,by simpa only [independent_join_right_translated] using namespaces.2⟩
            kindValid (predicate_valid_translated_core preserved condition)
    | «using» leftValid rightValid namespaces kindValid nonempty unique keysValid =>
        simpa only [Option.map_some, translateSource, translateJoinCondition, List.map_append] using
          SourceValid.using (source_valid_translated leftValid) (source_valid_translated rightValid)
            ⟨namespaces.1,by simpa only [independent_join_right_translated] using namespaces.2⟩
            kindValid nonempty unique keysValid
    | natural leftValid rightValid namespaces kindValid unique keysValid =>
        simpa only [Option.map_some, translateSource, translateJoinCondition, List.map_append] using
          SourceValid.natural (source_valid_translated leftValid) (source_valid_translated rightValid)
            ⟨namespaces.1,by simpa only [independent_join_right_translated] using namespaces.2⟩
            kindValid unique keysValid
    | xmlTable derived =>
        simpa only [Option.map_some,translateSource,List.attach_map_val] using SourceValid.xmlTable (xml_table_valid_translated derived)
    | xmlTableNested tail preceding derived aliases =>
        have smaller := tail.smaller
        have moved := xml_tail_translated tail
        simp only [translateSource,List.attach_map_val] at moved
        have prior := source_valid_translated preceding
        simp only [Option.map_some] at prior
        simpa only [Option.map_some,translateSource,translateJoinCondition,List.map_append] using
          SourceValid.xmlTableNested moved prior (xml_table_valid_translated derived) aliases
    | xmlTableCross left derived aliases =>
        simpa only [Option.map_some,translateSource,translateJoinCondition,List.attach_map_val,List.map_append] using
          SourceValid.xmlTableCross (source_valid_translated left) (xml_table_valid_translated derived) aliases
    | functionTableCross left calls shape aliases =>
      simpa only [Option.map_some,translateSource,List.attach_map_val,translateJoinCondition,List.map_append] using
        SourceValid.functionTableCross (source_valid_translated left) (table_calls_valid_translated calls) shape aliases
    | functionSingleCross left calls shape aliases =>
      simpa only [Option.map_some,translateSource,translateJoinCondition,List.map_append] using
        SourceValid.functionSingleCross (source_valid_translated left)
          (by simpa only [List.map_cons,List.map_nil] using table_calls_valid_translated calls) shape aliases
    | functionTable calls shape =>
      simpa only [Option.map_some,translateSource,List.attach_map_val] using
        SourceValid.functionTable (table_calls_valid_translated calls) shape
    | functionSingle call shape =>
      simpa only [Option.map_some,translateSource,List.map_cons,List.map_nil] using
        SourceValid.functionSingle (by simpa only [List.map_cons,List.map_nil] using table_calls_valid_translated call) shape
    | series builtin args colls overload output =>
        simpa only [Option.map_some, translateSource, translateExpr, List.attach_map_val] using
          SourceValid.series builtin (expr_list_valid_translated args) (expr_collation_list_valid_translated colls) overload output
    | derivedAnonymous queryValid nonLateral =>
        simpa only [Option.map_some, translateSource] using
          SourceValid.derivedAnonymous (query_valid_translated queryValid) nonLateral
    | derived queryValid aliasValid columnsValid nonLateral =>
        simpa only [Option.map_some, translateSource] using
          SourceValid.derived (query_valid_translated queryValid) aliasValid columnsValid nonLateral
  termination_by 2 * sizeOf source + (listPhase source).val
  decreasing_by
    all_goals simp_wf
    all_goals first | omega | simp [listPhase] at * <;> omega

  /-- Every internal query derivation retains its complete occurrence list,
  including recursively nested derived sources. No child restarts numbering. -/
  theorem query_valid_translated
      (valid : QueryValid profile catalog params env query output uses) :
      QueryValid profile catalog params env (translateParameters query) output
        (uses.map translateParameter) := by
    have preserved : SubqueriesTranslated (QueryValid profile catalog params) (sizeOf query) := by
      intro childEnv child childOutput childUses smaller childValid
      exact query_valid_translated childValid
    cases valid with
    | inertWindows inert child =>
        have transferred := query_valid_translated child
        rw [translateParameters] at transferred ⊢
        simp only [translate_window_body,List.map_nil] at *
        apply QueryValid.inertWindows inert
        simpa only [translateQueryBody] using transferred
    | @fetchTies _ q _ _ sorted count nonNull locks child =>
        rw [translate_fetch_query]
        apply QueryValid.fetchTies (q := translateParameters q)
        · rw [translateParameters]; simpa using sorted
        · rw [translateParameters]; cases eq : q.limit <;> simp_all
        · rw [← rawNullCount_translated]; exact nonNull
        · rw [translateParameters]; exact locks
        · exact query_valid_translated child
    | @basic ctes env visible cteUses scope sourceUses output selectUses pending whereUses orderBy orderUses limit limitUses
        offset offsetUses locking offsetFirst select names definitions source items inputs targets distinctComparable distinctCollations
        predicate orders orderCollations limitValid offsetValid lockingValid noGrouping noHaving distinctOn =>
      have itemSize : sizeOf select.items < sizeOf select := by cases select; simp; omega
      have whereSize : sizeOf select.whereClause < sizeOf select := by cases select; simp; omega
      cases offsetFirst <;>
        simp only [translateParameters, translateQueryBody, List.attach_map_val,
          Bool.false_eq_true, ↓reduceIte, List.map_append]
      all_goals
        apply QueryValid.basic (pending := pending)
        · simpa [CTENamesValid, List.map_map, Function.comp_def, translateCTE] using names
        · simpa only [List.attach_map_val] using ctes_valid_translated definitions
        · have translated := source_valid_translated source
          simp only [translateSelect]
          cases relation : select.source <;> simpa [relation] using translated
        · simpa only [translateSelect, List.attach_map_val] using items_valid_translated_core preserved items
        · simpa only [translateSelect, List.attach_map_val] using items_input_valid_translated_core preserved inputs
        · simpa [translateSelect] using targets
        · simpa only [translateSelect] using distinctComparable
        · simpa only [translateSelect] using distinctCollations
        · have translated := predicate_valid_translated_core preserved predicate
          simp only [translateSelect]
          cases condition : select.whereClause <;> simpa [condition] using translated
        · simpa only [translateSelect, List.attach_map_val] using orders_valid_translated_core preserved orders
        · exact orders_collation_valid_translated_core preserved orderCollations
        · have translated := pagination_valid_translated_core preserved limitValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
        · have translated := pagination_valid_translated_core preserved offsetValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
        · simpa only [translateSelect] using lockingValid
        · simp only [translateSelect, List.attach_map_val, noGrouping, List.map_nil]
        · simp only [translateSelect]
          split <;> simp_all
        · simpa only [translateSelect, List.attach_map_val] using distinct_on_valid_translated distinctOn
    | @values ctes env visible cteUses rows cells rowUses output orderBy limit limitUses offset offsetUses offsetFirst
        names definitions shape cellsValid columns nonempty orders limitValid offsetValid =>
      cases offsetFirst <;>
        simp only [translateParameters, translate_values_body, List.attach_map_val,
          Bool.false_eq_true, ↓reduceIte, List.map_append]
      all_goals
        apply QueryValid.values (cells := cells)
        · simpa [CTENamesValid, List.map_map, Function.comp_def, translateCTE] using names
        · exact ctes_valid_translated definitions
        · simpa only [values_shape_translated] using shape
        · exact values_rows_valid_translated_core preserved cellsValid
        · exact columns
        · exact nonempty
        · exact set_orders_valid_translated orders
        · have translated := pagination_valid_translated_core preserved limitValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
        · have translated := pagination_valid_translated_core preserved offsetValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
    | @set ctes env visible cteUses left leftInputs leftUses right rightInputs rightUses op all output
        orderBy limit limitUses offset offsetUses offsetFirst names definitions leftValid rightValid
        leftUnlocked rightUnlocked columns orders limitValid offsetValid =>
      cases offsetFirst <;>
        simp only [translateParameters, translateQueryBody, List.attach_map_val,
          Bool.false_eq_true, ↓reduceIte, List.map_append]
      all_goals
        apply QueryValid.set
        · simpa [CTENamesValid, List.map_map, Function.comp_def, translateCTE] using names
        · exact ctes_valid_translated definitions
        · simpa only [translateParameters, List.attach_map_val] using set_operand_valid_translated leftValid
        · simpa only [translateParameters, List.attach_map_val] using set_operand_valid_translated rightValid
        · simpa only [translateParameters] using leftUnlocked
        · simpa only [translateParameters] using rightUnlocked
        · exact columns
        · exact set_orders_valid_translated orders
        · have translated := pagination_valid_translated_core preserved limitValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
        · have translated := pagination_valid_translated_core preserved offsetValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
    | @recursiveWith env visible cteUses query output bodyUses nonemptyDefinitions names recursiveFlag definitions body =>
      simp only [List.map_append]
      apply QueryValid.recursiveWith
      · rw [translated_query_ctes]
        intro empty
        exact nonemptyDefinitions (List.map_eq_nil_iff.mp empty)
      · rw [translated_query_ctes]
        exact cte_names_valid_translated _ names
      · simpa only [translated_query_recursive] using recursiveFlag
      · simpa only [translated_query_ctes, recursive_outer_env_translated] using
          recursive_ctes_valid_translated definitions
      · simpa only [without_with_translated] using query_valid_translated body
  termination_by 2 * sizeOf query
  decreasing_by
    all_goals (try have withoutSize := without_with_size_lt _ nonemptyDefinitions)
    all_goals (try have ctesSize := query_ctes_size_lt query)
    all_goals subst_vars
    all_goals (try cases select) <;> (try cases query) <;> (try simp at withoutSize) <;> (try simp at smaller) <;> simp <;> omega

  theorem set_operand_valid_translated
      (valid : SetOperandValid profile catalog params env query output uses) :
      SetOperandValid profile catalog params env (translateParameters query) output
        (uses.map translateParameter) := by
    have preserved : SubqueriesTranslated (QueryValid profile catalog params) (sizeOf query) := by
      intro childEnv child childOutput childUses smaller childValid
      exact query_valid_translated childValid
    cases valid with
    | inertWindows inert child =>
        have transferred := set_operand_valid_translated child
        rw [translateParameters] at transferred ⊢
        simp only [translate_window_body,List.map_nil] at *
        apply SetOperandValid.inertWindows inert
        simpa only [translateQueryBody] using transferred
    | @fetchTies _ q _ _ sorted count nonNull locks child =>
        rw [translate_fetch_query]
        apply SetOperandValid.fetchTies (q := translateParameters q)
        · rw [translateParameters]; simpa using sorted
        · rw [translateParameters]; cases eq : q.limit <;> simp_all
        · rw [← rawNullCount_translated]; exact nonNull
        · rw [translateParameters]; exact locks
        · exact set_operand_valid_translated child
    | @basic ctes env visible cteUses scope sourceUses output selectUses pending whereUses orderBy orderUses limit limitUses
        offset offsetUses locking offsetFirst select names definitions source items inputs targets distinctComparable distinctCollations
        predicate orders orderCollations limitValid offsetValid lockingValid noGrouping noHaving distinctOn =>
      have itemSize : sizeOf select.items < sizeOf select := by cases select; simp; omega
      have whereSize : sizeOf select.whereClause < sizeOf select := by cases select; simp; omega
      cases offsetFirst <;>
        simp only [translateParameters, translateQueryBody, List.attach_map_val,
          Bool.false_eq_true, ↓reduceIte, List.map_append]
      all_goals
        rw [← resolve_leaf_inputs_translated profile select.distinct orderBy pending]
        simp only [translateSelect]
        apply SetOperandValid.basic (pending := pending) (output := output)
        · simpa [CTENamesValid, List.map_map, Function.comp_def, translateCTE] using names
        · simpa only [List.attach_map_val] using ctes_valid_translated definitions
        · have translated := source_valid_translated source
          cases relation : select.source <;> simpa [relation] using translated
        · simpa only [translateSelect, List.attach_map_val] using items_valid_translated_core preserved items
        · simpa only [translateSelect, List.attach_map_val] using items_input_valid_translated_core preserved inputs
        · simpa [translateSelect] using targets
        · simpa only [translateSelect] using distinctComparable
        · simpa only [translateSelect] using distinctCollations
        · have translated := predicate_valid_translated_core preserved predicate
          cases condition : select.whereClause <;> simpa [condition] using translated
        · simpa only [translateSelect, List.attach_map_val] using orders_valid_translated_core preserved orders
        · exact orders_collation_valid_translated_core preserved orderCollations
        · have translated := pagination_valid_translated_core preserved limitValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
        · have translated := pagination_valid_translated_core preserved offsetValid
          split <;> simp_all only [Option.map_none, Option.map_some] <;> exact translated
        · simpa only [translateSelect] using lockingValid
        · simp only [List.attach_map_val, noGrouping, List.map_nil]
        · cases select
          simp only at noHaving
          subst_vars
          rfl
        · simpa only [List.attach_map_val] using distinct_on_valid_translated distinctOn
    | values complete =>
      have translated := query_valid_translated complete
      simp only [translateParameters, translateQueryBody, List.attach_map_val] at translated ⊢
      exact SetOperandValid.values translated
    | set complete =>
      have translated := query_valid_translated complete
      simp only [translateParameters, translateQueryBody, List.attach_map_val] at translated ⊢
      exact SetOperandValid.set translated
    | @recursiveWith env visible cteUses query output bodyUses nonemptyDefinitions names recursiveFlag definitions body =>
      simp only [List.map_append]
      apply SetOperandValid.recursiveWith
      · rw [translated_query_ctes]
        intro empty
        exact nonemptyDefinitions (List.map_eq_nil_iff.mp empty)
      · rw [translated_query_ctes]
        exact cte_names_valid_translated _ names
      · simpa only [translated_query_recursive] using recursiveFlag
      · simpa only [translated_query_ctes, recursive_outer_env_translated] using
          recursive_ctes_valid_translated definitions
      · simpa only [without_with_translated] using set_operand_valid_translated body
  termination_by 2 * sizeOf query + 1
  decreasing_by
    all_goals (try have withoutSize := without_with_size_lt _ nonemptyDefinitions)
    all_goals (try have ctesSize := query_ctes_size_lt query)
    all_goals subst_vars
    all_goals (try cases select) <;> (try cases query) <;> (try simp at withoutSize) <;> (try simp at smaller) <;> simp <;> omega

  /-- Definition order and exposed names are unchanged; each body contributes
  its translated occurrences once, independently of references. -/
  theorem ctes_valid_translated
      (valid : CTEsValid profile catalog params env ctes visible uses) :
      CTEsValid profile catalog params env (ctes.map translateCTE) visible
        (uses.map translateParameter) := by
    cases valid with
    | nil => exact .nil
    | @cons env output uses remaining visible restUses head ordinary body aliases tail =>
        simpa only [List.map_cons, List.map_append, translateCTE] using
          CTEsValid.cons (head := {head with query := translateParameters head.query}) ordinary (query_valid_translated body)
            aliases (ctes_valid_translated tail)
  termination_by 2 * sizeOf ctes
  decreasing_by all_goals subst_vars; cases head; simp; omega

  theorem recursive_cte_valid_translated
      (valid : RecursiveCTEValid profile catalog params env cte output uses) :
      RecursiveCTEValid profile catalog params env (translateCTE cte) output
        (uses.map translateParameter) := by
    cases valid with
    | union names notShadowed prefixFree definitions anchorFree stepReference anchor anchorInputs
        aliases step leftUnlocked rightUnlocked merged sameTypes collation operands generated =>
      rw [translateCTE, translateParameters, translateQueryBody]
      simp only [List.attach_map_val, List.map_append]
      apply RecursiveCTEValid.union
      · exact cte_names_valid_translated _ names
      · simpa only [List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, translated_cte_name] using notShadowed
      · simpa only [recursive_cte_references_translated] using prefixFree
      · exact ctes_valid_translated definitions
      · simpa only [recursive_references_translated] using anchorFree
      · simpa only [recursive_references_translated] using stepReference
      · exact query_valid_translated anchor
      · exact set_operand_valid_translated anchorInputs
      · exact aliases
      · exact set_operand_valid_translated step
      · simpa only [translateParameters] using leftUnlocked
      · simpa only [translateParameters] using rightUnlocked
      · exact merged
      · exact sameTypes
      · exact collation
      · simpa only [traversal_operands_translated] using operands
      · exact generated
  termination_by 2 * sizeOf cte
  decreasing_by all_goals simp <;> omega

  theorem recursive_ctes_valid_translated
      (valid : RecursiveCTEsValid profile catalog params env ctes visible uses) :
      RecursiveCTEsValid profile catalog params env (ctes.map translateCTE) visible
        (uses.map translateParameter) := by
    cases valid with
    | nil => exact .nil
    | @ordinary remaining env output uses visible restUses head ordinary forwardFree noSelf body aliases tail =>
      simp only [List.map_cons, List.map_append]
      apply RecursiveCTEsValid.ordinary
        (output := output)
      · simpa only [translateCTE] using ordinary
      · simpa only [translated_cte_query] using (no_forward_cte_references_translated _ _).mpr forwardFree
      · simpa only [translated_cte_name, translated_cte_query, recursive_references_translated] using noSelf
      · simpa only [translated_cte_query] using query_valid_translated body
      · simpa only [translated_cte_columns] using aliases
      · simpa only [translated_cte_name, translated_cte_columns] using recursive_ctes_valid_translated tail
    | @recursive remaining env head output uses visible restUses forwardFree body tail =>
      simp only [List.map_cons, List.map_append]
      apply RecursiveCTEsValid.recursive
      · simpa only [translated_cte_query] using (no_forward_cte_references_translated _ _).mpr forwardFree
      · exact recursive_cte_valid_translated body
      · simpa only [translated_cte_name, translated_cte_options] using recursive_ctes_valid_translated tail
  termination_by 2 * sizeOf ctes
  decreasing_by all_goals cases head <;> simp <;> omega
end

/-- Translating anonymous occurrences to numbered parameters preserves every
independent basic SELECT validity derivation, with exactly the same environment
and ordered output schema. No parser/renderer success is a hypothesis. The
notation condition is applied once, over all nested query occurrences. -/
theorem translateParameters_valid
    (valid : SelectValid profile catalog params query output) :
    SelectValid profile catalog params (translateParameters query) output := by
  cases valid with
  | certified environment collations supported queryValid parameterOrder =>
      exact .certified environment collations supported (query_valid_translated queryValid)
        (parameter_order_translated parameterOrder)

end SQLean.RenderContract
