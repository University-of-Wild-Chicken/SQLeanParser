import SQLean.AggregateContract.Spec
import SQLean.CorrelatedContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.AggregateContract
open Advanced SelectContract

private def checkBare (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) (fuel : Nat) (e : Advanced.Expr) : Except Failure
    ((c : OutputColumn) × {uses // BareValid profile catalog params scope keys e c uses}) := do
  match h : e with
  | .countAll => return ⟨_, _, h.symm ▸ BareValid.star⟩
  | .aggregate fn arg distinct =>
    let x ← checkCompleteExprCore _ [] (checkExpressionSubquery fuel profile catalog params [])
      fuel profile params scope arg
    let t := (projectedType x.type).base
    match chosen : signature fn t with
    | none => throw (unsupported "aggregate_signature" "This aggregate input type has no registered signature")
    | some result =>
      if comparison : comparable distinct t result x.derivation then
        return ⟨_, _, h.symm ▸ BareValid.arg x.valid x.collationValid chosen comparison⟩
      else throw (unsupported "aggregate_comparison" "Aggregate comparison needs a registered operator and collation")
  | _ =>
    match written : invocation e with
    | none => throw (unsupported "aggregate_item" "Expected a direct built-in aggregate projection")
    | some call =>
      let child := checkExpressionSubquery fuel profile catalog params []
      let scopeA := argumentScope scope keys call
      let a ← checkExprListCore _ [] child fuel params scopeA call.args
      let ac ← checkCollationListCore _ [] child fuel profile params scopeA call.args
      let sort ← checkExprListCore _ [] child fuel params scope call.sort
      let sc ← checkCollationListCore _ [] child fuel profile params scope call.sort
      if ha : ac.types = a.types then
        if hs : sc.types = sort.types then
          match hres : decoratedResult call (a.types ++ sort.types) (ac.derivations ++ sc.derivations) with
          | .ok out =>
            if pairs : hypotheticalCollations call ac.derivations sc.derivations then
              return ⟨out,_,.decorated written a.valid (ha ▸ ac.valid) sort.valid (hs ▸ sc.valid) hres pairs⟩
            throw (invalid "postgresql.42P21" "Hypothetical argument and ordering key have conflicting collations")
          | .error issue =>
            if let some code := issue.sqlstate then throw (invalid ("postgresql." ++ code) "Aggregate result or argument type is invalid")
      throw (unsupported "aggregate_signature" "This decorated aggregate needs additional signature or ordering evidence")

def checkValue (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : (fuel : Nat) → (e : Advanced.Expr) → Except Failure
    ((c : OutputColumn) × {uses // ValueValid profile catalog params scope keys e c uses})
  | 0, _ => throw exhausted
  | fuel+1, e => do
  let gap := unsupported "aggregate_arithmetic" "Aggregate arithmetic requires registered numeric operands"
  if wrapper : (arrayJsonInput e).isSome then
    let arg := (arrayJsonInput e).get wrapper
    let ⟨a,_,input⟩ ← checkBare profile catalog params scope keys fuel arg
    if array : a.type.base.isArray then
      return ⟨_,_,.arrayJson (Option.some_get wrapper).symm input array⟩
    throw (unsupported "aggregate_array" "array_to_json needs an array-valued aggregate")
  match h : e with
  | .row fields =>
    let row ← checkCompleteExprCore NoSubqueries [] noSubqueryChecker fuel profile params .empty (.row fields)
    match ht : row.type with
    | some t => return ⟨⟨"row",t,none⟩,row.uses,by
        rw [h]
        exact ValueValid.constantRow (d := row.derivation)
          (by rw [← ht]; exact row.valid) (by rw [← ht]; exact row.collationValid)⟩
    | none => throw gap
  | .concat l r =>
    let ⟨a,_,left⟩ ← checkValue profile catalog params scope keys fuel l
    let ⟨b,_,right⟩ ← checkValue profile catalog params scope keys fuel r
    if let some _ := a.type.base.defaultCollation then throw gap
    if let some _ := b.type.base.defaultCollation then throw gap
    match sig : arrayConcatSignature (.known a.type) (.known b.type) with
    | some selected =>
      if ordinary : selected.output.collatable = false then
        return ⟨_,_,h.symm ▸ ValueValid.arrayConcat left right sig ordinary⟩
      throw gap
    | none => throw gap
  | .binary op l r =>
    if operation : numericOperation op then
      let ⟨a, _, left⟩ ← checkValue profile catalog params scope keys fuel l
      let ⟨b, _, right⟩ ← checkValue profile catalog params scope keys fuel r
      if num : a.type.base.numericRank.isSome && b.type.base.numericRank.isSome then
        match found : binarySignature op (some a.type) (some b.type) with
        | some (some _) => return ⟨_, _, h.symm ▸ ValueValid.numericExpr operation left right num found⟩
        | _ => throw gap
      else throw gap
    else throw gap
  | .least [l,r] =>
    let ⟨a, _, left⟩ ← checkValue profile catalog params scope keys fuel l
    let ⟨b, _, right⟩ ← checkValue profile catalog params scope keys fuel r
    match found : extremumSignature [.known a.type,.known b.type] with
    | some _ =>
      if num : a.type.base.numericRank.isSome && b.type.base.numericRank.isSome then
        return ⟨_, _, h.symm ▸ ValueValid.leastExpr left right num found⟩
      if same : sameExtremum a b then
        return ⟨_, _, h.symm ▸ ValueValid.sameLeast left right same found⟩
      throw gap
    | _ => throw gap
  | .greatest [l,r] =>
    let ⟨a, _, left⟩ ← checkValue profile catalog params scope keys fuel l
    let ⟨b, _, right⟩ ← checkValue profile catalog params scope keys fuel r
    match found : extremumSignature [.known a.type,.known b.type] with
    | some _ =>
      if num : a.type.base.numericRank.isSome && b.type.base.numericRank.isSome then
        return ⟨_, _, h.symm ▸ ValueValid.greatestExpr left right num found⟩
      if same : sameExtremum a b then
        return ⟨_, _, h.symm ▸ ValueValid.sameGreatest left right same found⟩
      throw gap
    | _ => throw gap
  | .filteredAggregate agg f =>
    let ⟨c, uses, value⟩ ← checkBare profile catalog params scope keys fuel agg
    let pred ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog params [])
      fuel profile params scope (some f)
    return ⟨c, uses ++ pred.val, h.symm ▸ ValueValid.filtered value pred.property⟩
  | _ =>
    if leaf : scalarLeaf e then
      let x ← checkCompleteExprCore NoSubqueries [] noSubqueryChecker (fuel+1) profile params .empty e
      match ht : x.type with
      | some t =>
        if num : t.base.numericRank.isSome then
          return ⟨_, _, .constant leaf (ht ▸ x.valid) num⟩
        if supported : extremumParameter t.base then
          match pe : e with
          | .parameter par =>
            return ⟨_, x.uses, pe.symm ▸ ValueValid.boundParameter (p := par) (d := x.derivation)
              (by rw [← pe, ← ht]; exact x.valid)
              (by rw [← pe, ← ht]; exact x.collationValid) supported⟩
          | _ => throw gap
        throw gap
      | none => throw gap
    let ⟨c, uses, value⟩ ← checkBare profile catalog params scope keys (fuel+1) e
    return ⟨c, uses, .bare value⟩

def checkGroups (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : (fuel : Nat) → (groups : List Advanced.Expr) →
    Except Failure {keys // GroupKeys profile catalog params scope groups keys}
  | _, [] => .ok ⟨[],.nil⟩
  | 0, _ :: _ => .error exhausted
  | n+1, .column qualifier id schema :: rest => do
    let col := Advanced.Expr.column qualifier id schema
    let x ← (checkCompleteExprCore _ [] (checkExpressionSubquery (n+1) profile catalog params [])
      (n+1) profile params scope col).mapError fun f => match f with
        | .invalid _ => unsupported "group_key_binding" "Group key may require target-list resolution"
        | other => other
    match concrete : x.type with
    | some t =>
      if c : comparable true t.base t.base x.derivation then
        if args : x.uses = [] then
          let tail ← checkGroups profile catalog params scope n rest
          return ⟨_, .cons (concrete ▸ args ▸ x.valid) (concrete ▸ x.collationValid) c tail.property⟩
        else throw (unsupported "group_key" "Expected a bound input column")
      else throw (unsupported "group_key_comparison" "Group key requires registered comparison and collation")
    | none => throw (unsupported "group_key" "Expected a concrete group key type")
  | _, _ => .error (unsupported "group_key" "Grouping expressions and ordinals require separate binding rules")

def checkItems (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : (fuel : Nat) → (items : List Advanced.SelectItem) → Except Failure
    ((out : List OutputColumn) × {uses // ItemsValid profile catalog params scope keys items out uses})
  | _, [] => .ok ⟨[],[],.nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, .expression (.column qual id schema) alias :: rest => do
    if member : (⟨id,qual,schema⟩ : WindowColumn) ∈ keys then
      let head ← checkReturningIn (n+1) profile catalog params [] scope [.expression (.column qual id schema) alias]
      let ⟨_cols, other, tail⟩ ← checkItems profile catalog params scope keys n rest
      return ⟨_, head.uses ++ other, .column member head.valid tail⟩
    else throw (unsupported "ungrouped_column" "Projected input column must match an explicit group key")
  | n + 1, .expression e alias :: rest => do
    if label : ∀ id ∈ alias, id ≠ "" ∧ id.utf8ByteSize < 64 then
      let ⟨_col, uses, head⟩ ← checkValue profile catalog params scope keys (n+1) e
      let ⟨_cols, other, tail⟩ ← checkItems profile catalog params scope keys n rest
      return ⟨_, uses ++ other, .cons head label tail⟩
    else throw (unsupported "aggregate_label" "Aggregate aliases require a normalized PostgreSQL name")
  | _, .all .. :: _ => .error (unsupported "aggregate_item" "Wildcard projections require grouping rules")

def checkOrders (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) (out : List OutputColumn) :
    (fuel : Nat) → (orders : List Advanced.OrderBy) →
      Except Failure {uses // OrdersValid profile catalog params scope keys out orders uses}
  | _, [] => .ok ⟨[],.nil⟩
  | 0, _ :: _ => .error exhausted
  | n+1, ⟨e,direction,_⟩ :: rest => do
    let ⟨stock⟩ ← (show Except Failure (PLift (direction.stock = true)) from
      if h : direction.stock = true then .ok ⟨h⟩ else
        .error (unsupported "aggregate_order_operator" "Sorting requires the type's registered btree operators"))
    let tail ← checkOrders profile catalog params scope keys out n rest
    match found : sortTarget out e with
    | some c =>
      if cmp : sortable c then return ⟨_, .target stock found cmp tail.property⟩
      else throw (unsupported "aggregate_order_type" "Output key requires a registered comparison and collation")
    | none =>
      match eq : e with
      | .column q id s =>
        if mem : (⟨id,q,s⟩ : WindowColumn) ∈ keys then
          if input : q.isSome || out.all (fun col => col.name != id) then
            return ⟨_, eq.symm ▸ OrdersValid.group stock mem input tail.property⟩
        throw (unsupported "aggregate_order_binding" "Sort label or grouped input reference is ambiguous or unregistered")
      | _ =>
        if directExpr e || (e matches .binary ..) then
          let ⟨c, _, value⟩ ← checkValue profile catalog params scope keys (n+1) e
          if cmp : sortable c then return ⟨_, .aggregate stock value cmp tail.property⟩
          else throw (unsupported "aggregate_order_type" "Aggregate sort key requires a registered comparison")
        match sortSyntax e with
        | .integer _ => throw (invalid "order_position" "ORDER BY position is outside the aggregate projection")
        | _ => throw (unsupported "aggregate_order" "Expected an output label, position, group key or aggregate")

private def checkNumeric (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) (fuel : Nat) (e : Advanced.Expr) :
    Except Failure {uses // NumericOperand profile catalog params scope keys e uses} := do
  let gap := unsupported "aggregate_having_operand" "HAVING needs a numeric aggregate, grouped column or closed scalar"
  if directExpr e then
    let ⟨c, uses, value⟩ ← checkValue profile catalog params scope keys fuel e
    if num : c.type.base.numericRank.isSome then return ⟨uses,.aggregate value num⟩
    else throw gap
  let subquery := checkExpressionSubquery fuel profile catalog params []
  match eq : e with
  | .column q id s =>
    if mem : (⟨id,q,s⟩ : WindowColumn) ∈ keys then
      let x ← checkCompleteExprCore _ [] subquery fuel profile params scope (.column q id s)
      match concrete : x.type with
      | some t =>
        if num : t.base.numericRank.isSome then
          have valid : NumericOperand profile catalog params scope keys (.column q id s) x.uses :=
            .column mem (concrete ▸ x.valid) num
          return ⟨x.uses,eq.symm ▸ valid⟩
        else throw gap
      | none => throw gap
    else throw gap
  | _ =>
    let x ← (checkCompleteExprCore _ [] subquery fuel profile params .empty e).mapError fun f => match f with
      | .invalid _ => gap
      | other => other
    match concrete : x.type with
    | some t =>
      if num : t.base.numericRank.isSome then
        return ⟨_,.closed (concrete ▸ x.valid) (concrete ▸ x.collationValid) num⟩
      else throw gap
    | none => throw gap

def checkHaving (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (keys : List WindowColumn) : (fuel : Nat) → (e : Option Advanced.Expr) →
    Except Failure {uses // Having profile catalog params scope keys e uses}
  | _, none => .ok ⟨[],.absent⟩
  | 0, some _ => .error exhausted
  | _+1, some (.literal (.bool _)) => .ok ⟨[],.boolean⟩
  | _+1, some (.literal (.text raw)) =>
      if h : LiteralInput.boolean raw = true then .ok ⟨[],.booleanInput h⟩
      else .error (invalid "postgresql.22P02" "Invalid input syntax for type boolean")
  | _+1, some .null => .ok ⟨[],.nullTest⟩
  | n+1, some (.binary op l r) => do
    if cmp : numericComparison op then
      let left ← checkNumeric profile catalog params scope keys (n+1) l
      let right ← checkNumeric profile catalog params scope keys (n+1) r
      return ⟨_,.comparison cmp left.property right.property⟩
    if logic : op = .and ∨ op = .or then
      let left ← checkHaving profile catalog params scope keys n (some l)
      let right ← checkHaving profile catalog params scope keys n (some r)
      return ⟨_,.logic logic left.property right.property⟩
    throw (unsupported "aggregate_having" "Expected a numeric HAVING comparison or Boolean conjunction/disjunction")
  | _, _ => .error (unsupported "aggregate_having" "HAVING expression is outside the registered comparison rules")

structure Analysis (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  proof : Derivation p catalog params q output uses

private structure CheckedInput (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (src : Option Advanced.From) where
  scope : SelectContract.Scope
  uses : List Parameter
  valid : Input p catalog params src scope uses

private def input (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (child : (q : Advanced.Query) → Except Failure (Analysis p catalog params q))
    (fuel : Nat) (src : Option Advanced.From) : Except Failure (CheckedInput p catalog params src) := do
  match h : src with
  | some (.derived q a cols false) =>
    if handles q then
      let c ← child q
      if ha : a ≠ "" then
        if hc : ColumnAliasesValid cols c.output then return ⟨_,_, h.symm ▸ Input.derived c.proof ha hc⟩
      throw (invalid "aggregate_source_aliases" "Invalid derived table alias or output names")
  | some (.derivedAnonymous q false) =>
    if handles q then
      let c ← child q
      return ⟨_,_, h.symm ▸ Input.anonymous c.proof⟩
  | _ => pure ()
  let c ← checkSource fuel p catalog params [] src
  return ⟨_,_,.base c.valid⟩

/-- Check a grouped query, retaining parameter uses for an enclosing lexical scope. -/
def analyze (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    (fuel : Nat) → (q : Advanced.Query) → Except Failure (Analysis profile catalog params q)
  | 0, _ => throw exhausted
  | budget+1, q => do
  let fuel := budget+1
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ =>
    unsupported "aggregate_representation" "Query fields must have an exact PostgreSQL representation")
  let ⟨env⟩ ← checkEnvironment profile catalog params
  let gap := unsupported "aggregate_query" "Expected aggregate or grouped input-column projections in a SELECT with FROM and WHERE"
  match eq : q with
  | ⟨.select ⟨items, src, whereClause, groups, hav, false, []⟩, [], false, orders, limit, offset, [], _offsetFirst⟩ =>
    if present : items.any direct = true ∨ groups ≠ [] then
      let src ← input profile catalog params (analyze profile catalog params budget) fuel src
      match expanded : groupingShape groups with
      | none => throw (unsupported "aggregate_grouping_sets" "Grouping expansion exceeds the registered PostgreSQL bound")
      | some written =>
      let shape := resolvedShape src.scope items written
      let keys ← checkGroups profile catalog params src.scope fuel shape.keys
      let ⟨out, _uses, projected⟩ ← checkItems profile catalog params src.scope keys.val fuel items
      let pred ← CorrelatedContract.checkCondition profile catalog params [src.scope] fuel whereClause
      let condition ← checkHaving profile catalog params src.scope keys.val fuel hav
      let sorting ← checkOrders profile catalog params src.scope keys.val out fuel orders
      let pagination := checkPaginationCore _ [] (checkExpressionSubquery fuel profile catalog params []) fuel profile params
      let off ← pagination offset
      let lim ← pagination limit
      return ⟨groupedOutputs shape items out, _, eq.symm ▸ Derivation.plain env.wellFormed env.collations env.supported present
        src.valid expanded rfl keys.property projected pred.property condition.property sorting.property lim.property off.property⟩
    else throw gap
  | _ => throw gap

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat := 1024) : Except Failure (Certificate profile catalog params q) := do
  let c ← analyze profile catalog params fuel q
  if order : ParameterOrder c.uses then return ⟨c.output,c.uses,c.proof,order⟩
  else throw (invalid "parameter_notation" "Aggregate queries require consistent parameter ordering")

end SQLean.AggregateContract
