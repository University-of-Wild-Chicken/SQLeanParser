import SQLean.SchemaJson
import SQLean.WindowContract.Checker
import SQLean.CorrelatedContract.Checker

/-! Type window inputs at the query level that supplies the rows. Grouped
queries feed the already aggregated values to the window function. A
scalar subquery used as a frame bound has its own input namespace. -/
namespace SQLean.SuppliedWindowExpressions
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-window-expressions-v0.1"

def conditions := [
  "The visible tables and columns have the supplied descriptors. Window and aggregate names, operators and casts use the stock PostgreSQL 16.15 signatures with pg_catalog searched first and no competing overloads.",
  "The result describes parse analysis. Frame offset values, scalar subquery cardinality, arithmetic failures and permissions are execution conditions."]

private abbrev E := Advanced.Expr
private abbrev Q := Advanced.Query
private abbrev Item := Advanced.SelectItem
private abbrev Col := OutputColumn
private abbrev S := SelectContract.Scope

/-- The specification retains the operand order from PostgreSQL, first
partition expressions, then ordering expressions, then frame offsets. -/
structure Window where
  call : E
  keys : List E
  sorted : Bool
  frame : Option WindowFrame
  offsets : List E

def window? : E → Option Window
  | .rowNumber w => some ⟨.call ["row_number"] [],(WindowContract.keys w).map WindowContract.keyExpr,
      !w.orderBy.isEmpty,none,[]⟩
  | .pgScalar (.windowed w) args => do
    guard (!w.filtered && args.length == w.arity)
    let call ← match w.function with
      | .aggregate fn false => do pure (Advanced.Expr.aggregate fn (← args.head?) false)
      | .aggregate _ true => none
      | .countStar => pure Advanced.Expr.countAll
      | fn => pure (Advanced.Expr.call [fn.label] [])
    return ⟨call,(WindowContract.keys w.window).map WindowContract.keyExpr,
      !w.window.orderBy.isEmpty,w.frame,args.drop w.function.argCount⟩
  | .pgScalar (.appliedWindow (.inline spec)) (call :: operands) => do
    guard (spec.inherited.isNone && spec.ordering.all (·.direction.stock) && spec.arity == operands.length)
    let n := spec.partitionCount + spec.ordering.length
    return ⟨call,operands.take n,!spec.ordering.isEmpty,spec.frame,operands.drop n⟩
  | _ => none

def Window.arguments (w : Window) : List E :=
  match w.call with
  | .aggregate _ arg false => [arg]
  | .call _ args => args
  | _ => []

def Window.frameValid (w : Window) : Bool :=
  match w.frame with
  | none => w.offsets.isEmpty
  | some f => f.legal && (f.mode != .groups || w.sorted) &&
      f.arity == w.offsets.length && (f.mode != .range || w.offsets.isEmpty)

private def hasAggregate : E → Bool
  | .aggregate .. | .countAll => true
  | .binary _ a b => hasAggregate a || hasAggregate b
  | _ => false

def grouped (s : Advanced.Select) : Bool :=
  !s.groupBy.isEmpty || s.items.any fun
    | .expression e _ => match window? e with
      | some w => w.arguments.any hasAggregate || w.keys.any hasAggregate
      | none => hasAggregate e
    | _ => false

private def named? (q : Q) : Option Advanced.Select := do
  let .namedWindows s [decl] _ := q.body | none
  -- The one declaration must be used directly. Its inherited keys and
  -- frame therefore also receive a derivation on the referencing item.
  guard (s.items.any fun
    | .expression (.pgScalar (.appliedWindow (.reference n)) [_]) _ => n == decl.name
    | _ => false)
  let .ok (child,[_]) := WindowContract.resolvedQueries q | none
  let .select effective := child.body | none
  return effective

def select? (q : Q) : Option Advanced.Select := do
  let s ← match q.body with
    | .select s => some s
    | _ => named? q
  guard (q == {body := q.body, orderBy := q.orderBy} && !s.distinct && s.distinctOn.isEmpty &&
    s.having.isNone && (s.source matches some (.table ..) | some (.derived ..)))
  let wins := s.items.filterMap fun
    | .expression e _ => window? e
    | _ => none
  -- Count a possibly hidden target for every key, even if shared.
  guard (!wins.isEmpty && s.items.length + s.groupBy.length + q.orderBy.length +
    (wins.map (·.keys.length)).sum ≤ 1664)
  return s

structure Stage where
  catalog : Catalog
  scope : S
  grouped : Bool
  keys : List WindowColumn

private abbrev Projects (cat : Catalog) (scope : S) (items : List Item) (out : List Col) :=
  ItemsValidCore (QueryValid .basicV37 cat []) .basicV37 [] [] scope items out []

/-- The subquery can refer to the outer row in its predicate. Both
projection and predicate use inner-before-outer lexical lookup. -/
structure ScalarChild (c : Stage) (q : Q) (out : Col) : Prop where
  bound : ∃ items src cond inner,
    q = {body := .select {items,source := src,whereClause := cond}} ∧
    CorrelatedContract.localFrom src = true ∧
    SourceValid .basicV37 c.catalog [] [] src inner [] ∧
    CorrelatedContract.projected inner [c.scope] items = true ∧
    Projects c.catalog (CorrelatedContract.overlay [inner,c.scope]) items [out] ∧
    CorrelatedContract.Condition .basicV37 c.catalog [] [inner,c.scope] cond []

inductive Value (c : Stage) : E → Col → Prop where
  | input (plain : c.grouped = false)
      (typed : Projects c.catalog c.scope [.expression e] [col]) : Value c e col
  | grouped (after : c.grouped = true)
      (typed : AggregateContract.ItemsValid .basicV37 c.catalog [] c.scope c.keys [.expression e] [col] []) :
      Value c e col
  | child (plain : c.grouped = false) (typed : ScalarChild c q col) :
      Value c (.scalarQuery q) {col with type := {col.type with nullable := true}}

private def single? (cat : Catalog) (scope : S) (items : List Item) :
    Option {col // Projects cat scope items [col]} := do
  let checked ← (checkReturningIn 1024 .basicV37 cat [] [] scope items).toOption
  match cols : checked.output, uses : checked.uses with
  | [col], [] => return ⟨col,by have h := checked.valid; rw [cols,uses] at h; exact h⟩
  | _, _ => none

private def child? (c : Stage) (q : Q) : Option {col // ScalarChild c q col} := do
  match shape : q with
  | ⟨.select ⟨items,src,cond,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if localSrc : CorrelatedContract.localFrom src then
      let s ← (checkSource 1024 .basicV37 c.catalog [] [] src).toOption
      if good : CorrelatedContract.projected s.scope [c.scope] items then
        let levels := [s.scope,c.scope]
        let checked ← single? c.catalog (CorrelatedContract.overlay levels) items
        let pred ← (CorrelatedContract.checkCondition .basicV37 c.catalog [] levels 1024 cond).toOption
        if noSrc : s.uses = [] then
          if noPred : pred.val = [] then
            return ⟨_,⟨items,src,cond,s.scope,shape,localSrc,noSrc ▸ s.valid,good,checked.property,
              noPred ▸ pred.property⟩⟩
    none
  | _ => none

def value? (c : Stage) (e : E) : Option {col // Value c e col} := do
  match mode : c.grouped with
  | true =>
    let ⟨cols,proof⟩ ← (AggregateContract.checkItems .basicV37 c.catalog [] c.scope c.keys
      1024 [.expression e]).toOption
    match shape : cols, uses : proof.val with
    | [col], [] => return ⟨col,.grouped mode (by rw [← shape,← uses]; exact proof.property)⟩
    | _, _ => none
  | false =>
    match kind : e with
    | .scalarQuery q =>
      let checked ← child? c q
      return ⟨_,kind.symm ▸ Value.child mode checked.property⟩
    | _ =>
      let checked ← single? c.catalog c.scope [.expression e]
      return ⟨_,.input mode checked.property⟩

/-- ROWS and GROUPS require an assignment to bigint and cannot
reference the current query level. A closed scalar SELECT still
resolves its own FROM and ORDER BY using the supplied catalog. -/
def Offset (cat : Catalog) (e : E) : Prop :=
  ∃ col, Projects cat .empty [.expression e] [col] ∧
    ([.smallInt,.int32,.int64] : List ScalarType).contains col.type.base = true

private def offset? (cat : Catalog) (e : E) : Option (PLift (Offset cat e)) := do
  let checked ← single? cat .empty [.expression e]
  if integral : ([.smallInt,.int32,.int64] : List ScalarType).contains checked.val.type.base then
    return ⟨checked.val,checked.property,integral⟩
  none

/-- Projection order is retained even when two labels are identical. -/
inductive Aligned {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned P [] []
  | cons (head : P x y) (tail : Aligned P xs ys) : Aligned P (x :: xs) (y :: ys)

theorem Aligned.length_eq (h : Aligned P xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Aligned.atIndex {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {i : Nat} (h : Aligned P xs ys) (found : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ P x y := by
  induction h generalizing i with
  | nil => simp at found
  | cons head _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst x
      exact ⟨_,rfl,head⟩
    | succ n => exact ih (i := n) found

private def list? {α β : Type} {P : α → β → Prop}
    (f : (x : α) → Option {y // P x y}) :
    (xs : List α) → Option {ys // Aligned P xs ys}
  | [] => some ⟨[],.nil⟩
  | x :: xs => do
    let head ← f x
    let tail ← list? f xs
    return ⟨head.val :: tail.val,.cons head.property tail.property⟩

private def all? {α : Type} {P : α → Prop} (f : (x : α) → Option (PLift (P x))) :
    (xs : List α) → Option (PLift (∀ x ∈ xs, P x))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let head ← f x
    let tail ← all? f xs
    return ⟨by
      intro y h
      rcases List.mem_cons.mp h with eq | mem
      · subst y; exact head.down
      · exact tail.down y mem⟩

def signature? (w : Window) (args : List Col) : Option Col := do
  guard (args.all fun c => !c.type.base.collatable)
  match w.call with
  | .countAll => return AggregateContract.countColumn
  | .aggregate fn _ false =>
    let [arg] := args | none
    let base ← aggregateSignature fn arg.type.base
    return AggregateContract.resultType fn base .none
  | call =>
    if let some rank := WindowContract.rankingResult call then return rank
    if let .call path [] := call then
      let name ← builtinName path
      guard (["percent_rank","cume_dist"].contains name)
      return ⟨name,⟨.doublePrecision,false⟩,none⟩
    let (fn,es) ← WindowContract.stockArgs call
    WindowContract.valueResult fn es (args.map fun a => some a.type) (args.map fun _ => .none)

structure Applied (c : Stage) (w : Window) (col : Col) : Prop where
  keys : ∃ ks, Aligned (Value c) w.keys ks ∧ ks.all AggregateContract.sortable = true
  legal : w.frameValid = true
  offsets : ∀ e ∈ w.offsets, Offset c.catalog e
  result : ∃ args, Aligned (Value c) w.arguments args ∧ signature? w args = some col

private def applied? (c : Stage) (w : Window) : Option {col // Applied c w col} := do
  let keys ← list? (value? c) w.keys
  let args ← list? (value? c) w.arguments
  let offsets ← all? (offset? c.catalog) w.offsets
  if comparable : keys.val.all AggregateContract.sortable then
    if legal : w.frameValid then
      match chosen : signature? w args.val with
      | none => none
      | some col => return ⟨col,⟨⟨_,keys.property,comparable⟩,legal,offsets.down,_,args.property,chosen⟩⟩
  none

inductive Expression (c : Stage) : E → Col → Prop where
  | base (plain : window? e = none) (typed : Value c e col) : Expression c e col
  | window (parsed : window? e = some w) (typed : Applied c w col) : Expression c e col

private def expression? (c : Stage) (e : E) : Option {col // Expression c e col} := do
  match win : window? e with
  | none =>
    let v ← value? c e
    return ⟨_,.base win v.property⟩
  | some w =>
    let v ← applied? c w
    return ⟨_,.window win v.property⟩

inductive Target (c : Stage) : Item → Col → Prop where
  | project (typed : Expression c e col) (label : WindowContract.exactName (alias.getD col.name) = true) :
      Target c (.expression e alias) {col with name := alias.getD col.name}

private def target? (c : Stage) : (item : Item) → Option {col // Target c item col}
  | .expression e alias => do
    let checked ← expression? c e
    if label : WindowContract.exactName (alias.getD checked.val.name) then
      return ⟨_,.project checked.property label⟩
    none
  | _ => none

/-- Outer ORDER BY may add a hidden key only after grouping. Resolve
visible labels first. A hidden key must be an orderable grouped value,
and also satisfy the SQL92 ambiguity checks in OrdersValid. -/
inductive OrderInput (c : Stage) (columns : List Col) (o : Advanced.OrderBy) : Prop where
  | visible (found : (AggregateContract.sortTarget columns o.expr).isSome = true)
  | hidden (after : c.grouped = true) (typed : Value c o.expr col)
      (sortable : AggregateContract.sortable col = true)

private def orderInput? (c : Stage) (columns : List Col) (o : Advanced.OrderBy) :
    Option (PLift (OrderInput c columns o)) := do
  if found : (AggregateContract.sortTarget columns o.expr).isSome then
    return ⟨.visible found⟩
  if after : c.grouped then
    let checked ← value? c o.expr
    if sortable : AggregateContract.sortable checked.val then
      return ⟨.hidden after checked.property sortable⟩
  none

structure Projection (c : Stage) (s : Advanced.Select) (orders : List Advanced.OrderBy) where
  columns : List Col
  typed : Aligned (Target c) s.items columns
  inputs : ∀ o ∈ orders, OrderInput c columns o
  ordered : AggregateContract.OrdersValid .basicV37 c.catalog [] c.scope c.keys columns orders []

/-- count() without a star or an argument is rejected as wrong-object-type.
Limit this diagnosis to an isolated call with no earlier inputs to resolve. -/
def emptyCount (s : Advanced.Select) : Bool := Id.run do
  let [.expression (.pgScalar (.appliedWindow (.inline spec)) [.call path []]) _] := s.items
    | return false
  return builtinName path == some "count" && spec == ({} : WindowSpecification) &&
    s.groupBy.isEmpty && s.whereClause.isNone

inductive Outcome (c : Stage) (s : Advanced.Select) (orders : List Advanced.OrderBy) where
  | projected (projection : Projection c s orders)
  | missingStar (empty : emptyCount s = true)

def assess? (c : Stage) (s : Advanced.Select) (orders : List Advanced.OrderBy) :
    Option (Outcome c s orders) := do
  if empty : emptyCount s then return .missingStar empty
  let typed ← list? (target? c) s.items
  let inputs ← all? (orderInput? c typed.val) orders
  let sorted ← (AggregateContract.checkOrders .basicV37 c.catalog [] c.scope c.keys typed.val
    1024 orders).toOption
  if closed : sorted.val = [] then
    return .projected ⟨_,typed.property,inputs.down,closed ▸ sorted.property⟩
  none

structure Judgment (schema : String) (q : Q) where
  select : Advanced.Select
  parsed : select? q = some select
  cat : Catalog
  supplied : Advanced.decodeCatalogJson schema = .ok cat
  environment : EnvironmentEvidence .basicV37 cat []
  scope : S
  bound : SourceValid .basicV37 cat [] [] select.source scope []
  filtered : PredicateValidCore NoSubqueries .basicV37 [] [] scope select.whereClause []
  keys : List WindowColumn
  groups : AggregateContract.GroupKeys .basicV37 cat [] scope select.groupBy keys
  outcome : Outcome ⟨cat,scope,grouped select,keys⟩ select q.orderBy

def derive? (schema : String) (q : Q) : Option (Judgment schema q) := do
  let ⟨s,parsed⟩ ← (select? q).attach
  let .ok _ := RenderContract.inspectQuery q | none
  let doc ← (Lean.Json.parse schema).toOption
  guard ((← doc.getObj?.toOption).size == 1)
  match supplied : Advanced.decodeCatalogJson schema with
  | .error _ => none
  | .ok cat =>
    let env ← (checkEnvironment .basicV37 cat []).toOption
    let src ← (checkSource 1024 .basicV37 cat [] [] s.source).toOption
    let predicate ← (checkPredicateCore NoSubqueries [] noSubqueryChecker
      1024 .basicV37 [] src.scope s.whereClause).toOption
    let groups ← (AggregateContract.checkGroups .basicV37 cat [] src.scope 1024 s.groupBy).toOption
    if sourceUses : src.uses = [] then
      if predUses : predicate.val = [] then
        let outcome ← assess? ⟨cat,src.scope,grouped s,groups.val⟩ s q.orderBy
        return ⟨s,parsed,cat,supplied,env.down,src.scope,sourceUses ▸ src.valid,
          predUses ▸ predicate.property,groups.val,groups.property,outcome⟩
    none

structure Certificate (q : Q) where
  schema : String
  result : Judgment schema q

def check? (schema : String) (q : Q) : Option (Certificate q) :=
  (derive? schema q).map (fun result => ⟨schema,result⟩)

def Certificate.columns (c : Certificate q) : List OutputColumn :=
  match c.result.outcome with
  | .projected p => p.columns
  | .missingStar _ => []

def Certificate.issue (c : Certificate q) : Option Diagnostic :=
  match c.result.outcome with
  | .projected _ => none
  | .missingStar _ => some ⟨"postgresql.42809","The zero-argument count aggregate requires a star"⟩

theorem checkedInput (h : check? schema q = some cert) :
    Advanced.decodeCatalogJson schema = .ok cert.result.cat ∧
    SourceValid .basicV37 cert.result.cat [] [] cert.result.select.source cert.result.scope [] := by
  obtain ⟨proof,_,eq⟩ := Option.map_eq_some_iff.mp h
  subst cert
  exact ⟨proof.supplied,proof.bound⟩

theorem Certificate.projected (c : Certificate q) (ok : c.issue = none) :
    Aligned (Target ⟨c.result.cat,c.result.scope,grouped c.result.select,c.result.keys⟩)
      c.result.select.items c.columns := by
  unfold issue at ok
  unfold columns
  cases state : c.result.outcome with
  | missingStar _ => simp [state] at ok
  | projected p => exact p.typed

theorem Certificate.atPosition (c : Certificate q) (ok : c.issue = none)
    {i : Nat} (found : c.result.select.items[i]? = some item) :
    ∃ col, c.columns[i]? = some col ∧
      Target ⟨c.result.cat,c.result.scope,grouped c.result.select,c.result.keys⟩ item col :=
  (c.projected ok).atIndex found

theorem Certificate.rejected (c : Certificate q) (failure : c.issue = some diagnostic) :
    emptyCount c.result.select = true ∧ diagnostic.code = "postgresql.42809" ∧ c.columns = [] := by
  unfold issue at failure
  unfold columns
  cases state : c.result.outcome with
  | projected _ => simp [state] at failure
  | missingStar empty =>
    simp [state] at failure
    subst diagnostic
    exact ⟨empty,rfl,rfl⟩

end SQLean.SuppliedWindowExpressions
