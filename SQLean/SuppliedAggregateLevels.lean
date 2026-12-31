import SQLean.AggregateContract.Spec
import SQLean.SelectContract.Checker
import SQLean.PLpgSQL.LocalValue
import SQLean.SchemaJson

/-! Aggregate ownership in numeric SELECTs over an explicit table catalog.
A column is tagged with its lexical distance while resolving names. Closing a
subquery removes exactly one level. The aggregate's arguments, ORDER BY and
FILTER all contribute to its owner. WHERE affects a containing sublink, but
does not change which SELECT owns a neighboring aggregate. -/
namespace SQLean.SuppliedAggregateLevels
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-aggregate-levels-v0.1"

def conditions := [
  "The supplied table names, column types and visible aliases describe the input relations. PostgreSQL 16.15 has its stock aggregate, function and operator candidates with no competing overloads or functional dependencies.",
  "This checks binding and result types. Permissions, evaluation, scalar subquery cardinality and runtime errors are external."]

private def identifier (n : Name) := !n.isEmpty && n.utf8ByteSize < 64

/-- Occurrences with the same column spelling in two joined relations
have different identities even if their SQL types are equal. -/
structure Ref where
  depth : Nat
  relation : Name
  field : Name
  deriving BEq, DecidableEq

structure Uses where
  free : List Ref := []
  aggregates : List Nat := []
  groupingError : Bool := false
  hasAggregate : Bool := false
  hasTable : Bool := false
  cteLevels : List Nat := []
  cteError : Bool := false

def Uses.combine (a b : Uses) : Uses :=
  ⟨a.free ++ b.free, a.aggregates ++ b.aggregates, a.groupingError || b.groupingError,
   a.hasAggregate || b.hasAggregate, a.hasTable || b.hasTable,
   a.cteLevels ++ b.cteLevels,a.cteError || b.cteError⟩

private def lower : Nat → Option Nat
  | 0 => none
  | n+1 => some n

def Uses.leave (u : Uses) : Uses :=
  {u with
    free := u.free.filterMap fun r => (lower r.depth).map fun d => {r with depth := d}
    aggregates := u.aggregates.filterMap lower
    cteLevels := u.cteLevels.filterMap lower}

def Uses.owner (u : Uses) : Nat :=
  ((u.free.map (·.depth) ++ u.aggregates).min?).getD 0

/-- An aggregate covers the variables of its own query. An outer
reference in a local aggregate is still visible for the outer query's
grouping check. -/
def Uses.aggregate (u : Uses) : Uses :=
  let level := u.owner
  {u with
    free := u.free.filter (·.depth != level)
    aggregates := level :: u.aggregates
    hasAggregate := true
    cteError := u.cteError || u.cteLevels.any (· < level)
    groupingError := u.groupingError || u.aggregates.contains level}

theorem Uses.crossesCTE (u : Uses) (used : level ∈ u.cteLevels) (crossed : level < u.owner) :
    u.aggregate.cteError = true := by
  simp only [aggregate, Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨level,used,decide_eq_true crossed⟩

theorem Uses.nested (u : Uses) (same : u.owner ∈ u.aggregates) :
    u.aggregate.groupingError = true := by
  simp [aggregate,same]

theorem Uses.covered (u : Uses) (h : r ∈ u.aggregate.free) : r.depth ≠ u.owner := by
  simpa using (List.mem_filter.mp h).2

structure Value where
  column : OutputColumn
  uses : Uses := {}

structure Rows where
  columns : List OutputColumn
  uses : Uses := {}

abbrev Scopes := List SelectContract.Scope
abbrev Subquery := Scopes → Advanced.Query → Option Rows

/-- Lookup commits to the first matching qualifier, including a qualifier
that has no such attribute. For an unqualified name, stop at the first
level having a match, even if it is ambiguous. -/
private def lookup (q : Option Name) (n : Name) (ns : Option Name) :
    Nat → Scopes → Option (Ref × OutputColumn)
  | _, [] => none
  | d, s :: ss => do
    let localName := match q with
      | none => s.output.any (·.name == n)
      | some rel => !(s.matchingRelations rel ns).isEmpty
    if !localName then return ← lookup q n ns (d+1) ss
    let [c] := (s.columns q ns).filter (·.name == n) | none
    let [r] := s.relations.filter (fun r => r.visible && (q.all fun a => r.matches a ns) &&
      r.columns.any (·.name == n)) | none
    return (⟨d,r.name,n⟩,c)

private def field? (scopes : Scopes) (e : Advanced.Expr) : Option (Ref × OutputColumn) := do
  let .column q n ns := e | none
  guard (identifier n && q.all identifier && ns.all identifier && (ns.isNone || q.isSome))
  guard (!["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n)
  lookup q n ns 0 scopes

private def number (t : ScalarType) := t.numericRank.isSome

private def aggregateFn : Name → Option AggregateFn
  | "min" => some .min
  | "max" => some .max
  | "sum" => some .sum
  | "avg" => some .avg
  | "count" => some .count
  | _ => none

private def signature (fn : AggregateFn) (arg : Value) (extra : Uses) : Option Value := do
  guard (number arg.column.type.base || (fn == .count && arg.column.type.base == .bool))
  let ty ← aggregateSignature fn arg.column.type.base
  return ⟨⟨AggregateContract.name fn,⟨ty,fn != .count⟩,none⟩,(arg.uses.combine extra).aggregate⟩

private def aggregate? (read : Advanced.Expr → Option Value) (e : Advanced.Expr)
    (filterUses : Uses) : Option Value := do
  match e with
  | .countAll => return ⟨⟨"count",⟨.int64,false⟩,none⟩,filterUses.aggregate⟩
  | .aggregate fn expr _ => signature fn (← read expr) filterUses
  | .call path [expr] =>
    let name ← builtinName path
    let arg ← read expr
    if name == "bool_or" || name == "bool_and" then
      guard (arg.column.type.base == .bool)
      return ⟨⟨name,⟨.bool,true⟩,none⟩,(arg.uses.combine filterUses).aggregate⟩
    signature (← aggregateFn name) arg filterUses
  | .pgScalar (.orderedCall path [none] [ordering]) [expr,sort] =>
    guard ordering.direction.stock
    let key ← read sort
    guard (number key.column.type.base)
    signature (← aggregateFn (← builtinName path)) (← read expr) (key.uses.combine filterUses)
  | _ => none

private def leaf (t : ScalarType) (label := "?column?") : Value :=
  ⟨⟨label,⟨t,false⟩,none⟩,{}⟩

private def expression (sub : Subquery) (scopes : Scopes) :
    Nat → Advanced.Expr → Option Value
  | 0,_ => none
  | k+1,e => do
    let read := expression sub scopes k
    match e with
    | .column .. =>
      let (r,c) ← field? scopes e
      return ⟨c,{free := [r]}⟩
    | .literal (.int n) =>
      guard (n ≤ 9223372036854775807)
      return leaf (if n ≤ 2147483647 then .int32 else .int64)
    | .literal (.bool _) => return leaf .bool
    | .call path [] =>
      guard (builtinName path == some "random")
      return leaf .doublePrecision "random"
    | .binary op x y =>
      let a ← read x
      let b ← read y
      let t := a.column.type
      let u := b.column.type
      guard ((number t.base && number u.base && AggregateContract.numericOperation op) ||
        (t.base == .bool && u.base == .bool && [BinOp.and,.or,.eq,.ne].contains op))
      let some ty ← binarySignature op (some t) (some u) | none
      return ⟨⟨"?column?",ty,none⟩,a.uses.combine b.uses⟩
    | .scalarQuery q =>
      let rs ← sub scopes q
      let [c] := rs.columns | none
      return ⟨nullableColumn c,rs.uses.leave⟩
    | .exists q =>
      let rs ← sub scopes q
      return ⟨⟨"exists",⟨.bool,false⟩,none⟩,rs.uses.leave⟩
    | .filteredAggregate a pred =>
      let v ← read pred
      guard (v.column.type.base == .bool)
      aggregate? read a v.uses
    | _ => aggregate? read e {}

private def condition (read : Advanced.Expr → Option Value) : Option Advanced.Expr → Option Uses
  | none => some {}
  | some e => do
    let v ← read e
    guard (v.column.type.base == .bool)
    return v.uses

private def star (scope : SelectContract.Scope) (q ns : Option Name) : Option Rows := do
  let cols := scope.starColumns q ns
  guard (!cols.isEmpty && q.all identifier && ns.all identifier)
  let relations := scope.relations.filter fun r => r.visible && q.all (fun a => r.matches a ns)
  let refs := relations.flatMap fun r => r.columns.map fun c => Ref.mk 0 r.name c.name
  guard (refs.length == cols.length)
  return ⟨cols,{free := refs}⟩

private def target (read : Advanced.Expr → Option Value) (e : Advanced.Expr) : Option Value := do
  if let .call path [.literal (.int x),.literal (.int y)] := e then
    if builtinName path == some "generate_series" then
      guard (x ≤ 2147483647 && y ≤ 2147483647)
      return leaf .int32 "generate_series"
  read e

private def targets (scope : SelectContract.Scope) (read : Advanced.Expr → Option Value)
    (items : List Advanced.SelectItem) : Option Rows := do
  let mut cols := #[]
  let mut uses : Uses := {}
  -- PostgreSQL pads simultaneous set-returning calls with NULLs.
  -- This fragment models a single series only.
  let mut series := false
  for item in items do
    match item with
    | .all q ns =>
      let rs ← star scope q ns
      cols := cols ++ rs.columns.toArray
      uses := uses.combine rs.uses
    | .expression e alias =>
      guard (alias.all identifier)
      if let .call path _ := e then
        if builtinName path == some "generate_series" then
          guard (!series)
          series := true
      let v ← target read e
      cols := cols.push {v.column with name := alias.getD v.column.name}
      uses := uses.combine v.uses
    guard (cols.size ≤ 1664)
  guard (!cols.isEmpty)
  return ⟨cols.toList,uses⟩

structure Input where
  scope : SelectContract.Scope
  uses : Uses

/-- The fragment admits one nonrecursive WITH definition in scope.
The CTE does not participate in determining an aggregate's owner.
If a sublink in an aggregate uses it, it must remain reachable after
the aggregate moves. -/
structure Visible where
  bindings : CTEEnv := []
  distance : Nat := 0
  hasTable : Bool := false
  hasAggregate : Bool := false

def Visible.enter (v : Visible) : Visible := {v with distance := v.distance + 1}

def Visible.references (v : Visible) : Option Advanced.From → Uses
  | some (.table name _ _ schema) =>
    if schema.isNone && (v.bindings.lookup name).isSome then
      {cteLevels := [v.distance], hasTable := v.hasTable, hasAggregate := v.hasAggregate}
    else {hasTable := true}
  | _ => {}

def Uses.clean (u : Uses) := !u.groupingError && !u.cteError

/-- In particular, a nested SELECT in a non-lateral FROM item gets no
parent scope. VALUES and base relations reuse the ordinary source rules. -/
inductive SourceIn (tables : Catalog) (env : Visible) (sub : Subquery) : Option Advanced.From → Input → Prop where
  | plain (source : SourceValid .basicV37 tables [] env.bindings src scope []) :
      SourceIn tables env sub src ⟨scope,env.references src⟩
  | derived (named : identifier alias = true) (checked : sub [] q = some rs)
      (clean : rs.uses.clean = true) :
      SourceIn tables env sub (some (.derived q alias [] false))
        ⟨.ofOutput alias rs.columns,rs.uses.leave⟩
  | join {joinCond : Advanced.JoinCondition}
      (left : SourceIn tables env sub (some a) l) (right : SourceIn tables env sub (some b) r)
      (on : ((k == JoinKind.cross && (joinCond == .comma || joinCond == .none)) ||
          (k != .cross && joinCond == .on (.literal (.bool true)))) = true)
      (separate : ((l.scope.relations ++ r.scope.relations).map (·.name)).Nodup) :
      SourceIn tables env sub (some (.join k a b joinCond))
        ⟨joinScope k l.scope r.scope,l.uses.combine r.uses⟩

private def sourceIn? (tables : Catalog) (env : Visible) (sub : Subquery) :
    (fuel : Nat) → (src : Option Advanced.From) → Option {b // SourceIn tables env sub src b}
  | 0,_ => none
  | k+1,src => do
    match eq : src with
    | some (.join kind a b joinCond) =>
      let l ← sourceIn? tables env sub k (some a)
      let r ← sourceIn? tables env sub k (some b)
      if on : ((kind == .cross && (joinCond == .comma || joinCond == .none)) ||
          (kind != .cross && joinCond == .on (.literal (.bool true)))) = true then
        if sep : ((l.val.scope.relations ++ r.val.scope.relations).map (·.name)).Nodup then
          return ⟨_,eq.symm ▸ SourceIn.join l.property r.property on sep⟩
      none
    | some (.derived q alias [] false) =>
      if q.body matches .select _ then
        if label : identifier alias = true then
          let ⟨rs,h⟩ ← (sub [] q).attach
          if clean : rs.uses.clean = true then
            return ⟨_,eq.symm ▸ SourceIn.derived label h clean⟩
        none
      else none
    | _ =>
      let supported : Bool := match src with
        | none | some (.table ..) => true
        | some (.derived q _ _ false) => env.bindings.isEmpty && (q.body matches .values _)
        | _ => false
      guard supported
      let .ok c := checkSource 1024 .basicV37 tables [] env.bindings src | none
      if clean : c.uses = [] then
        return ⟨_,SourceIn.plain (clean ▸ c.valid)⟩
      none

private def bound : Option Advanced.Expr → Bool
  | none => true
  | some (.literal (.int n)) => n ≤ 9223372036854775807
  | _ => false

private def key? (scope : SelectContract.Scope) (e : Advanced.Expr) : Option Ref := do
  let (r,c) ← field? [scope] e
  guard (number c.type.base || c.type.base == .bool)
  return r

private def ordered (s : SelectContract.Scope) (out : List OutputColumn)
    (keys : List Ref) (distinct : Bool) (o : Advanced.OrderBy) : Bool :=
  o.direction.stock && ((AggregateContract.sortTarget out o.expr).any AggregateContract.sortable ||
    (!distinct && (key? s o.expr).any keys.contains &&
      match o.expr with
      | .column none n none => out.all (·.name != n)
      | _ => true))

private def select? (sub : Subquery) (outer : Scopes) (input : Input)
    (q : Advanced.Query) (s : Advanced.Select) : Option Rows := do
  guard (!q.recursive && s.distinctOn.isEmpty && q.locking.isEmpty &&
    bound q.limit && bound q.offset)
  let read := expression sub (input.scope :: outer) 128
  let cols ← targets input.scope read s.items
  let pred ← condition read s.whereClause
  let having ← condition read s.having
  let keys ← s.groupBy.mapM (key? input.scope)
  guard (cols.columns.length + s.groupBy.length + q.orderBy.length ≤ 1664)
  guard ((!s.distinct || cols.columns.all AggregateContract.sortable) &&
    q.orderBy.all (ordered input.scope cols.columns keys s.distinct))
  let after := cols.uses.combine having
  let grouped := !keys.isEmpty || s.having.isSome || after.aggregates.contains 0
  let ungrouped := grouped && after.free.any fun r => r.depth == 0 && !keys.contains r
  let all := (after.combine pred).combine input.uses
  -- A local WITH violation is raised while transforming the call, before
  -- checking ungrouped columns. Defer if earlier binding errors compete.
  guard (!(all.cteError && (all.groupingError || pred.aggregates.contains 0)))
  let uses := {all with
    groupingError := all.groupingError || pred.aggregates.contains 0 || ungrouped}
  return ⟨cols.columns,uses⟩

/-- A nonrecursive WITH item is checked in the *previous* environment.
Its renamed columns are visible to the main SELECT and its sublinks.
The body must not depend on any surrounding query columns. -/
inductive Bindings (sub : Visible → Subquery) (env : Visible) (outer : Scopes) :
    List Advanced.CTE → Visible → Prop where
  | empty : Bindings sub env outer [] env
  | ordinary (single : env.bindings = []) (named : identifier c.name = true)
      (ordinary : c.options.traversal = false)
      (checked : sub env.enter (.empty :: outer) c.query = some rs)
      (clean : rs.uses.clean = true)
      (independent : rs.uses.leave.free = [] ∧ rs.uses.leave.aggregates = [])
      (aliases : ColumnAliasesValid c.columns rs.columns) :
      Bindings sub env outer [c]
        ⟨[⟨c.name,renameOutput c.columns rs.columns,.ordinary⟩],0,rs.uses.hasTable,rs.uses.hasAggregate⟩

private def bindings? (sub : Visible → Subquery) (env : Visible) (outer : Scopes) :
    (cs : List Advanced.CTE) → Option {result // Bindings sub env outer cs result}
  | [] => some ⟨env,.empty⟩
  | [c] => do
    if single : env.bindings = [] then
      if named : identifier c.name = true then
        if ordinary : c.options.traversal = false then
          let ⟨rs,h⟩ ← (sub env.enter (.empty :: outer) c.query).attach
          if clean : rs.uses.clean = true then
            if independent : rs.uses.leave.free = [] ∧ rs.uses.leave.aggregates = [] then
              if aliases : ColumnAliasesValid c.columns rs.columns then
                guard (c.columns.all identifier)
                return ⟨_,.ordinary single named ordinary h clean independent aliases⟩
    none
  | _ => none

/-- A SELECT derivation retains the exact AST, its input namespace and
all free variables and aggregate levels before the scope is closed. -/
structure Derivation (tables : Catalog) (sub : Visible → Subquery) (env : Visible)
    (outer : Scopes) (q : Advanced.Query) where
  select : Advanced.Select
  parsed : q.body = .select select
  visible : Visible
  bindings : Bindings sub env outer q.ctes visible
  input : Input
  source : SourceIn tables visible (sub visible.enter) select.source input
  result : Rows
  analyzed : select? (sub visible.enter) outer input q select = some result
  width : result.columns.length ≤ 1664

theorem SourceIn.table {b : Input} (h : SourceIn tables env sub (some (.table t alias cols ns)) b) :
    SourceValid .basicV37 tables [] env.bindings (some (.table t alias cols ns)) b.scope [] := by
  cases h with
  | plain evidence => exact evidence

theorem Derivation.table (d : Derivation tables sub env outer q)
    (h : d.select.source = some (.table t alias cols ns)) :
    SourceValid .basicV37 tables [] d.visible.bindings (some (.table t alias cols ns)) d.input.scope [] := by
  have bound := d.source
  rw [h] at bound
  exact bound.table

private def derive? (tables : Catalog) (sub : Visible → Subquery) (env : Visible)
    (outer : Scopes) (q : Advanced.Query) : Option (Derivation tables sub env outer q) := do
  match parsed : q.body with
  | .select s =>
    let visible ← bindings? sub env outer q.ctes
    let child := sub visible.val.enter
    let src ← sourceIn? tables visible.val child 64 s.source
    let ⟨out,analysis⟩ ← (select? child outer src.val q s).attach
    if width : out.columns.length ≤ 1664 then
      return ⟨s,parsed,visible.val,visible.property,src.val,src.property,out,analysis,width⟩
    none
  | _ => none

def rows? (tables : Catalog) : Nat → Visible → Subquery
  | 0,_,_,_ => none
  | k+1,env,outer,q => (derive? tables (rows? tables k) env outer q).map (·.result)

theorem rows_derived (h : rows? tables (k+1) env outer q = some rs) :
    ∃ d : Derivation tables (rows? tables k) env outer q, d.result = rs := by
  obtain ⟨d,_,equal⟩ := Option.map_eq_some_iff.mp h
  exact ⟨d,equal⟩

/-- A hypothetical-set rank with unequal counts of direct and ordered
arguments has no matching stock signature. Check all column references
before using this arity failure. -/
private def mismatched (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .pgScalar (.withinGroup order) (.call path [.literal (.int n)] :: keys) =>
    builtinName path == some "rank" && n ≤ 2147483647 && keys.length > 1 && keys.length ≤ 99 &&
    order.length == keys.length && order.all (·.direction.stock) &&
    keys.all fun key => (field? [scope] key).any fun c =>
      c.2.type.base == .name || number c.2.type.base
  | _ => false

inductive IncorrectArity (tables : Catalog) : Advanced.Query → Prop where
  | rank (source : SourceIn tables {} (rows? tables 32 {}) (some src) input)
      (physical : input.uses.hasTable = true) (missing : mismatched input.scope e = true) :
      IncorrectArity tables
        ⟨.select ⟨[.expression e alias],some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩

private def incorrect? (tables : Catalog) (q : Advanced.Query) : Option (PLift (IncorrectArity tables q)) := do
  match eq : q with
  | ⟨.select ⟨[.expression e _],some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (e matches .pgScalar (.withinGroup _) _)
    let c ← sourceIn? tables {} (rows? tables 32 {}) 64 (some src)
    if physical : c.val.uses.hasTable = true then
      if h : mismatched c.val.scope e = true then
        return ⟨eq.symm ▸ IncorrectArity.rank c.property physical h⟩
    none
  | _ => none

inductive Decision (tables : Catalog) (q : Advanced.Query) where
  | arity (invalid : IncorrectArity tables q)
  | analyzed (d : Derivation tables (rows? tables 32) {} [] q)
      (eligible : d.result.uses.hasAggregate && d.result.uses.hasTable)

structure Certificate (q : Advanced.Query) where
  tables : Catalog
  environment : EnvironmentEvidence .basicV37 tables []
  decision : Decision tables q

def Certificate.issue (c : Certificate q) : Option Diagnostic :=
  match c.decision with
  | .arity _ => some ⟨"postgresql.42883","No matching hypothetical-set aggregate signature"⟩
  | .analyzed d _ =>
    if d.result.uses.cteError then
      some ⟨"postgresql.0A000","An outer-level aggregate cannot use a nested CTE"⟩
    else if d.result.uses.groupingError then
      some ⟨"postgresql.42803","Aggregate nesting, placement or grouping fails at its owning SELECT"⟩
    else none

def Certificate.columns (c : Certificate q) : List OutputColumn :=
  match c.decision with
  | .arity _ => []
  | .analyzed d _ => if d.result.uses.clean then d.result.columns else []

theorem Certificate.accepted (c : Certificate q) (ok : c.issue = none) :
    ∃ d : Derivation c.tables (rows? c.tables 32) {} [] q,
      d.result.uses.clean = true ∧ c.columns = d.result.columns ∧ c.columns.length ≤ 1664 := by
  unfold issue at ok
  unfold columns
  cases hx : c.decision with
  | arity invalid => simp [hx] at ok
  | analyzed d eligible =>
    have good : d.result.uses.clean = true := by
      cases h : d.result.uses.groupingError <;> cases h' : d.result.uses.cteError <;> simp_all [Uses.clean]
    exact ⟨d,good,by simp [good],by simpa [good] using d.width⟩

def check? (schema : String) (q : Advanced.Query) : Option (Certificate q) := do
  guard (PLpgSQL.LocalValue.tablesOnly schema)
  let tables ← (Advanced.decodeCatalogJson schema).toOption
  let .ok env := checkEnvironment .basicV37 tables [] | none
  if let some proof := incorrect? tables q then return ⟨tables,env.down,.arity proof.down⟩
  let d ← derive? tables (rows? tables 32) {} [] q
  if eligible : d.result.uses.hasAggregate && d.result.uses.hasTable then
    return ⟨tables,env.down,.analyzed d eligible⟩
  none

/-- The catalog in the derivation is exactly the one decoded from the
supplied JSON, even for a diagnostic. No table is synthesized by lookup. -/
theorem checked_catalog (h : check? schema q = some cert) :
    PLpgSQL.LocalValue.tablesOnly schema = true ∧
    (Advanced.decodeCatalogJson schema).toOption = some cert.tables := by
  unfold check? at h
  cases ok : PLpgSQL.LocalValue.tablesOnly schema
  · rw [ok] at h
    contradiction
  simp [guard,ok] at h
  cases decoded : (Advanced.decodeCatalogJson schema).toOption <;> simp [decoded] at h
  split at h <;> simp_all
  split at h <;> simp_all
  · exact congrArg Certificate.tables h
  obtain ⟨d,_,step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> simp at step
  exact congrArg Certificate.tables step

end SQLean.SuppliedAggregateLevels
