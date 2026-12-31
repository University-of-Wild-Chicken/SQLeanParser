import SQLean.GroupingContract
import SQLean.OrderedAggregateContract
import SQLean.SchemaJson
import SQLean.PLpgSQL.LocalValue

/-! Grouped scalar expressions on supplied relations. The source namespace,
the set of expressions eligible for GROUPING, and the nullable values left
after an alternative omits a key are separate parts of the judgment. -/
namespace SQLean.SuppliedGroupExpressions
open Advanced SelectContract
open AggregateContract (GroupShape groupingShape sortable sortTarget)
open GroupingContract (Frame)

def profileName := "sqlean-pg16-supplied-group-expressions-v0.1"

def conditions := [
  "The supplied tables and aliases give the visible relations. Their descriptors and the stock PostgreSQL 16.15 types, casts, operators, aggregates and collations are unchanged.",
  "GROUPING uses the keys of its owning SELECT. An omitted key can be NULL. The contract checks analysis and output types. It does not predict row counts, values, or execution failures."]

abbrev E := Advanced.Expr
abbrev Q := Advanced.Query
abbrev Item := Advanced.SelectItem
abbrev Env := SelectContract.Scope
abbrev Col := SelectContract.OutputColumn

private def ident (n : Name) := !n.isEmpty && n.utf8ByteSize < 64

private def column (s : Env) : E → Bool
  | .column q n none => ident n && q.all ident &&
    !["tableoid","ctid","xmin","cmin","xmax","cmax"].contains n &&
    ((s.columns q).filter (·.name == n)).length == 1
  | _ => false

private def groupedKey (s : Env) : E → Bool
  | .cast x _ => column s x
  | .call f [x] => builtinName f == some "length" && column s x
  | .binary .add x (.literal (.int _)) | .concat x (.literal (.text _)) => column s x
  | e => column s e

/-- Resolve SQL92 ordinals before typing keys. A constant target can
itself become nullable when omitted from an alternative. A key that
looks like a name must resolve in the input namespace here. -/
private def resolve (s : Env) (items : List Item) (key : E) : Option E := do
  match key with
  | .literal (.int (i+1)) =>
    let .expression e _ ← items[i]? | none
    guard (groupedKey s e || (e matches .literal (.int _)))
    return e
  | _ => guard (groupedKey s key); return key

def frame? (s : Env) (items : List Item) (groups : List E) : Option Frame := do
  guard (!groups.isEmpty && !items.isEmpty && items.all fun i => i matches .expression ..)
  let g ← groupingShape groups
  let keys ← g.keys.mapM (resolve s items)
  let mandatory ← g.mandatory.mapM (resolve s items)
  guard (items.length + keys.length ≤ 1664)
  return ⟨s,⟨keys,mandatory,g.count⟩⟩

private def one (e : E) (alias : Option Name := none) : Q :=
  {body := .select {items := [.expression e alias]}}

/-- The right-hand query contributes one column to the lateral source.
The nested scalar SELECT has no FROM, predicates, grouping or pagination,
so the qualified reference belongs to the left range. -/
inductive Source (tables : Catalog) : Option Advanced.From → Env → Prop where
  | ordinary (checked : SourceValid .basicV37 tables [] [] src scope []) : Source tables src scope
  | lateral (left : SourceValid .basicV37 tables [] [] (some src) scope [])
      (names : ident alias && ident name && (scope.matchingRelations alias).isEmpty)
      (ref : column scope (.column (some qualifier) field) = true)
      (project : ItemsValidCore NoSubqueries .basicV37 [] [] scope
        [.expression (.column (some qualifier) field) (some name)] cols []) :
      Source tables (some (.join .cross src
        (.derived (one (.scalarQuery (one (.column (some qualifier) field))) (some name)) alias [] true)
        .none)) (scope ++ SelectContract.Scope.ofOutput alias cols)

private def source? (tables : Catalog) (src : Option Advanced.From) :
    Option {s // Source tables src s} := do
  if let .ok a := checkSource 1024 .basicV37 tables [] [] src then
    if clean : a.uses = [] then return ⟨a.scope,.ordinary (clean ▸ a.valid)⟩
  match eq : src with
  | some (.join .cross left
      (.derived ⟨.select ⟨[.expression (.scalarQuery
        ⟨.select ⟨[.expression (.column (some v) n none) none],none,none,[],none,false,[]⟩,
          [],false,[],none,none,[],false⟩) (some name)],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ alias [] true) .none) =>
    let ref := Advanced.Expr.column (some v) n
    let .ok a := checkSource 1024 .basicV37 tables [] [] (some left) | none
    let .ok b := checkStoredItems 1024 .basicV37 a.scope [.expression ref (some name)] | none
    if h : a.uses = [] ∧ b.uses = [] ∧
        (ident alias && ident name && (a.scope.matchingRelations alias).isEmpty) = true ∧
        column a.scope ref = true then
      return ⟨a.scope ++ SelectContract.Scope.ofOutput alias b.output,by
        rw [eq]
        exact .lateral (h.1 ▸ a.valid) h.2.2.1 h.2.2.2 (h.2.1 ▸ b.valid)⟩
    none
  | _ => none

private def localAggregate (s : Env) : E → Bool
  | .countAll => true
  | .aggregate _ x _ => column s x
  | .filteredAggregate (.aggregate _ x _) _ => column s x
  | _ => false

private def compareScope (a b : Col) : Env :=
  SelectContract.Scope.ofOutput "cmp" [{a with name := "a"}, {b with name := "b"}]

private def comparison (op : BinOp) : E :=
  .binary op (.column (some "cmp") "a") (.column (some "cmp") "b")

/-- An aggregate in a subquery predicate is allowed here only if
the argument variables bind at the parent aggregate level. -/
inductive OuterComparison (tables : Catalog) (parent : Env) : Q → Prop where
  | test (source : SourceValid .basicV37 tables [] [] src s [])
      (side : OrderedAggregateContract.aggregateVars s parent agg = some .parent)
      (owned : localAggregate parent agg = true)
      (typed : AggregateContract.ValueValid .basicV37 tables [] parent [] agg a [])
      (localRef : column s arg = true)
      (field : ItemsValidCore NoSubqueries .basicV37 [] [] s [.expression arg none] [b] [])
      (test : PredicateValidCore NoSubqueries .basicV37 [] [] (compareScope a b) (some (comparison op)) []) :
      OuterComparison tables parent
        ⟨.select ⟨[.expression (.literal (.int 1)) none],src,some (.binary op agg arg),[],none,false,[]⟩,
          [],false,[],none,none,[],false⟩

private def outerComparison? (tables : Catalog) (parent : Env) (q : Q) :
    Option (PLift (OuterComparison tables parent q)) := do
  match eq : q with
  | ⟨.select ⟨[.expression (.literal (.int 1)) none],src,some (.binary op agg arg),[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] src | none
    if ok : s.uses = [] ∧ OrderedAggregateContract.aggregateVars s.scope parent agg = some .parent ∧
        localAggregate parent agg = true ∧ column s.scope arg = true then
      let .ok ⟨a,us,typed⟩ := AggregateContract.checkValue .basicV37 tables [] parent [] 1024 agg | none
      let .ok b := checkStoredItems 1024 .basicV37 s.scope [.expression arg none] | none
      match single : b.output with
      | [col] =>
        let .ok pred := checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 []
          (compareScope a col) (some (comparison op)) | none
        if clean : us = [] ∧ b.uses = [] ∧ pred.val = [] then
          return ⟨by
            rw [eq]
            exact .test (ok.1 ▸ s.valid) ok.2.1 ok.2.2.1 (clean.1 ▸ typed) ok.2.2.2
              (single ▸ clean.2.1 ▸ b.valid) (clean.2.2 ▸ pred.property)⟩
        none
      | _ => none
    none
  | _ => none

private def nullExtend (c : Col) : Col := {c with type := {c.type with nullable := true}}

private def keyColumn (f : Frame) (e : E) (c : Col) :=
  if f.shape.mandatory.contains e then c else nullExtend c

private def maskColumn : Col := ⟨"grouping",⟨.int32,false⟩,none⟩
private def existsColumn : Col := ⟨"exists",⟨.bool,false⟩,none⟩

private def mask? (e : E) : Option E := do
  match e with
  | .pgScalar (.groupingValue _) _ => return e
  | .scalarQuery ⟨.select ⟨[.expression x@(.pgScalar (.groupingValue _) args) none],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    -- Beyond the owning level, PostgreSQL matches Vars, not general
    -- grouping expressions. A constant cannot establish ownership.
    guard (args.all fun a => a matches .column ..)
    return x
  | _ => none

/-- A residual expression may read only a typed key, an aggregate slot,
a grouping mask, a qualified outer variable, or a separately proved
single-column subquery. Key columns are nullable precisely when the
original descriptor permits NULL or a grouping alternative can omit it. -/
inductive Atom (tables : Catalog) (parent : Env) (f : Frame) : E → Col → Prop where
  | key (member : f.shape.keys.contains e = true)
      (typed : ItemsValidCore NoSubqueries .basicV37 [] [] f.scope [.expression e none] [c] [])
      (comparable : sortable c = true) : Atom tables parent f e (keyColumn f e c)
  | mask (shape : mask? e = some v) (owner : GroupingContract.grouping [f] v = true) :
      Atom tables parent f e maskColumn
  | outerRef (unshadowed : (f.scope.matchingRelations v).isEmpty = true)
      (ref : column parent (.column (some v) n) = true)
      (typed : ItemsValidCore NoSubqueries .basicV37 [] [] parent
        [.expression (.column (some v) n) none] [c] []) :
      Atom tables parent f (.column (some v) n) c
  | agg (owned : localAggregate f.scope e = true)
      (value : AggregateContract.ValueValid .basicV37 tables [] f.scope [] e c []) :
      Atom tables parent f e c
  | scalar (source : SourceValid .basicV37 tables [] [] src s [])
      (owned : localAggregate s e = true)
      (value : AggregateContract.ValueValid .basicV37 tables [] s [] e c []) :
      Atom tables parent f (.scalarQuery
       ⟨.select ⟨[.expression e none],src,none,[],none,false,[]⟩,
         [],false,[],none,none,[],false⟩) c
  | existsQuery (checked : OuterComparison tables f.scope q) :
      Atom tables parent f (.exists q) existsColumn

theorem Atom.maskOwner {tables parent f c n args}
    (h : Atom tables parent f (.pgScalar (.groupingValue n) args) c)
    (outside : f.shape.keys.contains (.pgScalar (.groupingValue n) args) = false) :
    GroupingContract.grouping [f] (.pgScalar (.groupingValue n) args) = true ∧ c = maskColumn := by
  cases h with
  | key member => simp [outside] at member
  | mask kind owner =>
    simp [mask?] at kind
    exact ⟨kind.symm ▸ owner,rfl⟩
  | agg owned => contradiction

private def atom? (tables : Catalog) (parent : Env) (f : Frame) (e : E) :
    Option {c // Atom tables parent f e c} := do
  if key : f.shape.keys.contains e = true then
    let .ok a := checkStoredItems 1024 .basicV37 f.scope [.expression e none] | none
    match single : a.output with
    | [c] =>
      if h : a.uses = [] ∧ sortable c = true then
        return ⟨_,.key key (single ▸ h.1 ▸ a.valid) h.2⟩
      none
    | _ => none
  match mask : mask? e with
  | some v =>
    if owner : GroupingContract.grouping [f] v = true then return ⟨_,.mask mask owner⟩
    none
  | none => pure ()
  if owned : localAggregate f.scope e = true then
    let .ok ⟨c,us,valid⟩ := AggregateContract.checkValue .basicV37 tables [] f.scope [] 1024 e | none
    if clean : us = [] then return ⟨c,.agg owned (clean ▸ valid)⟩
    none
  match eq : e with
  | .column (some v) n none =>
    let .ok a := checkStoredItems 1024 .basicV37 parent [.expression (.column (some v) n) none] | none
    match single : a.output with
    | [c] =>
      if h : (f.scope.matchingRelations v).isEmpty = true ∧
          column parent (.column (some v) n) = true ∧ a.uses = [] then
        return ⟨c,eq.symm ▸ Atom.outerRef h.1 h.2.1 (single ▸ h.2.2 ▸ a.valid)⟩
      none
    | _ => none
  | .scalarQuery ⟨.select ⟨[.expression x none],src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok a := checkSource 1024 .basicV37 tables [] [] src | none
    if owned : localAggregate a.scope x = true then
      let .ok ⟨c,us,valid⟩ := AggregateContract.checkValue .basicV37 tables [] a.scope [] 1024 x | none
      if clean : a.uses = [] ∧ us = [] then
        return ⟨c,eq.symm ▸ Atom.scalar (clean.1 ▸ a.valid) owned (clean.2 ▸ valid)⟩
    none
  | .exists q =>
    let checked ← outerComparison? tables f.scope q
    return ⟨_,eq.symm ▸ Atom.existsQuery checked.down⟩
  | _ => none

inductive Atoms (tables : Catalog) (parent : Env) (f : Frame) : List E → List Col → Prop where
  | nil : Atoms tables parent f [] []
  | cons (head : Atom tables parent f e c) (tail : Atoms tables parent f es cs) :
      Atoms tables parent f (e :: es) (c :: cs)

private def atoms? (tables : Catalog) (parent : Env) (f : Frame) :
    (es : List E) → Option {cs // Atoms tables parent f es cs}
  | [] => some ⟨[],.nil⟩
  | e :: es => do
    let head ← atom? tables parent f e
    let tail ← atoms? tables parent f es
    return ⟨head.val :: tail.val,.cons head.property tail.property⟩

private def floatCount (name : List Name) : Bool := builtinName name == some "float8"

private def leaves (keys : List E) : Nat → E → List E
  | 0,_ => []
  | n+1,e =>
    if keys.contains e then [e] else
    match e with
    | .literal _ | .decimal _ | .null => []
    | .binary _ l r | .concat l r => leaves keys n l ++ leaves keys n r
    | .unary _ x | .cast x _ | .isNull x _ => leaves keys n x
    | .call path [.countAll] => if floatCount path then [.countAll] else [e]
    | _ => [e]

private def indexName (n : Nat) := "g" ++ toString n

private def resultScope (cols : List Col) : Env :=
  SelectContract.Scope.ofOutput "grouped" (cols.zipIdx.map fun (c,i) => {c with name := indexName i})

/-- Replace only an already collected leaf. In particular no bare
column from the source can be looked up in the synthetic namespace.
The stock float8(int8) call on COUNT(*) uses the corresponding cast. -/
private def lower (inputs : List E) : Nat → E → Option E
  | 0,_ => none
  | n+1,e => do
    if let some i := inputs.findIdx? (· == e) then
      return .column (some "grouped") (indexName i)
    let recurse := lower inputs n
    match e with
    | .literal _ | .decimal _ | .null => return e
    | .binary op l r => return .binary op (← recurse l) (← recurse r)
    | .concat l r => return .concat (← recurse l) (← recurse r)
    | .isNull x neg => return .isNull (← recurse x) neg
    | .unary op x => return .unary op (← recurse x)
    | .cast x ty => return .cast (← recurse x) ty
    | .call path [.countAll] =>
      guard (floatCount path)
      return .cast (← recurse .countAll) ScalarType.doublePrecision.dataType
    | _ => none

private def aggregateLabel : E → Option Name
  | .countAll => some "count"
  | .aggregate fn .. | .filteredAggregate (.aggregate fn ..) _ => some (AggregateContract.name fn)
  | _ => none

/-- Recover the original expression's output name before replacing
aggregate and subquery references by synthetic columns. A cast preserves
a strong name, even through another cast. -/
private def label : E → Nat × Name
  | .cast arg target =>
    let inherited := label arg
    if inherited.1 ≤ 1 then (1, typeNameLabel target.name) else inherited
  | e =>
    if (mask? e).isSome then (2,"grouping") else
    let inner := match e with
      | .scalarQuery ⟨.select ⟨[.expression x none],_,_,_,_,_,_⟩,[],false,[],none,none,[],false⟩ => x
      | _ => e
    match aggregateLabel inner with
    | some n => (2,n)
    | none => outputLabel e

structure Plan where
  inputs : List E
  targets : List Item
  predicate : Option E

def plan? (f : Frame) (items : List Item) (having : Option E) : Option Plan := do
  let terms ← items.mapM fun x => match x with
    | .expression e _ => some e
    | _ => none
  let inputs := f.shape.keys ++ (terms ++ having.toList).flatMap (leaves f.shape.keys 128)
  guard (inputs.length ≤ 1664)
  let targets ← items.mapM fun i => do
    let .expression e alias := i | none
    let title := alias.getD (label e).2
    guard (ident title)
    return Advanced.SelectItem.expression (← lower inputs 128 e) (some title)
  return ⟨inputs,targets,← having.mapM (lower inputs 128)⟩

private def ordered (out : List Col) (orders : List Advanced.OrderBy) : Bool :=
  orders.all fun o => o.direction.stock && (sortTarget out o.expr).any sortable

/-- A certificate retains the original query and all transformations.
The HAVING predicate is checked in the grouped result environment, with
no access to a target alias. The WHERE predicate uses the input scope. -/
inductive Core (tables : Catalog) (parent : Env) : Q → List Col → Prop where
  | build (source : Source tables src s)
      (whereOK : PredicateValidCore NoSubqueries .basicV37 [] [] s predicate [])
      (frame : frame? s items groups = some f)
      (split : plan? f items having = some p)
      (typed : Atoms tables parent f p.inputs cols)
      (project : ItemsValidCore NoSubqueries .basicV37 [] [] (resultScope cols) p.targets out [])
      (filterOK : PredicateValidCore NoSubqueries .basicV37 [] [] (resultScope cols) p.predicate [])
      (order : ordered out orders = true) :
      Core tables parent ⟨.select ⟨items,src,predicate,groups,having,false,[]⟩,[],false,orders,none,none,[],false⟩ out

private def core? (tables : Catalog) (parent : Env) (q : Q) : Option {out // Core tables parent q out} := do
  match eq : q with
  | ⟨.select ⟨items,src,predicate,groups,having,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    guard (!groups.isEmpty)
    let s ← source? tables src
    let .ok test := checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] s.val predicate | none
    let some ⟨f,hf⟩ := (frame? s.val items groups).attach | none
    let some ⟨p,hp⟩ := (plan? f items having).attach | none
    let cols ← atoms? tables parent f p.inputs
    let .ok out := checkStoredItems 1024 .basicV37 (resultScope cols.val) p.targets | none
    let .ok pred := checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 []
      (resultScope cols.val) p.predicate | none
    if good : test.val = [] ∧ out.uses = [] ∧ pred.val = [] ∧ ordered out.output orders = true then
      return ⟨out.output,eq.symm ▸ Core.build s.property (good.1 ▸ test.property) hf hp cols.property
        (good.2.1 ▸ out.valid) (good.2.2.1 ▸ pred.property) good.2.2.2⟩
    none
  | _ => none

private def lateralScope (s : Env) (name : Name) (out : List Col) :=
  joinScope .left s (SelectContract.Scope.ofOutput name out)

private def lateralOrder (scope : Env) (orders : List Advanced.OrderBy) : Bool :=
  let out := scope.starColumns none
  out.length ≤ 1664 && orders.all fun o =>
    o.direction.stock && match o.expr with
    | .column (some v) n none => column scope o.expr &&
        ((scope.columns (some v)).filter (·.name == n)).all sortable
    | _ => (sortTarget out o.expr).any sortable

private def arrayColumn : Col := ⟨"array",⟨.array (.catalogAtom .anonymousRecord),false⟩,none⟩

/-- The grouped SELECT may supply a derived table. The lateral form
retains the outer namespace and the null extension of the right side.
In the array form, ROW expands the checked child columns together with
a single qualified reference to the enclosing row. -/
inductive Valid (tables : Catalog) : Q → List Col → Prop where
  | direct (checked : Core tables .empty q out) : Valid tables q out
  | derived (name : ident alias = true) (child : Core tables .empty q cols)
      (targets : ItemsValidCore NoSubqueries .basicV37 [] [] (SelectContract.Scope.ofOutput alias cols)
        items out [])
      (filterOK : PredicateValidCore NoSubqueries .basicV37 [] []
        (SelectContract.Scope.ofOutput alias cols) predicate [])
      (order : ordered out orders = true) :
      Valid tables ⟨.select ⟨items,some (.derived q alias [] false),predicate,[],none,false,[]⟩,
        [],false,orders,none,none,[],false⟩ out
  | lateral (left : SourceValid .basicV37 tables [] [] (some src) scope [])
      (name : (ident alias && (scope.matchingRelations alias).isEmpty) = true)
      (right : Core tables scope q cols) (order : lateralOrder (lateralScope scope alias cols) orders = true) :
      Valid tables ⟨.select ⟨[.all none none],some (.join .left src (.derived q alias [] true)
        (.on (.literal (.bool true)))),none,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩
        ((lateralScope scope alias cols).starColumns none)
  | arrayRow (parent : SourceValid .basicV37 tables [] [] (some src) scope [])
      (child : Core tables .empty q cols)
      (ref : column scope (.column (some v) n) = true)
      (shape : (ident alias && alias != v && !cols.isEmpty && cols.length < 1600) = true) :
      Valid tables ⟨.select ⟨[.expression (.arrayQuery ⟨.select
        ⟨[.expression (.row [.column (some v) n, .pgScalar (.recordStar [alias]) []]) none],
          some (.derived q alias [] false),none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩) none],some src,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ [arrayColumn]

def valid? (tables : Catalog) (q : Q) : Option {out // Valid tables q out} := do
  if let some r := core? tables .empty q then return ⟨r.val,.direct r.property⟩
  match eq : q with
  | ⟨.select ⟨items,some (.derived child alias [] false),predicate,[],none,false,[]⟩,
        [],false,orders,none,none,[],false⟩ =>
    let r ← core? tables .empty child
    let s := SelectContract.Scope.ofOutput alias r.val
    let .ok out := checkStoredItems 1024 .basicV37 s items | none
    let .ok pred := checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] s predicate | none
    if h : ident alias = true ∧ out.uses = [] ∧ pred.val = [] ∧ ordered out.output orders = true then
      return ⟨out.output,eq.symm ▸ Valid.derived h.1 r.property (h.2.1 ▸ out.valid)
        (h.2.2.1 ▸ pred.property) h.2.2.2⟩
    none
  | ⟨.select ⟨[.all none none],some (.join .left src (.derived child alias [] true)
        (.on (.literal (.bool true)))),none,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] (some src) | none
    let r ← core? tables s.scope child
    let joined := lateralScope s.scope alias r.val
    if h : s.uses = [] ∧ (ident alias && (s.scope.matchingRelations alias).isEmpty) = true ∧
        lateralOrder joined orders = true then
      return ⟨joined.starColumns none,eq.symm ▸ Valid.lateral (h.1 ▸ s.valid) h.2.1 r.property h.2.2⟩
    none
  | ⟨.select ⟨[.expression (.arrayQuery ⟨.select
        ⟨[.expression (.row [.column (some v) n none, .pgScalar (.recordStar [alias]) []]) none],
          some (.derived child name [] false),none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩) none],some src,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] (some src) | none
    let r ← core? tables .empty child
    if h : alias = name ∧ s.uses = [] ∧ column s.scope (.column (some v) n) = true ∧
        (ident alias && alias != v && !r.val.isEmpty && r.val.length < 1600) = true then
      return ⟨[arrayColumn],by
        rw [eq,← h.1]
        exact .arrayRow (h.2.1 ▸ s.valid) r.property h.2.2.1 h.2.2.2⟩
    none
  | _ => none

structure Certificate (q : Q) where
  supplied : String
  tables : Catalog
  onlyTables : PLpgSQL.LocalValue.tablesOnly supplied = true
  decoded : Advanced.decodeCatalogJson supplied = .ok tables
  environment : EnvironmentEvidence .basicV37 tables []
  columns : List Col
  proof : Valid tables q columns

def Certificate.issue (_ : Certificate q) : Option Diagnostic := none

private def certify (schema : String) (q : Q) : Option {c : Certificate q // c.supplied = schema} := do
  let .ok _ := RenderContract.inspectQuery q | none
  if h : PLpgSQL.LocalValue.tablesOnly schema = true then
    match decoded : Advanced.decodeCatalogJson schema with
    | .ok t =>
      let .ok env := checkEnvironment .basicV37 t [] | none
      let p ← valid? t q
      return ⟨⟨schema,t,h,decoded,env.down,p.val,p.property⟩,rfl⟩
    | _ => none
  none

def check? (schema : String) (q : Q) : Option (Certificate q) :=
  (certify schema q).map Subtype.val

theorem accepted {schema q} {c : Certificate q} (checked : check? schema q = some c) :
    c.supplied = schema ∧ Advanced.decodeCatalogJson schema = .ok c.tables ∧
    EnvironmentEvidence .basicV37 c.tables [] ∧ Valid c.tables q c.columns := by
  obtain ⟨w,_,eq⟩ := Option.map_eq_some_iff.mp checked
  subst c
  exact ⟨w.property,(congrArg Advanced.decodeCatalogJson w.property.symm).trans w.val.decoded,w.val.environment,w.val.proof⟩

end SQLean.SuppliedGroupExpressions
