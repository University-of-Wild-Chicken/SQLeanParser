import SQLean.NominalContract.Spec
import SQLean.SelectContract.MalformedInput
import SQLean.InitialCatalog.Query
import SQLean.AggregateContract.Checker
import SQLean.WithContract.Spec
import SQLean.ExplainContract.Spec
import SQLean.WindowContract.Checker

/-! Additional WITH scopes in the fresh, parameter-free PostgreSQL 16 catalog.
Every rewritten query supplies only a descriptor. None of the rules below
establishes termination of a recursive query or equivalence of its rows. -/
namespace SQLean.InitialCatalog.Recursive
open Advanced SelectContract

def profileName := "sqlean-pg16-recursive-projection-v0.1"

private def idOK := TableNamespace.idOK

private def readAll (c : Advanced.CTE) : Advanced.Query :=
  {body := .select {items := [.all],source := some (.table c.name)},ctes := [c],recursive := true}

private def readsCte (c : Advanced.CTE) (q : Advanced.Query) :=
  (recursiveReferences c.name false true q).count != 0

/-- A later independent item goes first in dependency order. A recursive
prefix local to one UNION may be hoisted when the outer query has no other
range references and the prefix does not read its parent. -/
def ordered? (q : Advanced.Query) : Option Advanced.Query := do
  guard q.recursive
  match q.ctes with
  | [x,y] =>
    guard (x.name != y.name && readsCte y x.query && !readsCte x y.query &&
      [x.name,y.name].all idOK && x.options == {} && y.options == {})
    return {q with ctes := [y,x]}
  | [x] =>
    let [localCte] := x.query.ctes | none
    guard (q == readAll x && x.query.recursive && localCte.name != x.name &&
      [x.name,localCte.name].all idOK && x.options == {} && localCte.options == {} &&
      !readsCte x localCte.query)
    let child := {x.query with ctes := [], recursive := false}
    return {q with ctes := [localCte,{x with query := child}]}
  | _ => none

/-- SUM over a recursive relation reads the certified, nullable recursive
descriptor. An ungrouped SUM in a scalar subquery yields exactly one row,
so a surrounding MAX consumes that one aggregate result, including NULL. -/
def aggregate? (q : Advanced.Query) : Option Advanced.Query := do
  let ⟨.select ⟨[.expression e label],some (.table n none [] none),none,[],none,false,[]⟩,
    bindings,recFlag,[],none,none,[],false⟩ := q | none
  match recFlag,bindings with
  | true,[x] =>
    let .aggregate .sum (.column _ _ none) false := e | none
    guard (idOK x.name && x.name == n && x.options == {})
    return {body := .select {items := [.expression e label],source := some (.derived (readAll x) n)}}
  | false,[x,y] =>
    let .column none col none := e | none
    guard (x.name != y.name && n == y.name && [x.name,y.name,col].all idOK &&
      x.options == {} && y.options == {} && y.columns.isEmpty)
    let ⟨.select ⟨[.expression (.aggregate .max (.scalarQuery child) false) (some attr)],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := y.query | none
    let ⟨.select ⟨[.expression (.aggregate .sum (.column scope field none) false) _],
      some (.table name none [] none),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := child | none
    guard (attr == col && name == x.name)
    let inner : Advanced.Query := {body := .select {
      items := [.expression (.aggregate .sum (.column scope field none) false)],
      source := some (.derived x.query name x.columns)}}
    let value := Advanced.Expr.column none attr none
    return {body := .select {
      items := [.expression (.aggregate .max value false) (some (label.getD col))],
      source := some (.derived inner n [attr])}}
  | _,_ => none

/-- The inner count is a scalar aggregate. Its derived source must contain
a closed recursive query, not an outer reference to the first input. -/
def counts? (q : Advanced.Query) : Option (Advanced.Query × Advanced.Query × Advanced.Query) := do
  let ⟨.select ⟨[.expression .countAll label],some src,some (.binary .lt key (.scalarQuery child)),
    [],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let .derived left _ _ false := src | none
  let .column .. := key | none
  let ⟨.select ⟨[.expression .countAll _],some (.derived right _ _ false),some (.binary .lt (.column ..)
    (.literal (.int _))),[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := child | none
  guard (left.recursive && right.recursive)
  return ({body := .select {items := [.expression .countAll label],source := some src}},
    {body := .select {items := [.expression key],source := some src}},child)

structure RecursiveWindow where
  base : Advanced.CTE
  call : WindowApplication
  argument : Advanced.Expr
  child : Advanced.Query

def RecursiveWindow.scope (w : RecursiveWindow) (cols : List OutputColumn) : Scope :=
  Scope.ofOutput w.base.name (renameOutput w.base.columns cols)

/-- A window MIN on an integer column has nullable integer output. It is
a window call, not a recursive aggregate. Check that the named input is a
column of the VALUES CTE joined directly to the recursive range. The framed
judgment derives MIN from the original qualified argument in that scope.
Use a nullable integer placeholder only for checking subsequent references,
retaining every column alias and the original recursive joins and filters. -/
def recursiveWindow? (q : Advanced.Query) : Option RecursiveWindow := do
  let [base,iter] := q.ctes | none
  guard (q.recursive && base.name != iter.name && base.options == {} && iter.options == {} &&
    iter.query.ctes.isEmpty && [base.name,iter.name].all idOK && base.columns.all idOK &&
    decide base.columns.Nodup)
  let .values (first :: _) := base.query.body | none
  guard (first.length == base.columns.length)
  let .set .union all anchor step := iter.query.body | none
  let item :: tail := step.ctes | none
  guard (!step.recursive && item.options == {} && item.query.ctes.isEmpty)
  let .select ⟨items,some src,pred,[],none,false,[]⟩ := item.query.body | none
  let .join .inner (.table b none [] none) (.table r none [] none) (.using _) := src | none
  let .expression (.pgScalar (.windowed w) [.column (some alias) col none]) _ ← items.getLast? | none
  guard (b == base.name && r == iter.name && alias == b && base.columns.contains col &&
    w.function == .aggregate .min false && !w.filtered && w.window.partitionBy.isEmpty &&
    w.window.orderBy.isEmpty && w.frame.isNone && item.columns.length == items.length &&
    item.query.orderBy.isEmpty)
  let projected := items.dropLast ++ [.expression (.cast .null ⟨.int,[]⟩)]
  let probe := {item.query with body := .select {items := projected, source := some src,whereClause := pred}}
  let next := {step with ctes := {item with query := probe} :: tail}
  let updated := {iter.query with body := .set .union all anchor next}
  return ⟨base,w,.column (some alias) col none,{q with ctes := [base,{iter with query := updated}]}⟩

inductive Valid (q : Advanced.Query) : List OutputColumn → Prop where
  | dependency (shape : ordered? q = some child) (checked : SelectValid .basicV37 [] [] child out) : Valid q out
  | aggregate (shape : aggregate? q = some child)
      (checked : AggregateContract.Valid .basicV37 [] [] child out) : Valid q out
  | counts (shape : counts? q = some (outer,key,inner))
      (source : AggregateContract.Valid .basicV37 [] [] outer out)
      (bound : SelectValid .basicV37 [] [] key [column])
      (value : AggregateContract.Valid .basicV37 [] [] inner [count])
      (comparison : column.type.base = .int32) (amount : count.type.base = .int64) : Valid q out
  | window (shape : recursiveWindow? q = some form)
      (input : SelectValid .basicV37 [] [] form.base.query cols)
      (aliases : ColumnAliasesValid form.base.columns cols)
      (framed : WindowContract.FramedValid .basicV37 [] [] (form.scope cols) (form.scope cols)
        form.call [form.argument] ⟨"min",⟨.int32,true⟩,none⟩ [])
      (checked : SelectValid .basicV37 [] [] form.child out) : Valid q out

def check? (q : Advanced.Query) : Option {out // Valid q out} := do
  match h : ordered? q with
  | some child =>
    let cert ← (checkQuery .basicV37 [] [] child).toOption
    return ⟨cert.output,.dependency h cert.valid⟩
  | none => pure ()
  match h : aggregate? q with
  | some child =>
    let cert ← (AggregateContract.check .basicV37 [] [] child).toOption
    return ⟨cert.output,.aggregate h cert.valid⟩
  | none => pure ()
  match h : counts? q with
  | some (outer,key,inner) =>
    let a ← (AggregateContract.check .basicV37 [] [] outer).toOption
    let b ← (checkQuery .basicV37 [] [] key).toOption
    let c ← (AggregateContract.check .basicV37 [] [] inner).toOption
    match hb : b.output, hc : c.output with
    | [col],[cnt] =>
      if cmp : col.type.base = .int32 then
        if count : cnt.type.base = .int64 then
          return ⟨a.output,.counts h a.valid (hb ▸ b.valid) (hc ▸ c.valid) cmp count⟩
      none
    | _,_ => none
  | none => pure ()
  match h : recursiveWindow? q with
  | some form =>
    let input ← (checkQuery .basicV37 [] [] form.base.query).toOption
    if aliases : ColumnAliasesValid form.base.columns input.output then
      let scope := form.scope input.output
      let ⟨col,uses,framed⟩ ← (WindowContract.checkFramed .basicV37 [] [] scope scope 1024
        form.call [form.argument]).toOption
      if result : col = ⟨"min",⟨.int32,true⟩,none⟩ then
        if clean : uses = [] then
          let cert ← (checkQuery .basicV37 [] [] form.child).toOption
          return ⟨cert.output,.window h input.valid aliases (result ▸ clean ▸ framed) cert.valid⟩
    none
  | none => none

/-- Structural restrictions on recursive references are checked before
the analysis of the UNION branches. A direct self range in a writable
binding is forbidden even when the mutation target itself is absent. -/
def recursiveWrite : Advanced.Statement → Bool
  | .withStatement ⟨true,[x],_⟩ =>
    idOK x.name && (x.body matches .insert .. | .update .. | .delete ..) && WithContract.reads x.name x.body
  | .mutationTree (.common true [(x,.common false [(y,.selectQuery sub none)] (.delete ..))] _) =>
    x.search.isNone && x.cycle.isNone && y.search.isNone && y.cycle.isNone &&
    [x.name,y.name].all idOK && x.name != y.name &&
    sub == ({body := .select {items := [.all],source := some (.table x.name)}} : Advanced.Query)
  | _ => false

def mutualDependency : Advanced.Statement → Bool
  | .query ⟨_,[a,b],true,_,_,_,_,_⟩ =>
    a.name != b.name && [a.name,b.name].all idOK && a.options == {} && b.options == {} &&
      readsCte a b.query && readsCte b a.query
  | _ => false

private def branches? (x : Advanced.CTE) : Option (Advanced.Query × Advanced.Query) := do
  let ⟨.set .union _ anchor step,[],false,[],none,none,[],false⟩ := x.query | none
  guard (idOK x.name && !readsCte x anchor &&
    recursiveReferences x.name false true step == ⟨1,true⟩ && anchor.locking.isEmpty && step.locking.isEmpty)
  return (anchor,step)

/-- A traversal attached to a nonrecursive CTE fails after its mark
expressions are transformed. Restrict the CTE body to a source-free
empty SELECT to exclude unrelated binding and output errors. -/
private def againstDecimal : CycleConstant → Option String
  | .literal (.bool _) => some "42804"
  | .bitString hex digits => do
    guard (!digits.isEmpty && digits.toList.all fun c =>
      if hex then c.isDigit || "abcdefABCDEF".contains c else c == '0' || c == '1')
    return "42804"
  | .null => some "42601"
  | .literal (.int n) => if n ≤ 2147483647 then some "42601" else none
  | .literal (.text raw) | .decimal raw =>
    match LiteralInput.classify (.numeric []) raw with
    | .accepted => some "42601"
    | .refused code => some code
    | _ => if MalformedInput.malformedInput raw then some "22P02" else none
  | .typed t raw => do
    if let .named none n := t.name then
      if idOK n && !catalogNames.contains n && t.modifiers.isEmpty && (concreteType t).isNone then
        return "42704"
    let ty ← concreteType t
    guard (ty == .int32 || (ty matches .interval _))
    if decide (DataTypeWellFormed t) then
      if let some state := CycleMark.intervalWordFailure? ty raw then return state
    let .refused state := LiteralInput.classify ty raw | none
    return state

def nonrecursiveMark? (s : Advanced.Statement) : Option String := do
  let .query ⟨_,[x],false,_,_,_,_,_⟩ := s | none
  guard (idOK x.name && x.columns.isEmpty && x.options.search.isNone &&
    x.query == {body := .select {items := []}})
  let some c := x.options.cycle | none
  guard ((c.keys ++ [c.mark,c.path]).all idOK)
  let some (a,b) := c.values | none
  let (raw,other) ← match a,b with
    | .decimal s,other | other,.decimal s => some (s,other)
    | _,_ => none
  guard (LiteralInput.classify (.numeric []) raw == .accepted)
  againstDecimal other

/-- CYCLE mark expressions are transformed before the CTE body. Boolean
and integer have disjoint common-type categories. The stock point type
has no equality operator usable for CYCLE, even for valid point inputs. -/
def markFailure? (s : Advanced.Statement) : Option String := do
  let .query ⟨_,[x],true,_,_,_,_,_⟩ := s | none
  let (anchor,step) ← branches? x
  let some cycle := x.options.cycle | none
  guard (x.options.search.isNone && traversalOperands x.options x.name anchor step &&
    (cycle.keys ++ [cycle.mark,cycle.path]).all idOK &&
    decide cycle.keys.Nodup && cycle.keys.all (x.columns.contains ·) &&
    cycle.mark != cycle.path && !x.columns.contains cycle.mark && !x.columns.contains cycle.path)
  let some (a,b) := cycle.values | none
  match a,b with
  | .literal (.bool _),.literal (.int i) | .literal (.int i),.literal (.bool _) =>
    guard (i ≤ 2147483647)
    return "42804"
  | .typed t raw,.typed u other =>
    guard (concreteType t == some (.catalogAtom .point) && concreteType u == some (.catalogAtom .point) &&
      pointLiteral raw && pointLiteral other)
    return "42883"
  | _,_ => none

/-- A direct aggregate in the recursive SELECT is forbidden. Validate
its signature against the nonrecursive descriptor first. -/
def stepAggregate? (s : Advanced.Statement) : Option Advanced.Query := do
  let .query ⟨_,[x],true,_,_,_,_,_⟩ := s | none
  let (anchor,step) ← branches? x
  guard (x.options == {} && x.columns.all idOK)
  let ⟨.select ⟨[.expression agg label],some (.table name none [] none),none,[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := step | none
  guard (name == x.name && (agg matches .countAll | .aggregate _ (.column ..) false))
  return {body := .select {
    items := [.expression agg label],source := some (.derived anchor x.name x.columns)}}

private def target? : WithBody → Option Name
  | .delete d => if d.schema.isNone then some d.table else none
  | .update u => if u.schema.isNone then some u.table else none
  | .insert i => if i.schema.isNone then some i.table else none
  | _ => none

/-- The first missing base relation is exposed either at the left edge
of a recursive join or upon opening a mutation target. The prerequisite
query is analyzed before that lookup. -/
def prerequisite? (s : Advanced.Statement) : Option (Advanced.Query × Name) := do
  match s with
  | .query ⟨_,[x],true,_,_,_,_,_⟩ =>
    let (anchor,step) ← branches? x
    guard (x.options == {} && x.columns.all idOK && step.ctes.isEmpty && !step.recursive)
    let .select core := step.body | none
    let some (.join .inner (.table n none [] none) (.table self none [] none) _) := core.source | none
    guard (self == x.name && n != self)
    let input : Advanced.Query := {body := .select {
      items := [.all],source := some (.derived anchor self x.columns)}}
    return (input,n)
  | .withStatement ⟨true,head :: tail,body⟩ =>
    guard (idOK head.name && head.columns.all idOK)
    match head.body,tail with
    | .query q,[] =>
      let n ← target? body
      guard (head.name != n)
      return (readAll ⟨head.name,q,head.columns,{materialized := head.materialized}⟩,n)
    | .query q,[next] =>
      let n ← target? next.body
      guard (idOK next.name && head.name != next.name && n != next.name && n != head.name &&
        !WithContract.reads next.name head.body && !WithContract.reads next.name next.body)
      return (readAll ⟨head.name,q,head.columns,{materialized := head.materialized}⟩,n)
    | _,_ => none
  | _ => none

/-- For an INSERT reading a later data-modifying CTE, the producer
must be analyzed before its consumer. Infer no order for mutual or
self-referencing writes. -/
def firstWrite? (s : Advanced.Statement) : Option Name := do
  let .withStatement ⟨true,[a,b],_⟩ := s | none
  let first ← target? a.body
  let second ← target? b.body
  guard (a.name != b.name && [a.name,b.name].all idOK &&
    ![a.name,b.name].contains first && ![a.name,b.name].contains second &&
    (a.body matches .insert ..) && WithContract.reads b.name a.body &&
    !WithContract.reads a.name a.body && !WithContract.reads a.name b.body &&
    !WithContract.reads b.name b.body)
  return second

inductive Refuted (s : Advanced.Statement) : String → Prop where
  | writable (blocked : recursiveWrite s = true) : Refuted s "42P19"
  | mutualCtes (blocked : mutualDependency s = true) : Refuted s "0A000"
  | nonrecursiveMark (cause : nonrecursiveMark? s = some state) : Refuted s state
  | mark (cause : markFailure? s = some state) : Refuted s state
  | aggregate (shape : stepAggregate? s = some child)
      (typed : AggregateContract.Valid .basicV37 [] [] child out) : Refuted s "42P19"
  | lookup (shape : prerequisite? s = some (child,name))
      (typed : SelectValid .basicV37 [] [] child out)
      (absent : QueryLookup.relation none name = some (.noRelation n)) : Refuted s "42P01"
  | reordered (shape : firstWrite? s = some name)
      (absent : QueryLookup.relation none name = some (.noRelation n)) : Refuted s "42P01"

def refute? (s : Advanced.Statement) : Option {state // Refuted s state} := do
  if h : recursiveWrite s then return ⟨_,.writable h⟩
  if h : mutualDependency s then return ⟨_,.mutualCtes h⟩
  match h : nonrecursiveMark? s with
  | some state => return ⟨state,.nonrecursiveMark h⟩
  | none => pure ()
  match h : markFailure? s with
  | some state => return ⟨state,.mark h⟩
  | none => pure ()
  match h : stepAggregate? s with
  | some child =>
    let c ← (AggregateContract.check .basicV37 [] [] child).toOption
    return ⟨_,.aggregate h c.valid⟩
  | none => pure ()
  match h : prerequisite? s with
  | some (child,name) =>
    let c ← (checkQuery .basicV37 [] [] child).toOption
    match missing : QueryLookup.relation none name with
    | some (.noRelation _) => return ⟨_,.lookup h c.valid missing⟩
    | _ => none
  | none => pure ()
  match h : firstWrite? s with
  | some name =>
    match missing : QueryLookup.relation none name with
    | some (.noRelation _) => return ⟨_,.reordered h missing⟩
    | _ => none
  | none => none

def explain? (opts : List ExplainOption) (q : Advanced.Query) :
    Option {out // ExplainContract.OptionsValid opts ∧ Valid q out} := do
  guard (explainOptionError opts).isNone
  if options : ExplainContract.OptionsValid opts then
    let c ← check? q
    return ⟨c.val,options,c.property⟩
  none

end SQLean.InitialCatalog.Recursive

/-! A supplied table catalog does not close the type namespace. Only an
explicit complete registry permits a missing type diagnosis on a CYCLE
constant. It has to precede contextual coercion of the mark operands. -/
namespace SQLean.NominalContract.Cycle
open Advanced SelectContract

def profileName := "sqlean-pg16-cycle-type-lookup-v0.1"

private def opaqueType : CycleConstant → Option Name
  | .typed ⟨.named none n,[]⟩ _ => do
    guard (nameOK n && !n.startsWith "_" && (TypeName.catalogAlias? n).isNone)
    guard ((concreteType ⟨.named none n,[]⟩).isNone)
    return n
  | _ => none

/-- A valid single recursive edge excludes earlier shape errors. Unused
ordinary definitions still resolve both explicit constants. -/
def firstLookup (q : Advanced.Query) : Option Name := do
  let [h] := q.ctes | none
  guard (nameOK h.name)
  if q.recursive then
    let ⟨.set .union _ left right,[],false,[],none,none,[],false⟩ := h.query | none
    guard ((recursiveReferences h.name false false left).count == 0 &&
      recursiveReferences h.name false true right == ⟨1,true⟩)
  let (a,b) ← h.options.cycle.bind (·.values)
  if let some n := opaqueType a then return n
  let .ok _ := CycleMark.input a | none
  opaqueType b

def excludes (s : Snapshot) (catalog : Advanced.Catalog) (n : Name) :=
  s.searchPath.head? == some "pg_catalog" && s.searchPath.all s.closedNamespaces.contains &&
  !InitialCatalog.catalogNames.contains n && !InitialCatalog.informationSchemaNames.contains n &&
  !catalog.any (fun table => table.name == n) &&
  !((s.enums.map (·.id)) ++ s.relations ++ s.otherTypes).any
    (fun id => id.name == n && s.searchPath.contains id.schema)

structure Missing (s : Snapshot) (catalog : Advanced.Catalog) (q : Advanced.Query) where
  name : Name
  complete : WellFormed s
  first : firstLookup q = some name
  absent : excludes s catalog name = true

def missing? (s : Snapshot) (catalog : Advanced.Catalog) (q : Advanced.Query) :
    Option (Missing s catalog q) := do
  if complete : WellFormed s then
    match found : firstLookup q with
    | some n =>
      if absent : excludes s catalog n then return ⟨n,complete,found,absent⟩
      else none
    | none => none
  else none

end SQLean.NominalContract.Cycle
