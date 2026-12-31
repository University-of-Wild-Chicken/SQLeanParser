import SQLean.PgCatalogContract.Checker
import SQLean.InitialCatalog.DescribedLiterals
import SQLean.ExplainContract.CommandChecker
import SQLean.InitialCatalog.QueryChild
import SQLean.CopyContract.Checker
import SQLean.QueryMaterialization.Checker
import SQLean.SetReturningContract.Checker

/-! Fresh-database specializations for COPY and query destinations.
The caller must first exclude supplied session and catalog state. -/
namespace SQLean.InitialCatalog.Transfer
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-transfer-v0.1"

def conditions := ["Bootstrap superuser sqlean_test in postgres, UTF8 and the stock heap, tablespaces and privileges. The empty session temporary namespace is represented by pg_temp_3. The successor precedes transaction-end actions."]

private def command : Advanced.Statement → Option QueryInto
  | .materialization (.create mv guarded ns name aliases query data) =>
    some ⟨⟨⟨name,ns,none⟩,.permanent,guarded,aliases,none,[],false,none,none⟩,mv,query,data,none⟩
  | .queryInto c => some c
  | .selectInto target q => some (QueryMaterialization.selectCommand target q)
  | _ => none

/-- Only the destination is closed. No stock relation or row type may
be shadowed by this projected empty set of stores. -/
private def context (c : QueryInto) (series qualified : Bool := false) : Option MaterializationContract.State := do
  let ref := c.destination.target
  let n := ref.name
  guard ((ref.database.isNone || (qualified && ref.database.all TableNamespace.idOK)) &&
    ref.schema.all (fun ns => ns == "public" || unknownSchema ns || (qualified && ns == "pg_temp")))
  guard (TableNamespace.idOK n && !relationNames.contains n && !catalogNames.contains n &&
    !catalogNames.contains ("_" ++ n))
  guard (c.innerInto.isNone && c.query.ctes.isEmpty && c.query.locking.isEmpty)
  match c.query.body with
  | .select core => guard (series || core.source.isNone)
  | .values _ => pure ()
  | _ => none
  let schemas := ["public","pg_catalog","pg_temp_3","pg_toast","information_schema"]
  return ⟨"sqlean_test",true,["sqlean_test"],schemas,schemas,schemas,some "public",
    ["pg_temp_3","pg_catalog","public"],[n],[],[],[]⟩

private def site : PreparedMaterialization.Site :=
  ⟨"postgres",[],some "pg_temp_3",true,1663,1663,1663,
   [⟨"pg_default",1663,true⟩,⟨"pg_global",1664,true⟩],
   [("heap",true),("btree",false),("hash",false),("gist",false),("gin",false),("brin",false),("spgist",false)],"heap",none⟩

/-- A single immutable integer division. Planning still folds the target
with a false constant predicate or a literal LIMIT/OFFSET. The caller determines whether
PostgreSQL plans the expression or only obtains its descriptor. -/
private def dividesByZero (q : Advanced.Query) : Bool := Id.run do
  let bound := fun (e : Advanced.Expr) => match e with
    | .literal (.int n) => decide (n ≤ 9223372036854775807)
    | _ => false
  unless !q.recursive && q.limit.all bound && q.offset.all bound && q.orderBy.isEmpty do return false
  let .select s := q.body | return false
  let [.expression (.binary .div (.literal (.int n)) (.literal (.int 0))) _] := s.items | return false
  return n ≤ 9223372036854775807 && s.source.isNone &&
    s.whereClause.all (· matches .literal (.bool _)) && s.groupBy.isEmpty &&
    s.having.isNone && !s.distinct && s.distinctOn.isEmpty

abbrev Result := Except Diagnostic (MaterializationContract.State × PreparedMaterialization.Placement)

/-! A single stock int4 generator, either in FROM or as one ProjectSet
target. There is no table input, lateral reference or second generator.
The public result contains the entire bag, so both row and byte bounds are
part of this specialization. Arithmetic on the enumeration itself uses
unbounded integers, including the terminal increment past either endpoint. -/
namespace Series

private def int4? : Advanced.Expr → Option Int
  | .literal (.int n) => if n ≤ 2147483647 then some (Int.ofNat n) else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483647 then some (-(Int.ofNat n)) else none
  | _ => none

structure Span where
  first : Int
  step : Int
  count : Nat

private def span? (args : List Advanced.Expr) : Option Span := do
  let values ← args.mapM int4?
  let (lo,hi,step) ← match values with
    | [lo,hi] => some (lo,hi,(1 : Int))
    | [lo,hi,step] => some (lo,hi,step)
    | _ => none
  let distance := if step > 0 then hi - lo else lo - hi
  let count := if distance < 0 || step == 0 then 0 else distance.toNat / step.natAbs + 1
  return ⟨lo,step,count⟩

private structure Binding where
  relation : Name
  column : Name

private def reads (b : Binding) (qualifier : Option Name) (column : Name) : Bool :=
  b.column == column && qualifier.all (· == b.relation)

private def integer (src : Option Binding) (e : Advanced.Expr) : Option (Int → Int) := do
  if let some n := int4? e then return fun _ => n
  let b ← src
  match e with
  | .column ns n none =>
    guard (reads b ns n)
    return id
  | .binary .mod (.column ns n none) (.literal (.int k)) =>
    guard (reads b ns n && k > 0 && k ≤ 2147483647)
    return fun i => i.tmod (Int.ofNat k)
  | _ => none

private def condition (src : Option Binding) : Advanced.Expr → Option (Int → Bool)
  | .binary .and l r => do
    let a ← condition src l
    let b ← condition src r
    return fun i => a i && b i
  | .binary op l r => do
    let a ← integer src l
    let b ← integer src r
    match op with
    | .lt => return fun i => decide (a i < b i)
    | .le => return fun i => decide (a i ≤ b i)
    | .gt => return fun i => decide (a i > b i)
    | .ge => return fun i => decide (a i ≥ b i)
    | .eq => return fun i => a i == b i
    | .ne => return fun i => a i != b i
    | _ => none
  | _ => none

/-- All admitted cells are non-null. The width bound is conservative for
int4 output, including the minus sign. Text uses UTF8 bytes. -/
private structure Cell where
  base : ScalarType
  width : Nat
  emit : Int → String

private def asInteger (f : Int → Int) : Cell := ⟨.int32,11,fun i => toString (f i)⟩

private def cell (src : Option Binding) : Advanced.Expr → Option Cell
  | .literal (.text t) => some ⟨.text,t.utf8ByteSize,fun _ => t⟩
  | .cast e ⟨.int,[]⟩ => asInteger <$> integer src e
  | .cast e ⟨.text,[]⟩ => do
    let c ← cell src e
    return {c with base := .text}
  | .concat l r => do
    let a ← cell src l
    let b ← cell src r
    guard (a.base == .text || b.base == .text)
    return ⟨.text,a.width+b.width,fun i => a.emit i ++ b.emit i⟩
  | .call path [.cast e ⟨.text,[]⟩,.literal (.int n)] => do
    guard ((path == ["repeat"] || path == ["pg_catalog","repeat"]) && n ≤ 256)
    let x ← integer src e
    return ⟨.text,11*n,fun i => String.join (List.replicate n (toString (x i)))⟩
  | e => asInteger <$> integer src e

private def target? : Advanced.SelectItem → Option (List Advanced.Expr)
  | .expression (.call path args) _ => if SetReturningContract.series path then some args else none
  | _ => none

private def projection (src : Option Binding) (item : Advanced.SelectItem) :
    Option (Cell × Advanced.SelectItem) := do
  match item with
  | .all qualifier none =>
    let b ← src
    guard (qualifier.all (· == b.relation))
    return (asInteger id, .expression (.column (some b.relation) b.column none) none)
  | .expression (.call path args) alias =>
    if SetReturningContract.series path then
      guard src.isNone
      return (asInteger id, .expression (.call ["pg_catalog","generate_series"] args) alias)
    let c ← cell src (.call path args)
    return (c,.expression (.call ["pg_catalog","repeat"] args) alias)
  | .expression e _ => return (← cell src e, item)
  | _ => none

private structure Program where
  bound : Advanced.Query
  series : Span
  keep : Int → Bool
  fields : List Cell

private def compile (q : Advanced.Query) : Option Program := do
  let ⟨.select ⟨items,src,predicate,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ := q | none
  -- A verified integer sort can only permute the output bag.
  if !orders.isEmpty then
    let [order] := orders | none
    guard (src.isSome && (order.direction matches .basic _) &&
      (order.expr matches .column _ _ none) && items.all (· matches .expression (.column ..) _))
  let (series,binding,bound) ← match src with
    | some (.rangeFunction (.call path args) alias names false false) => do
      guard (SetReturningContract.series path && (items.filterMap target?).isEmpty)
      let scope ← seriesScope? .int32 alias names false
      let [col] := scope.output | none
      let b : Binding := ⟨alias.getD "generate_series",col.name⟩
      let call := Advanced.Expr.call ["pg_catalog","generate_series"] args
      pure (← span? args, some b, some (Advanced.From.rangeFunction call alias names false false))
    | none => do
      guard predicate.isNone
      let [args] := items.filterMap target? | none
      pure (← span? args,none,none)
    | _ => none
  let keep ← match predicate with
    | none => some (fun _ : Int => true)
    | some e => condition binding e
  let cols ← items.mapM (projection binding)
  let stored : Advanced.Select := ⟨cols.map Prod.snd, bound, predicate, [], none, false, []⟩
  return ⟨{q with body := .select stored},series,keep,cols.map Prod.fst⟩

/-- Preserve the native query certificate. A ProjectSet target and a
FROM-function use their own typing and scope judgments. -/
private inductive Typed (q : Advanced.Query) : List OutputColumn → Prop where
  | ordinary (checked : SelectValid .basicV37 [] [] q cols) : Typed q cols
  | projected (cert : SetReturningContract.Certificate .basicV37 [] [] q) : Typed q cert.output

private def descriptor (q : Advanced.Query) : Option {cols // Typed q cols} := do
  if SetReturningContract.handles q then
    let cert ← (SetReturningContract.check 1024 .basicV37 [] [] q).toOption
    return ⟨cert.output,.projected cert⟩
  let cert ← (checkQuery .basicV37 [] [] q).toOption
  return ⟨cert.output,.ordinary cert.valid⟩

private def rows (plan : Program) : Option (List MaterializationContract.Row) := do
  let span := plan.series
  guard (span.count ≤ 2048 && span.count * (plan.fields.map Cell.width).sum ≤ 131072)
  let values := (List.range span.count).map fun i => span.first + span.step * Int.ofNat i
  return (values.filter plan.keep).map fun x => plan.fields.map fun f => some (f.emit x)

private def failure (code : String) : Result :=
  .error ⟨"postgresql." ++ code, "The series destination failed a PostgreSQL precondition"⟩

def evaluate (c : QueryInto) (s : MaterializationContract.State) : Option Result := do
  let plan ← compile c.query
  let cols ← descriptor c.query
  guard (plan.fields.map Cell.base == cols.val.map (·.type.base))
  guard (PreparedMaterialization.legal site s && s.stores.isEmpty && c.innerInto.isNone &&
    (!c.materialized || c.destination.persistence == .permanent))
  let id ← match PreparedMaterialization.destinationTarget s site c.destination with
    | .error (.sql code) => return failure code
    | .error (.outside _) => none
    | .ok id => some id
  guard (!MaterializationContract.occupied s id)
  -- Use the ordinary WITH NO DATA storage transition for descriptor,
  -- placement, name and reloption validation before evaluating the series.
  match QueryMaterialization.createStorage s site {c with withData := false} id plan.bound cols.val with
  | .error (.sql code) => return failure code
  | .error (.outside _) => none
  | .ok (empty,placement) =>
    guard (MaterializationContract.legal empty)
    if !c.withData then return .ok (empty,placement)
    if plan.series.step == 0 then
      -- A constant false comparison is a one-time filter and prevents
      -- the function scan from starting. A restriction comparing the
      -- generated column to a literal must start the scan.
      let .select select := c.query.body | none
      if let some p := select.whereClause then
        let .binary _ l r := p | none
        if (int4? l).isSome && (int4? r).isSome then
          if plan.keep 0 then return failure "22023"
        else
          guard (((l matches .column ..) && (int4? r).isSome) ||
            ((r matches .column ..) && (int4? l).isSome))
          return failure "22023"
      else return failure "22023"
    let bag ← rows plan
    let stored := if c.materialized then some plan.bound else none
    let after := MaterializationContract.createStore s id c.destination.aliases stored cols.val bag true
    guard (MaterializationContract.legal after)
    return .ok (after,placement)

/-- Widening an int4 endpoint to bigint is exact, including a negative
endpoint. The SELECT certificate resolves the overload independently. -/
private def integerSpan (args : List Advanced.Expr) : Option Span := do
  let vals ← args.mapM fun e => do
    let x := match e with | .cast a ⟨.bigInt,[]⟩ => a | _ => e
    guard (int4? x).isSome
    return x
  let span ← span? vals
  guard (span.step != 0 && span.count ≤ 2048)
  return span

private def rangeSource : Advanced.From → Option (Span × Bool)
  | .rangeFunction (.call path args) _ _ false ord => do
    guard (SetReturningContract.series path)
    return (← integerSpan args,ord)
  | _ => none

private def atIndex (span : Span) (i : Nat) : Option String :=
  if i < span.count then some (toString (span.first + span.step * Int.ofNat i)) else none

/-- ProjectSet zips to the longest input, padding exhausted streams
with SQL NULLs. Separate FROM ranges instead form a Cartesian product.
WITH ORDINALITY counts emitted rows starting at one. -/
private def integerRows (q : Advanced.Query) : Option (List MaterializationContract.Row) := do
  let ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  match src with
  | none =>
    guard (!items.isEmpty && items.length ≤ 8)
    let spans ← items.mapM fun i => do integerSpan (← target? i)
    let count := (spans.map Span.count).foldl max 0
    guard (count * spans.length * 11 ≤ 131072)
    return (List.range count).map fun i => spans.map fun span => atIndex span i
  | some (.join .cross l r .none)
  | some (.join .cross l r .comma) =>
    guard (items == [.all none none])
    let (a,false) ← rangeSource l | none
    let (b,false) ← rangeSource r | none
    guard (a.count * b.count ≤ 2048)
    return (List.range a.count).flatMap fun i =>
      (List.range b.count).map fun j => [atIndex a i,atIndex b j]
  | some fromItem =>
    let (a,ord) ← rangeSource fromItem
    guard (items == [.all none none] ||
      (!ord && (items matches [.expression (.column _ _ none) _])))
    return (List.range a.count).map fun i =>
      [atIndex a i] ++ if ord then [some (toString (i+1))] else []

/-- Bounded integer output for CTAS only. Reuse certified SELECT labels
and types, followed by the ordinary storage and placement rules. -/
def integers (c : QueryInto) (s : MaterializationContract.State) : Option Result := do
  guard (!c.materialized && c.withData && c.innerInto.isNone &&
    PreparedMaterialization.legal site s && s.stores.isEmpty)
  let rows ← integerRows c.query
  let cols ← descriptor c.query
  guard (cols.val.all fun col => col.type.base == .int32 || col.type.base == .int64)
  let id ← (PreparedMaterialization.destinationTarget s site c.destination).toOption
  guard (!MaterializationContract.occupied s id)
  let (empty,placement) ← (QueryMaterialization.createStorage s site {c with withData := false}
    id c.query cols.val).toOption
  guard (MaterializationContract.legal empty)
  let after := MaterializationContract.createStore s id c.destination.aliases none cols.val rows true
  guard (MaterializationContract.legal after)
  return .ok (after,placement)

end Series

/-- EXPLAIN plans its child even WITH NO DATA. Resolve the creation
namespace before constant folding. A guarded existing relation could
skip planning, so require a certified unoccupied destination. -/
private def explainCreate (opts : List ExplainOption) (cmd : MaterializationDDL) : Option Result := do
  guard (decide (ExplainContract.OptionsValid opts))
  let c ← command (.materialization cmd)
  let s ← context c
  guard (c.destination.target.schema.all TableNamespace.idOK && c.destination.aliases.length ≤ 1 &&
    c.destination.aliases.all TableNamespace.idOK)
  if dividesByZero c.query then
    match QueryMaterialization.check .basicV37 (some s) (some site) c .plan with
    | .ok cert =>
      guard (!MaterializationContract.occupied s cert.id)
      return .error ⟨"postgresql.22012","Division by zero during EXPLAIN planning"⟩
    | .error (.invalid d) =>
      guard (d.code == "postgresql.3F000")
      return .error d
    | _ => none
  -- ANALYZE executes the validated child. A source-free integer
  -- ProjectSet needs no further planning or query rewrite premises.
  if explainFlag opts .analyze && c.withData && c.destination.target.schema.all (· == "public") then
    let .select core := c.query.body | none
    let [.expression (.call ..) _] := core.items | none
    return ← Series.evaluate c s
  -- Plain EXPLAIN only reaches the destination lookup here.
  guard (c.destination.target.schema.any unknownSchema)
  let .select core := c.query.body | none
  let [.expression (.call ..) _] := core.items | none
  let some (.error d) := Series.evaluate c s | none
  guard (d.code == "postgresql.3F000")
  return .error d

/-- A projection whose evaluation cannot read a catalog, invoke routines or
raise a runtime error. PostgreSQL allows an empty target list here. -/
private def literalItem : Advanced.SelectItem → Bool
  | .expression e alias =>
    alias.all TableNamespace.idOK && match e with
      | .literal (.int n) => n ≤ 2147483647
      | .literal (.bool _) | .literal (.text _) | .null => true
      | _ => false
  | _ => false

private def projectionOnly (q : Advanced.Query) : Bool := Id.run do
  let .select core := q.body | return false
  return q == {body := .select {items := core.items}} && core.items.all literalItem &&
    core.items.length ≤ 1600

/-- Closed, unreferenced SELECT bindings. Their output names never enter
the outer target list, but duplicate CTE names and overlong alias lists
must be excluded before using an error from that list. -/
private def inertCTEs (ctes : List Advanced.CTE) : Bool :=
  decide (ctes.map (·.name)).Nodup && ctes.all fun c =>
    TableNamespace.idOK c.name && c.options.search.isNone && c.options.cycle.isNone &&
      c.columns.all TableNamespace.idOK && projectionOnly c.query && match c.query.body with
      | .select core => decide (c.columns.length ≤ core.items.length)
      | _ => false

namespace ZeroColumns

/-- A bag over the unit tuple is determined by its multiplicity. Set
operations without ALL first identify all nonempty inputs with the same
singleton. In particular, EXCEPT of two such inputs is empty. -/
def combine : Advanced.SetOp → Bool → Nat → Nat → Nat
  | .union, true, a,b => a + b
  | .intersect, true, a,b => min a b
  | .except, true, a,b => a - b
  | .union, false, a,b => min 1 (a + b)
  | .intersect, false, a,b => min 1 (min a b)
  | .except, false, a,b => min 1 a - min 1 b

private def bound (fallback : Nat) : Option Advanced.Expr → Option Nat
  | none | some .null => some fallback
  | some (.literal (.int k)) => if k ≤ 9223372036854775807 then some k else none
  | _ => none

private def page (q : Advanced.Query) (n : Nat) : Option Nat := do
  guard (!q.recursive && inertCTEs q.ctes && q.orderBy.isEmpty)
  let offset ← bound 0 q.offset
  return min (n - offset) (← bound n q.limit)

/-- With no FROM there is no relation to row-lock. A named WINDOW
declaration must be inert, with no partition, ordering or frame inputs. -/
private def singleton (q : Advanced.Query) : Option Nat := do
  let s ← match q.body with
    | .select s => some s
    | .namedWindows s ds [] => if NamedWindow.inert ds then some s else none
    | _ => none
  guard (s == {items := [], whereClause := s.whereClause} && q.locking.all (·.targets.isEmpty))
  match s.whereClause with
  | none | some (.literal (.bool true)) => page q 1
  | some .null | some (.literal (.bool false)) => page q 0
  | _ => none

inductive Count : Advanced.Query → Nat → Prop where
  | leaf (projection : singleton q = some n) : Count q n
  | set (body : q.body = .set op all l r) (noLocks : q.locking.isEmpty = true)
      (left : Count l a) (right : Count r b) (pagination : page q (combine op all a b) = some n) :
      Count q n

private def count : Nat → (q : Advanced.Query) → Option {n // Count q n}
  | 0,_ => none
  | fuel+1,q => do
    match shape : q.body with
    | .set op all l r =>
      if locks : q.locking.isEmpty then
        let left ← count fuel l
        let right ← count fuel r
        match pages : page q (combine op all left.val right.val) with
        | some n => return ⟨n,.set shape locks left.property right.property pages⟩
        | none => none
      else none
    | _ =>
      match leaf : singleton q with
      | some n => return ⟨n,.leaf leaf⟩
      | none => none

structure Certificate (q : Advanced.Query) where
  rows : Nat
  multiplicity : Count q rows
  descriptor : SelectValid .basicV37 [] [] q []

def check? (q : Advanced.Query) : Option (Certificate q) := do
  let size ← count 128 q
  let typed ← (checkQuery .basicV37 [] [] q 1024).toOption
  if empty : typed.output = [] then return ⟨size.val,size.property,empty ▸ typed.valid⟩
  none

/-- Resolve the same zero-column destination WITH NO DATA using the
ordinary storage and placement certificate. Only after this succeeds
install the independently counted rows. There are no range references
to rebind in the stored closed definition. -/
def materialize? (stmt : Advanced.Statement) : Option Result := do
  let .materialization (.create ..) := stmt | none
  let c ← command stmt
  let id := c.destination.target
  guard (id.schema.all (· == "public") && TableNamespace.idOK ("_" ++ id.name) &&
    c.destination.aliases.isEmpty)
  let cert ← check? c.query
  guard (cert.rows ≤ 2048)
  let empty := {c with query := {body := .select {items := []}}, withData := false}
  let s ← context empty
  let target ← (QueryMaterialization.check .basicV37 (some s) (some site) empty .create).toOption
  let placement ← target.physical
  guard (!MaterializationContract.occupied s target.id)
  let rows := if c.withData then List.replicate cert.rows [] else []
  let definition := if c.materialized then some c.query else none
  let after := MaterializationContract.createStore s target.id [] definition [] rows c.withData
  guard (MaterializationContract.legal after)
  return .ok (after,placement)

end ZeroColumns

private def ordinary (stmt : Advanced.Statement) : Option Result := do
  if let .explainCommand opts (.materialization cmd) := stmt then
    return ← explainCreate opts cmd
  let c ← command stmt
  if stmt matches .queryInto _ | .materialization _ then
    if let some s := context c true then
      if let some result := Series.evaluate c s then return result
      if let some result := Series.integers c s then return result
  let s ← context c
  let zero := c.withData && dividesByZero c.query
  -- Obtain the complete no-data transition before using a population
  -- error, so namespace, storage and descriptor errors retain priority.
  let plan := if zero then { c with withData := false } else c
  let _ ← (checkQuery .basicV37 [] [] c.query).toOption
  match QueryMaterialization.check .basicV37 (some s) (some site) plan .create with
  | .ok cert =>
    let placement ← cert.physical
    let after ← cert.after
    if zero then return .error ⟨"postgresql.22012","Division by zero while populating the destination"⟩
    return .ok (after,placement)
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql." && !zero)
    return .error d
  | _ => none

/-- Database qualification names the connected database or fails at
namespace resolution. pg_temp resolves to the effective session namespace,
including for a target whose written persistence is not TEMP. -/
private def qualifiedProjection (stmt : Advanced.Statement) : Option Result := do
  let c ← command stmt
  let d := c.destination
  guard ((d.target.database.isSome || d.target.schema == some "pg_temp") &&
    d.target.schema.all TableNamespace.idOK && TableNamespace.idOK ("_" ++ d.target.name) &&
    d.storage.isEmpty && d.aliases.isEmpty && d.onCommit.isNone && d.tablespace.isNone &&
    d.accessMethod.all (· == "heap") && projectionOnly c.query)
  let s ← context c false true
  match QueryMaterialization.check .basicV37 (some s) (some site) c .create with
  | .ok cert => return .ok (← cert.after,← cert.physical)
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return .error d
  | _ => none

/-- A single checked int4 operation over nonnegative SQL integer
literals. Require a representable result even though the host computes
in unbounded integers. Division by zero has a separate planning rule. -/
private def arithmetic (stmt : Advanced.Statement) : Option Result := do
  let .materialization (.create ..) := stmt | none
  let c ← command stmt
  guard (c.withData)
  let .select core := c.query.body | none
  guard (c.query == {body := .select {items := core.items}})
  let [.expression (.binary op (.literal (.int a)) (.literal (.int b))) alias] := core.items | none
  guard (a ≤ 2147483647 && b ≤ 2147483647 && alias.all TableNamespace.idOK)
  let x := Int.ofNat a
  let y := Int.ofNat b
  let value ← match op with
    | .add => some (x + y)
    | .sub => some (x - y)
    | .mul => some (x * y)
    | .div => if b > 0 then some (x.tdiv y) else none
    | .mod => if b > 0 then some (x.tmod y) else none
    | _ => none
  guard (-2147483648 ≤ value && value ≤ 2147483647)
  let s ← context c
  let cert ← (QueryMaterialization.check .basicV37 (some s) (some site)
    {c with withData := false} .create).toOption
  let placement ← cert.physical
  guard (!MaterializationContract.occupied s cert.id && cert.columns.map (·.type.base) == [.int32])
  let definition := if c.materialized then some cert.bound else none
  let after := MaterializationContract.createStore s cert.id c.destination.aliases
    definition cert.columns [[some (toString value)]] true
  guard (MaterializationContract.legal after)
  return .ok (after,placement)

/-- In the stock cluster the pg_catalog row type and its array remain
visible ahead of homonyms in public. Model both existing type identities
and the existing relation before adding the new public store. -/
private def catalogHomonym (stmt : Advanced.Statement) : Option Result := do
  let .materialization (.create false _ ns n _ _ _) := stmt | none
  guard (ns.all (· == "public") && TableNamespace.idOK n &&
    relationNames.contains n && catalogNames.contains n && catalogNames.contains ("_" ++ n))
  let c ← command stmt
  guard (projectionOnly c.query)
  let src : MaterializationContract.Id := ⟨"pg_catalog",n⟩
  let schemas := ["public","pg_catalog","pg_temp_3","pg_toast","information_schema"]
  let s : MaterializationContract.State :=
    ⟨"sqlean_test",true,["sqlean_test"],schemas,schemas,schemas,some "public",
     ["pg_temp_3","pg_catalog","public"],[n],[src],[src,MaterializationContract.arrayId src],[]⟩
  let cert ← (QueryMaterialization.check .basicV37 (some s) (some site) c .create).toOption
  return .ok (← cert.after,← cert.physical)

private def evaluate (stmt : Advanced.Statement) : Option Result :=
  ordinary stmt <|> catalogHomonym stmt <|> ZeroColumns.materialize? stmt <|> qualifiedProjection stmt <|> arithmetic stmt

structure Decision (stmt : Advanced.Statement) where
  result : Result
  checked : evaluate stmt = some result

def decide? (stmt : Advanced.Statement) : Option (Decision stmt) :=
  match h : evaluate stmt with
  | none => none
  | some r => some ⟨r,h⟩

def copyState : CopyContract.State := ⟨"postgres",true,true,true,[],none⟩

private def sourceFailure (q : Advanced.Query) : Option QueryLookup.Error := do
  if let some issue := QueryChild.refute? (.query q) then return issue.error
  if let some issue := QueryLookup.refute? q then return issue
  -- Locking checks follow resolution of the range table.
  guard (q.ctes.isEmpty && !q.recursive)
  let .select s := q.body | none
  let some (.table n _ _ ns) := s.source | none
  QueryLookup.relation ns n

/-- The superuser has already passed the server endpoint privilege
check. ProcessCopyOptions runs before analysis and planning. BeginCopyTo
plans a query before checking the pathname. Limit the planner failure
to an unguarded integer constant division. -/
private def copyPreparation (c : CopyCommand) : Option String := do
  guard (!c.fromInput && c.predicate.isNone)
  let .statement (.query q) := c.subject | none
  if let [(key,.scalar .omitted)] := c.options then
    guard (TableNamespace.idOK key &&
      (CopyContract.options false c.options matches .error .syntax))
    return "42601"
  guard (c.options.isEmpty && (c.endpoint matches .file _ | .program _))
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items}} && dividesByZero q &&
    (checkQuery .basicV37 [] [] q 1024).isOk)
  return "22012"

def copyPreparation? (c : CopyCommand) : Option {code // copyPreparation c = some code} :=
  match copyPreparation c with
  | some code => some ⟨code,rfl⟩
  | none => none

private def copyLookup (c : CopyCommand) : Option QueryLookup.Error := do
  let _ ← (CopyContract.options c.fromInput c.options).toOption
  match c.subject with
  | .relation id _ =>
    guard (id.database.isNone && id.schema.all (fun ns => ns == "public" || ns == "pg_catalog"))
    QueryLookup.relation id.schema id.name
  | .statement (.query q) | .selectInto _ _ q => sourceFailure q
  | .statement (.insert i) => QueryLookup.relation i.schema i.table
  | .statement (.update u) => QueryLookup.relation u.schema u.table
  | .statement (.delete d) => QueryLookup.relation d.schema d.table
  | _ => none

structure CopyRejection (c : CopyCommand) where
  error : QueryLookup.Error
  checked : copyLookup c = some error

def copyRejection? (c : CopyCommand) : Option (CopyRejection c) :=
  match h : copyLookup c with
  | some e => some ⟨e,h⟩
  | none => none


/-- Planning a plain CTAS with a stock catalog source needs the
projected source descriptor, but never reads the contents of pg_class.
For a zero-column projection there is no destination type to infer. -/
private def catalogPlan (opts : List ExplainOption) (child : ExplainChild) : Bool := Id.run do
  let .materialization (.create false false ns n [] q true) := child | return false
  unless ns.all (· == "public") && TableNamespace.idOK n && TableNamespace.idOK ("_" ++ n)
    && !explainFlag opts .analyze && decide (ExplainContract.OptionsValid opts) do return false
  let .select s := q.body | return false
  let some (.table "pg_class" none [] schema) := s.source | return false
  unless schema.all (· == "pg_catalog") && q == {body := .select {items := [], source := s.source}} do
    return false
  let .ok cert := PgCatalogContract.check .basicV37 ⟨PgCatalogContract.relations⟩ [] [] q 1024 | return false
  return cert.output.isEmpty

def catalogPlan? (opts : List ExplainOption) (child : ExplainChild) :
    Option (PLift (catalogPlan opts child = true)) :=
  if h : catalogPlan opts child then some ⟨h⟩ else none

private def planSource (q : Advanced.Query) (plan : Bool) : Bool := Id.run do
  if projectionOnly q then return true
  match q.body with
  | .values rows =>
    return q == {body := .values rows} && rows.length ≤ 64 && rows.all (fun row =>
      row.length ≤ 1600 && row.all fun
      | .literal (.int n) => n ≤ 2147483647
      | _ => false)
  | .select s =>
    let [.expression (.binary .div (.literal (.int a)) (.literal (.int b))) _] := s.items | return false
    return plan && q == {body := .select {items := s.items}} && a ≤ 2147483647 && b > 0 && b ≤ 2147483647
  | _ => return false

private def explanation (child : ExplainChild) : Option (QueryInto × Option PreparedMaterialization.Site) := do
  match child with
  | .materialization cmd => return (← command (.materialization cmd),none)
  | .selectInto target q => return (QueryMaterialization.selectCommand target q,some site)
  | .queryInto c =>
    let d := c.destination
    guard (d.target.database.isNone && d.storage.isEmpty && d.tablespace.isNone &&
      d.onCommit.isNone && d.accessMethod.all TableNamespace.idOK)
    return (c,some site)
  | _ => none

/-- Plan the original utility, including its EXPLAIN options. Only ANALYZE
has a materialization successor. Plain planning neither checks for duplicate
destination columns nor resolves the physical access method. -/
def explainProjection? (opts : List ExplainOption) (child : ExplainChild) :
    Option (Σ i : ExplainContract.Inputs, ExplainContract.CommandCertificate i opts child) := do
  let (c,physical) ← explanation child
  guard (c.withData && planSource c.query (!explainFlag opts .analyze) &&
    c.destination.target.schema.all (· == "public") && c.destination.aliases.all TableNamespace.idOK &&
    TableNamespace.idOK ("_" ++ c.destination.target.name))
  let s ← context c
  let i : ExplainContract.Inputs := ⟨.basicV37,[],[],[],some s,physical⟩
  let cert ← (ExplainContract.checkCommand i opts child 1024).toOption
  return ⟨i,cert⟩

/-- Reject only a name conflict actually reached during heap creation.
Planning a CTAS does not install system columns. -/
private def outputConflict (names : List Name) : Bool :=
  names.length ≤ 1600 && names.all TableNamespace.idOK &&
    (!decide names.Nodup || names.any (fun n => !DDLContract.userColumn n))

private def closedFailure (c : QueryInto) (creating : Bool) : Option String := do
  let q := c.query
  if let some code := DescribedLiterals.inputFailure q then return code
  if let .select core := q.body then
    if creating && q == {body := .select {items := core.items, source := core.source}} then
      if let some (.table "pg_class" none [] ns) := core.source then
        guard (ns.all (· == "pg_catalog") && core.items.all (· matches .expression (.column ..) _))
        let cert ← (PgCatalogContract.check .basicV37 ⟨PgCatalogContract.relations⟩ [] [] q 1024).toOption
        let aliases := c.destination.aliases
        guard (aliases.length ≤ cert.output.length)
        guard (outputConflict ((MaterializationContract.projected aliases cert.output).map (·.name)))
        return "42701"
    if q == {body := .select {items := core.items}} then
      if let [.expression (.cast e ⟨.named ns "unknown",[]⟩) _] := core.items then
        guard (ns.all (· == "pg_catalog") &&
          (e matches .binary _ (.literal (.int _)) (.literal (.int _))))
        let cert ← (checkCompleteExpr 128 .basicV37 [] .empty e).toOption
        guard (cert.type.any (·.base == .int32))
        return "42846"
      if let [.expression (.column none n none) _] := core.items then
        guard (TableNamespace.idOK n)
        return "42703"
      if creating && c.destination.aliases.isEmpty then
        if let some cols := DescribedLiterals.describe core then
          if outputConflict (cols.map (·.label)) then return "42701"
  guard (planSource q false)
  let cert ← (checkQuery .basicV37 [] [] q).toOption
  if creating then
    let aliases := c.destination.aliases
    guard (aliases.length ≤ cert.output.length)
    if outputConflict ((MaterializationContract.projected aliases cert.output).map (·.name)) then
      return "42701"
  none

/-- A query without source references can still have a mandatory error in
its locking clause or WITH bindings. Restrict each binding to projections
so malformed expressions cannot create a competing earlier failure. -/
private def zeroFailure (q : Advanced.Query) (run : Bool) : Option String := do
  let empty : Advanced.Query := {body := .select {items := []}}
  if !q.ctes.isEmpty then
    guard (q == {empty with ctes := q.ctes} && q.ctes.all fun c =>
      TableNamespace.idOK c.name && c.options.search.isNone && c.options.cycle.isNone &&
      c.columns.all TableNamespace.idOK && projectionOnly c.query)
    if !(q.ctes.map (·.name)).Nodup then return "42712"
    if !inertCTEs q.ctes then return "42P10"
  if let [lock] := q.locking then
    let unlocked := {q with locking := []}
    if unlocked == empty && !lock.targets.isEmpty && lock.targets.all TableNamespace.idOK then return "42P01"
    if let .set _ _ l r := q.body then
      if unlocked == {body := q.body} && l == empty && r == empty && lock.targets.isEmpty then return "0A000"
  if run && q == {empty with limit := q.limit} then
    let some (.unary .neg (.literal (.int k))) := q.limit | none
    guard (0 < k && k ≤ 2147483647)
    return "2201W"
  none

/-- Only row population runs a domain test or the regex engine.
An ASCII bracket opening followed solely by letters or digits has
no closing delimiter. pg_class contains non-null relname rows. -/
private def populationFailure (stmt : Advanced.Statement) : Option String := do
  guard (stmt matches .materialization _ | .queryInto _)
  let c ← command stmt
  let d := c.destination
  guard (c.withData && !c.materialized && c.innerInto.isNone && d.aliases.isEmpty &&
    d.accessMethod.isNone && d.tablespace.isNone && d.onCommit.isNone && d.storage.isEmpty &&
    !d.withoutOids && d.target.database.isNone && d.target.schema.isNone &&
    TableNamespace.idOK ("_" ++ d.target.name))
  let _ ← context c true
  let ⟨.select ⟨[.expression item alias],src,p,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := c.query | none
  guard (alias.all fun n => TableNamespace.idOK n && DDLContract.userColumn n)
  if let some (.table "pg_class" none [] ns) := src then
    guard (ns.all (· == "pg_catalog") && item == .column none "oid" none)
    let some (.regex (.column none "relname" none) (.literal (.text pattern)) _ _) := p | none
    guard (pattern.startsWith "[" && pattern.length > 1 && pattern.length ≤ 64 &&
      (pattern.drop 1).toString.toList.all (fun ch => ch.toNat < 128 && ch.isAlphanum))
    return "2201B"
  guard (src.isNone && p.isNone)
  let .cast (.literal (.text raw)) ⟨.named (some "information_schema") "yes_or_no",[]⟩ := item | none
  -- Explicit varchar(3) coercion may truncate before the CHECK.
  guard (!raw.isEmpty && raw.length ≤ 128 && raw.toList.all (fun ch =>
    ch.toNat < 128 && (ch.isAlpha || ch == '_')) && raw != "NO" && !raw.startsWith "YES")
  return "23514"

private def destinationFailure (stmt : Advanced.Statement) : Option String := do
  if let some code := populationFailure stmt then return code
  if let .explainCommand opts child := stmt then
    guard (decide (ExplainContract.OptionsValid opts))
    let (c,_) ← explanation child
    let s ← context c
    guard (c.destination.target.schema.all TableNamespace.idOK &&
      TableNamespace.idOK ("_" ++ c.destination.target.name))
    if planSource c.query false then
      if let .error (.invalid d) := QueryMaterialization.check .basicV37 (some s) (some site)
          c (QueryMaterialization.explainMode opts) then
        guard (d.code.startsWith "postgresql.")
        return (d.code.drop 11).toString
    guard (c.destination.target.schema.all (· == "public"))
    return ← closedFailure c (explainFlag opts .analyze)
  let .materialization (.create _ _ schema n aliases q data) := stmt | none
  guard (schema.all (· == "public") && TableNamespace.idOK ("_" ++ n) && TableNamespace.idOK n &&
    !relationNames.contains n && !catalogNames.contains n && !catalogNames.contains ("_" ++ n))
  if aliases.isEmpty then
    if let some code := zeroFailure q data then return code
  closedFailure (← command stmt) true

def refuteDestination? (stmt : Advanced.Statement) : Option {c // destinationFailure stmt = some c} :=
  match destinationFailure stmt with
  | none => none
  | some c => some ⟨c,rfl⟩

private def simpleFormat (c : CopyCommand) : Bool :=
  match c.options with
  | [] => true
  | [("format",.scalar (.text fmt))] => ["text","csv","binary"].contains fmt
  | _ => false

/-- COPY's STDIN and STDOUT tokens both select the client stream. TO
determines the direction. A relative pathname is rejected after analysis,
so only reach that endpoint with a valid, option-free query. -/
def extraCopyEndpoint (c : CopyCommand) : Bool := Id.run do
  if c.fromInput || c.predicate.isSome then return false
  match c.subject with
  | .merge _ => return c.endpoint == .stdin && c.options.isEmpty
  | .selectInto _ _ q =>
    return c.endpoint == .stdin && simpleFormat c && projectionOnly q
  | .statement (.query q) =>
    -- COPY certifies the descriptor and the right to use the channel.
    -- There is no assertion of actual file or process availability.
    if c.options.isEmpty && (ZeroColumns.check? q).isSome then
      match c.endpoint with
      | .file _ => return true
      | .program _ => return true
      | _ => pure ()
    if c.endpoint == .stdin && simpleFormat c &&
        (projectionOnly q || (ZeroColumns.check? q).isSome) then return true
    unless projectionOnly q do return false
    match c.endpoint with
    | .stdin =>
      match c.options with
      | [] => return true
      | [(n,.scalar .omitted)] =>
        return TableNamespace.idOK n && !["format","freeze","delimiter","null","default","header",
          "quote","escape","force_quote","force_not_null","force_null","encoding","convert_selectively"].contains n
      | _ => return false
    | .file path => return !path.startsWith "/" && c.options.isEmpty
    | _ => return false
  | _ => return false

inductive UtilityError where
  | star
  | misplacedDefault
  | missingSchema (ns : Name)
  deriving Repr, BEq

def UtilityError.code : UtilityError → String
  | .missingSchema _ => "3F000"
  | .star | .misplacedDefault => "42601"

def UtilityError.detail : UtilityError → String
  | .star => "SELECT * with no tables specified is not valid"
  | .misplacedDefault => "DEFAULT is not allowed in this context"
  | .missingSchema ns => s!"Schema '{ns}' does not exist"

private def defaultClause (q : Advanced.Query) (s : Advanced.Select) : Bool :=
  q == {body := .select {items := s.items, distinct := s.distinct, groupBy := s.groupBy, having := s.having}} &&
  ((s.groupBy == [.setToDefault] && s.having.isNone) ||
    (s.groupBy.isEmpty && s.having == some .setToDefault))

private def vacant (t : Advanced.CreateTable) : Bool :=
  t.schema.all (· == "public") && TableNamespace.idOK t.name &&
  TableNamespace.idOK ("_" ++ t.name) && !relationNames.contains t.name &&
  !catalogNames.contains t.name && !catalogNames.contains ("_" ++ t.name) &&
  t.columns.isEmpty && t.constraints.isEmpty

/-- Analyze the first closed query only after earlier utility conditions
are discharged. A DELETE's WITH list is analyzed before its relation is
resolved. An unbound cursor likewise transforms its query before OPEN. -/
private def wrapped? : Advanced.Statement → Option Advanced.Query
  | .materialization (.create _ _ ns n [] q _) | .view (.create ns n [] q) => do
    guard (ns.all (· == "public") && TableNamespace.idOK n && !relationNames.contains n &&
      !catalogNames.contains n)
    return q
  | .copyCommand c => do
    guard (!c.fromInput && c.predicate.isNone && c.endpoint == .stdin && simpleFormat c)
    let .statement (.query q) := c.subject | none
    return q
  | .cursor (.declare d) => do
    guard (d.options.isEmpty && d.hold.isNone && d.into.isNone && TableNamespace.idOK d.name)
    return d.query
  | .prepared (.prepare d) => do
    guard (d.types.isEmpty && d.writtenTypes.isEmpty && TableNamespace.idOK d.name)
    let .query q := d.body | none
    return q
  | .explain opts q => if ExplainContract.OptionsValid opts then some q else none
  | .withStatement cmd => do
    guard (!cmd.recursive)
    let [b] := cmd.bindings | none
    guard (TableNamespace.idOK b.name && b.columns.isEmpty)
    let .query q := b.body | none
    return q
  | _ => none

/-- Neither a SELECT target list nor these query clauses supply a target
table column for DEFAULT. ORDER BY is reached only after all selected
expressions are valid. An unqualified star with no FROM fails sooner. -/
private def queryError? (q : Advanced.Query) : Option UtilityError := do
  guard (inertCTEs q.ctes)
  let body := {q with ctes := []}
  if body == {body := .values [[.setToDefault]]} then return .misplacedDefault
  let .select s := q.body | none
  if body == {body := .select {items := [.all none none], distinct := s.distinct}} then return .star
  guard (s.items.all literalItem && s.items.length ≤ 1600)
  let projected : Advanced.Select := {items := s.items, distinct := s.distinct}
  if defaultClause body s || body == {body := .select {projected with whereClause := some .setToDefault}} then
    return .misplacedDefault
  let [sort] := body.orderBy | none
  guard (body == {body := .select projected, orderBy := [sort]} && sort.expr == .setToDefault &&
    (sort.direction matches .basic _))
  return .misplacedDefault

/-- A fresh public destination avoids IF NOT EXISTS short-circuiting.
No earlier source or option can cause a competing failure. Star expansion
precedes both HAVING and GROUP BY. -/
inductive UtilityRejected : Advanced.Statement → UtilityError → Prop where
  | wrapped (child : wrapped? stmt = some q) (failure : queryError? q = some issue) :
      UtilityRejected stmt issue
  | star (clause : defaultClause q s = true) (items : (s.items == [.all none none]) = true) :
      UtilityRejected (.query q) .star
  | clause (clause : defaultClause q s = true)
      (items : (s.items.all literalItem && s.items.length ≤ 1600) = true) :
      UtilityRejected (.query q) .misplacedDefault
  | typed (free : vacant t = true)
      (origin : (t.options == {origin := .typed ⟨some ns,n⟩}) = true)
      (absent : (TableNamespace.idOK ns && TableNamespace.idOK n && unknownSchema ns) = true) :
      UtilityRejected (.createTable t) (.missingSchema ns)
  | check {label : Option Name} (free : vacant t = true) (name : label.all TableNamespace.idOK = true)
      (rule : (t.options == {declarations := [.rule ⟨label,.check .setToDefault,[]⟩]}) = true) :
      UtilityRejected (.createTable t) .misplacedDefault

def utilityRejection? (stmt : Advanced.Statement) : Option {e // UtilityRejected stmt e} :=
  match stmt with
  | .query q => do
    let .select s := q.body | none
    if clause : defaultClause q s = true then
      if star : (s.items == [.all none none]) = true then return ⟨.star,.star clause star⟩
      if ok : (s.items.all literalItem && s.items.length ≤ 1600) = true then
        return ⟨.misplacedDefault,.clause clause ok⟩
    none
  | .createTable t => do
    if free : vacant t = true then
      if let .typed ⟨some ns,n⟩ := t.options.origin then
        if origin : (t.options == {origin := .typed ⟨some ns,n⟩}) = true then
          if absent : (TableNamespace.idOK ns && TableNamespace.idOK n && unknownSchema ns) = true then
            return ⟨.missingSchema ns,.typed free origin absent⟩
      if let [.rule r] := t.options.declarations then
        if name : r.name.all TableNamespace.idOK = true then
          if rule : (t.options == {declarations := [.rule ⟨r.name,.check .setToDefault,[]⟩]}) = true then
            return ⟨.misplacedDefault,.check free name rule⟩
    none
  | other =>
    match child : wrapped? other with
    | none => none
    | some q =>
      match failure : queryError? q with
      | none => none
      | some e => some ⟨e,.wrapped child failure⟩

end SQLean.InitialCatalog.Transfer
