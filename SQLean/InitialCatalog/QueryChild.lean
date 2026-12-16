import SQLean.InitialCatalog.CheckedCalls
import SQLean.SelectContract.Checker
import SQLean.ExplainSyntax

/-! Query transformation precedes creating a destination, populating it, or
planning EXPLAIN. A failed lookup at this stage is independent of those later
obligations. A successful transformation would not suffice for acceptance. -/
namespace SQLean.InitialCatalog.QueryChild
open Advanced SelectContract

private def child? : Advanced.Statement → Option Advanced.Query
  | .query q | .selectInto _ q | .materialization (.create _ _ _ _ _ q _) => some q
  | .prepared (.prepare d) => do
    guard (TableNamespace.idOK d.name && d.writtenTypes.isEmpty)
    let .query q := d.body | none
    return q
  | .view (.create _ _ _ q) => some q
  | .view (.define d) => do
    guard (!d.recursive && d.into.isNone && d.options.isEmpty && d.checkOption.isNone)
    return d.query
  | .queryInto cmd => if cmd.innerInto.isNone then some cmd.query else none
  | .explain opts q => if ExplainContract.OptionsValid opts then some q else none
  | .explainCommand opts child => do
    guard (decide (ExplainContract.OptionsValid opts))
    match child with
    | .selectInto _ q | .materialization (.create _ _ _ _ _ q _) => some q
    | .queryInto cmd => if cmd.innerInto.isNone then some cmd.query else none
    | _ => none
  | _ => none

private def pointInput (scope : Scope) (e : Advanced.Expr) : Bool := Id.run do
  match e with
  | .cast (.literal (.text raw)) t =>
    unless t.modifiers.isEmpty && concreteType t == some (.catalogAtom .point) do return false
    let s := raw.trimAscii.toString
    unless s.startsWith "(" && s.endsWith ")" do return false
    let [a,b] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
    return [a,b].all fun part => LiteralInput.classify .doublePrecision part == .accepted
  | .call ["point"] [a,b] | .call ["pg_catalog","point"] [a,b] =>
    return [a,b].all fun x =>
      (checkCompleteExpr 128 .basicV37 [] scope x).toOption.any fun cert =>
        cert.type.any (·.base.numericRank.isSome)
  | _ => return false

/-- The initial operator set has no # for an integer array and no +, -,
&, or | from integer[] to integer[], unknown, or integer. An invalid array
input must fail earlier and cannot justify overload failure. -/
private def arrayOperator (op : String) (args : List Advanced.Expr) : Bool := Id.run do
  let intArray := fun (e : Advanced.Expr) => match e with
    | .cast (.literal (.text text)) t =>
      t.modifiers.isEmpty && concreteType t == some (.array .int32) &&
        LiteralInput.classify (.array .int32) text == .accepted
    | _ => false
  match args with
  | [a] => return op == "#" && intArray a
  | [a,b] =>
    unless ["+","-","&","|"].contains op && intArray a do return false
    match b with
    | .literal (.int i) => return i ≤ 2147483647
    | .literal (.text _) => return true
    | _ => return intArray b
  | _ => return false

/-- Cross only an argument with a checked scalar type and collation or an
independently checked one-column ARRAY sublink. Leave record field projection
in function notation to a checker carrying a composite descriptor. -/
private def ready (scope : Scope) (e : Advanced.Expr) : Bool := Id.run do
  if e matches .row _ then return false
  if QueryLookup.bound e then return true
  if pointInput scope e then return true
  if let .array xs := e then
    if !xs.isEmpty && xs.all (pointInput scope) then return true
  if let .arrayQuery q := e then
    let .ok cert := checkQuery .basicV37 [] [] q 256 | return false
    let [col] := cert.output | return false
    return col.type.base == .int32 || col.type.base == .text
  let .ok cert := checkCompleteExpr 256 .basicV37 [] scope e | return false
  return cert.type.all (·.base != .catalogAtom .anonymousRecord)

private def expression : Nat → Scope → Advanced.Expr → Option QueryLookup.Error
  | 0, _, _ => none
  | fuel+1, scope, e => do
    if let some failure := QueryLookup.expression 64 e then return failure
    let visit := expression fuel scope
    let first := fun (args : List Advanced.Expr) => (args.find? fun x => !ready scope x).bind visit
    match e with
    | .call path args =>
      unless args.all (ready scope) do return ← first args
      if let ["pg_temp",name] := path then
        guard (TableNamespace.idOK name && args.length ≤ 100)
        return .noSchema "pg_temp"
      QueryLookup.callFailure path args false
    | .pgScalar (.operatorCall op _) args =>
      unless args.all (ready scope) do return ← first args
      guard ((op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]) && op.symbol.utf8ByteSize ≤ 63)
      let symbol := if op.symbol == "!=" then "<>" else op.symbol
      guard (arrayOperator symbol args || !stockOperatorNames.contains symbol)
      return .noOperator op.symbol
    | .pgScalar (.quantifiedCall _ path names _) args
    | .pgScalar (.orderedCall path names _) args =>
      guard (names.all Option.isNone && names.length ≤ args.length)
      if args.all (ready scope) then QueryLookup.callFailure path (args.take names.length) true
      else first args
    | .cast arg t =>
      guard (decide (DataTypeWellFormed t) && (concreteType t).isSome)
      visit arg
    | .arrayQuery q | .scalarQuery q | .exists q => QueryLookup.refute? q
    | .filteredAggregate agg predicate =>
      let cert ← (checkCompleteExpr 256 .basicV37 [] scope predicate).toOption
      guard (cert.type.any (·.base == .bool))
      visit agg
    | .binary op a b =>
      if op == .and || op == .or then return ← visit a
      if op == .add && arrayOperator "+" [a,b] then return .noOperator "+"
      if op == .sub && arrayOperator "-" [a,b] then return .noOperator "-"
      first [a,b]
    | .unary _ a | .isNull a _ | .fieldSelect a _ | .extract _ a | .collate a _ |
      .aggregate _ a _ | .subscript a _ |
      .pgScalar (.appliedWindow _) (a :: _) => visit a
    | .concat a b | .pattern a b _ | .regex a b _ _ |
      .containment a b _ | .overlap a b | .distinctFrom a b _ | .nullIf a b => first [a,b]
    | .inList a (b :: _) => first [a,b]
    | .array xs | .row xs | .coalesce xs | .greatest xs | .least xs => first xs
    | _ => none

/-- A range function can refer to the preceding input even without LATERAL.
Do not cross a join's left input unless its complete source was certified. -/
private def rangeFailure (scope : Scope) : Advanced.From → Option QueryLookup.Error
  | .rangeFunction e .. | .functionTable _ (e :: _) => expression 64 scope e
  | .table n _ _ ns => QueryLookup.relation ns n
  | .derived q _ _ lateral | .derivedAnonymous q lateral => do
    if let some issue := QueryLookup.refute? q then return issue
    guard (lateral && q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
    let .select s := q.body | none
    match s.source with
    | some (.rangeFunction e ..) | some (.functionTable _ (e :: _)) => expression 64 scope e
    | _ => none
  | _ => none

/-- These projected columns are independently checked with protocol Describe.
Only one bare pg_class range may use the projection, never a column alias
list, a composite descriptor or star expansion. An unlisted field cannot
supply negative evidence. -/
private def classColumns : List (String × Advanced.TypeName) :=
  [("oid", .named (some "pg_catalog") "oid"),
   ("relname", .name),
   ("relfilenode", .named (some "pg_catalog") "oid"),
   ("reltuples", .real),
   ("reltoastrelid", .named (some "pg_catalog") "oid"),
   ("relhassubclass", .bool),
   ("relispopulated", .bool),
   ("reloptions", .array .text)]

private def sourceScope (src : Option Advanced.From) : Option Scope := do
  let catalog : Advanced.Catalog := match src with
    | some (.table "pg_class" _ [] _) =>
      [{name := "pg_class", schema := some "pg_catalog",
        columns := classColumns.map fun (n,t) => {name := n, type := ⟨t,[]⟩}}]
    | _ => []
  let cert ← (checkSource 256 .basicV37 catalog [] [] src).toOption
  return cert.scope

private def firstRange : Nat → Advanced.From → Option Advanced.From
  | 0, _ => none
  | _+1, .decorated _ (.database _) _ => none
  | fuel+1, .decorated src .. | fuel+1, .join _ src .. => firstRange fuel src
  | _+1, src => some src

private def scopedFailure (q : Advanced.Query) : Option QueryLookup.Error := do
  guard (!q.recursive && q.locking.isEmpty)
  if let cte :: _ := q.ctes then
    guard ((q.ctes.map (·.name)).eraseDups.length == q.ctes.length &&
      q.ctes.all (fun c => TableNamespace.idOK c.name && !c.options.traversal))
    if let some issue := QueryLookup.refute? cte.query then return issue
  let s ← match q.body with
    | .select s | .namedWindows s .. => some s
    | _ => none
  if let cte :: _ := q.ctes then
    -- Once the single binding has been checked, an unrelated first
    -- relation cannot be supplied by this WITH clause.
    guard (q.ctes.length == 1 && cte.columns.isEmpty)
    let _ ← (checkQuery .basicV37 [] [] cte.query 256).toOption
    let .table n _ _ ns ← s.source.bind (firstRange 64) | none
    guard (ns.isSome || n != cte.name)
    return ← QueryLookup.relation ns n
  if let some (.join kind left right _) := s.source then
    if kind == .inner || kind == .cross || kind == .left then
      if let some scope := sourceScope (some left) then
        if let some issue := rangeFailure scope right then return issue
  if let some src := s.source.bind (firstRange 64) then
    if let some issue := rangeFailure .empty src then return issue
  let scope ← sourceScope s.source
  for item in s.items do
    match item with
    | .expression e _ =>
      unless ready scope e || e == .countAll do return ← expression 64 scope e
    | .all none none =>
      guard (!scope.output.isEmpty && !(s.source matches some (.table ..)))
    | _ => none
  s.whereClause.bind (expression 64 scope)

/-- PREPARE resolves parameter type names before transforming its query.
An explicitly unknown parameter is inferred, so a missing FROM relation
can still fail first. For inferred signatures, cross only a bare range
call, a literal argument, or the first numbered parameter. -/
private def preparedFailure (d : PreparedQuery) (q : Advanced.Query) : Option QueryLookup.Error := do
  guard (!q.recursive && q.ctes.isEmpty && q.locking.isEmpty)
  let .select s := q.body | none
  match d.types with
  | [⟨.named none "unknown",[]⟩] =>
    guard (s.source matches some (.table ..))
    QueryLookup.refute? q
  | ⟨.named ns n,[]⟩ :: _ =>
    guard (TableNamespace.idOK n && ns.all TableNamespace.idOK)
    guard (hasType? ns n == some false)
    return .noType n
  | [] =>
    match s.source with
    | some (.rangeFunction (.call _ []) ..) => QueryLookup.refute? q
    | none =>
      let [.expression e _] := s.items | none
      guard (e matches .call _ [.literal (.text _)] | .cast (.parameter (.numbered 1)) _ |
        .binary _ (.cast (.parameter (.numbered 1)) _) _)
      QueryLookup.expression 64 e
    | _ => none
  | _ => none

/-- Existing plain SELECT judgments retain priority, including positive
overload certificates. Reuse only their negative results inside wrappers. -/
private def failure? (stmt : Advanced.Statement) (q : Advanced.Query) : Option QueryLookup.Error := do
  if let .prepared (.prepare d) := stmt then return ← preparedFailure d q
  if let some issue := QueryLookup.refute? q then
    if stmt matches .query _ then return ← none
    return issue
  if let some result := CheckedCalls.decide? q then
    if stmt matches .query _ then return ← none
    let .error issue := result | none
    return issue
  scopedFailure q

structure Rejection (stmt : Advanced.Statement) where
  query : Advanced.Query
  child : child? stmt = some query
  error : QueryLookup.Error
  rejected : failure? stmt query = some error

def refute? (stmt : Advanced.Statement) : Option (Rejection stmt) :=
  match h : child? stmt with
  | none => none
  | some q =>
    match failed : failure? stmt q with
    | none => none
    | some issue => some ⟨q,h,issue,failed⟩

end SQLean.InitialCatalog.QueryChild
