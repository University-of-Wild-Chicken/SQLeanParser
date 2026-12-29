import SQLean.PLpgSQL.PolymorphicEntry
import SQLean.TypeModifierContract.Spec
import SQLean.RoutineContract.ValuesArguments
import SQLean.RoutineContract.RangePredicates
import SQLean.RoutineContract.PositionalArguments
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors

/-! Named or mixed notation at a single installed polymorphic routine.
SQL functions and certified PL/pgSQL programs can receive positional
arguments in a single SELECT target. A function returning anonymous RECORD can also take
a positional argument list and a FROM descriptor. A variadic SQL
function accepts either an expanded positional tail or an explicit
array after VARIADIC.
The written order controls type selection. The body sees declaration
order and never receives a pure OUT argument. Positional SQL CALL
includes pure OUT placeholders during lookup, even for typed NULLs. -/
namespace SQLean.RoutineContract.NamedArguments
open Advanced SelectContract UnknownArguments
open Lean (Json toJson)

/-- The supplied declaration is already installed. Its SQL body must
parse independently, but checking the body for a particular call can
wait until we know its concrete input OIDs. -/
def sqlSource? (source : String) (r : Routine) :
    Option ((actual : Routine) × PostgresScript.DeferredBody source actual) := do
  match parsed : Advanced.parse source with
  | .ok (.routine actual) =>
    guard (r == actual && SQLDefinition.safeSettings r && r.typeColumns.isEmpty &&
      r.writtenTypes.isEmpty && signatureNamesValid r && agreesWithOutputs r &&
      (functionBehavior r).isOk && (inputArgs r).all (fun a => (OutputShape.shape? a.type).isSome))
    return ⟨actual,← PostgresScript.checkDeferredBody source actual parsed⟩
  | _ => none

open Literal

private def stored? : Advanced.Expr → Option Value
  | .cast (.literal (.text _)) ⟨.text,[]⟩ => some ⟨some .text,false⟩
  | e => value? e

/-- A target can be admitted for later typing even when some
reference depends on lookup in the completed FROM namespace. -/
def projectionItem : Advanced.SelectItem → Bool
  | .all qualifier none => qualifier.all exactIdentifier
  | .expression e label => label.all exactIdentifier && (RangeProjection.readTerm? e).isSome
  | _ => false

/-- A projected pg_catalog.pg_typeof consumes one resolved expression.
It does not coerce the input to a Boolean or evaluate the function range. -/
structure Projected (e : Advanced.Expr) where
  term : RangeProjection.Term
  reflected : Bool
  tree : (if reflected then Advanced.Expr.call ["pg_catalog","pg_typeof"] [term.tree]
          else term.tree) = e

def projected? (e : Advanced.Expr) : Option (Projected e) := do
  if let some x := RangeProjection.readTerm? e then return ⟨x.val,false,x.property⟩
  match shape : e with
  | .call ["pg_catalog","pg_typeof"] [arg] =>
    let x ← RangeProjection.readTerm? arg
    return ⟨x.val,true,by simp [shape,x.property]⟩
  | _ => none

def Projected.column (p : Projected e) (c : OutputColumn) (label : Option Name) : OutputColumn :=
  if p.reflected then ⟨outputName e label,⟨.catalogAtom .regtype,false⟩,none⟩
  else {c with name := outputName e label}

private def reflectedItem : Advanced.SelectItem → Bool
  | .expression e label => label.all exactIdentifier && (projected? e).isSome
  | item => projectionItem item

/-- Aggregate arguments are resolved in the input namespace, and
a FILTER is checked only after resolving the aggregate argument. -/
inductive AggregateArg where
  | star
  | arg (fn : AggregateFn) (operand : RangeProjection.Term) (distinct : Bool)

structure AggregateTarget where
  arg : AggregateArg
  predicate : Option Advanced.Expr
  label : Option Name

def aggregateTarget? (item : Advanced.SelectItem) : Option AggregateTarget := do
  let .expression expr label := item | none
  guard (label.all exactIdentifier)
  let (base,pred) := match expr with
    | .filteredAggregate a p => (a, some p)
    | a => (a, none)
  guard (pred.all fun e => (RangeProjection.readTerm? e).isSome)
  let arg ← match base with
    | .countAll => some AggregateArg.star
    | .aggregate fn e distinct => do
      guard (e != .null || (fn == .count && !distinct))
      pure (AggregateArg.arg fn (← RangeProjection.readTerm? e).val distinct)
    | _ => none
  return ⟨arg,pred,label⟩

def aggregates (s : Advanced.Select) : Bool :=
  s.items.any fun i => (aggregateTarget? i).isSome

/-- FETCH WITH TIES wraps the same SELECT. Only unwrap an otherwise
empty outer query so no caller clauses can silently disappear. -/
def rangeQuery? (tree : Advanced.Statement) : Option Advanced.Query := do
  let .query q := tree | none
  if let .fetchWithTies inner := q.body then
    guard (q == {body := .fetchWithTies inner} && !inner.orderBy.isEmpty && inner.limit.isSome)
    return inner
  return q

/-- The literal reader bounds numeric token sizes. Larger integers
than int8 still pass binding and may fail a later assignment cast. -/
def pageNumber? (e : Advanced.Expr) : Option (Int × Nat) := do
  if let some n := signed? e then
    guard (n.natAbs < 10 ^ 512)
    return (n,1)
  numeric? e

private def pageItem (e : Advanced.Expr) : Bool :=
  (pageNumber? e).isSome || (RangeProjection.readTerm? e).isSome

private def keyExpr (e : Advanced.Expr) : Bool :=
  sortSyntax e != .expression || (RangeProjection.readTerm? e).isSome

/-- In a flat GROUP BY, empty grouping items have no key, and a
parenthesized list contributes each key in order. ALL and DISTINCT
only affect duplicate grouping sets, which are outside this reader. -/
def flatGroup? (written : List Advanced.Expr) : Option (List Advanced.Expr) := do
  let items := match written with
    | [.pgScalar (.grouping .all _) xs] | [.pgScalar (.grouping .distinct _) xs] => xs
    | xs => xs
  let xs : List Advanced.Expr := items.flatMap fun
    | .pgScalar (.grouping .empty _) [] => []
    | .pgScalar (.grouping .tuple _) terms => terms
    | e => [e]
  guard (xs.all keyExpr)
  return xs

/-- Extract a single schema-qualified function from the complete range
item. Keep the inner and outer descriptors apart until binding. -/
private def fromItem? (stmt : Advanced.Statement) : Option (FunctionTable × Advanced.Expr) := do
  let q ← rangeQuery? stmt
  let .select s := q.body | none
  let core : Advanced.Select :=
    {items := s.items, source := s.source, whereClause := s.whereClause,
     distinct := s.distinct, distinctOn := s.distinctOn, groupBy := s.groupBy, having := s.having}
  guard (q == {body := .select core, orderBy := q.orderBy, limit := q.limit,
               offset := q.offset, offsetFirst := q.offsetFirst})
  guard (q.offset.all pageItem && q.limit.all pageItem)
  guard ((flatGroup? s.groupBy).isSome && s.having.all fun e => (RangeProjection.readTerm? e).isSome)
  guard (s.distinctOn.all keyExpr)
  guard (q.orderBy.all fun key => key.direction.stock && keyExpr key.expr)
  guard (s.whereClause.all fun e => (RangeProjection.readTerm? e).isSome)
  if aggregates s then
    guard (q.orderBy.isEmpty && q.limit.isNone && q.offset.isNone && s.whereClause.isNone &&
      s.having.isNone && !s.distinct && s.distinctOn.isEmpty)
    guard (s.items.all fun i => projectionItem i || (aggregateTarget? i).isSome)
  else
    guard (!s.items.isEmpty)
    unless s.items.all projectionItem do
      -- Reflection is confined to a plain SELECT. Grouping, ordering and
      -- filters have their own interpretation of expressions over a range.
      guard (q == {body := .select {items := s.items, source := s.source}} &&
        s.items.all reflectedItem)
  let (spec,expr) ← match s.source with
    | some (.rangeFunction expr alias names lateral ord) =>
      some (plainFunctionTable alias names lateral ord,expr)
    | some (.functionTable ..) => do
      let .select norm := (← (TypeModifierContract.query none q).toOption).body | none
      let some (.functionTable spec [expr]) := norm.source | none
      pure (spec,expr)
    | _ => none
  guard (spec.descriptors.length == 1 && !spec.hasModifiers && spec.alias.all exactIdentifier &&
    spec.aliases.all exactIdentifier &&
    (spec.descriptors.flatten ++ spec.outerDescriptor).all fun d => exactIdentifier d.name && d.collation.isNone)
  return (spec,expr)

private def application? (r : Routine) (expr : Advanced.Expr) : Option ProcedureCall := do
  let (path,args,labels) ← match expr with
    | .namedCall path written => some (path,written.map (·.expression),written.zipIdx.filterMap fun
      | (.named n _ spelling,i) => some (i,n,spelling)
      | _ => none)
    | .call path args => some (path,args,[])
    | _ => none
  guard (path == [r.schema.getD "public",r.name] && path.all exactIdentifier &&
    labels.all (fun (_,n,_) => exactIdentifier n))
  let cmd ← CallContract.expressionCall? path args
  return {cmd with namedArguments := labels}

/-- Explicit VARIADIC marks the final actual. Without that marker,
only positional notation can expand the polymorphic array parameter. -/
private def variadicExpr? (r : Routine) (expr : Advanced.Expr) : Option ProcedureCall := do
  guard (r.body.sql?.isSome && r.result != .procedure && (PositionalArguments.variadicFamily? r).isSome && !anonymousSqlRecord r)
  let (path,args,labels,packed) ← match expr with
    | .call path args => some (path,args,[],false)
    | .pgScalar (.quantifiedCall .variadic path labels []) args => do
      guard (!args.isEmpty && args.length == labels.length)
      let named := labels.zipIdx.filterMap fun (label,i) => label.map fun (n,k) => (i,n,k)
      pure (path,args,named,true)
    | _ => none
  guard (path == [r.schema.getD "public",r.name] && path.all exactIdentifier &&
    labels.all (fun (_,n,_) => exactIdentifier n))
  return {schema := r.schema <|> some "public", name := r.name, arguments := args
          namedArguments := labels, variadic := packed}

def variadicCommand? (r : Routine) (q : Advanced.Query) : Option ProcedureCall := do
  let .select s := q.body | none
  let [.expression expr none] := s.items | none
  guard (q == {body := .select {items := s.items}})
  variadicExpr? r expr

def recordRange? (r : Routine) (stmt : Advanced.Statement) :
    Option (FunctionTable × ProcedureCall) := do
  guard (anonymousSqlRecord r && !PositionalArguments.variadic r)
  let (spec,expr) ← fromItem? stmt
  return (spec,← application? r expr)

/-- SQL columns declared by the routine itself, including ordinary
scalar results. A redundant descriptor is examined only after lookup. -/
def declaredRange? (r : Routine) (stmt : Advanced.Statement) :
    Option (FunctionTable × ProcedureCall) := do
  guard ((r.body.sql?.isSome || (PLpgSQL.PolymorphicEntry.certify r).isSome) &&
    r.result != .procedure && !anonymousSqlRecord r)
  let (spec,expr) ← fromItem? stmt
  let cmd ← application? r expr <|> variadicExpr? r expr
  return (spec,cmd)

private def valuesTarget? (r : Routine) (stmt : Advanced.Statement) :
    Option (Name × ProcedureCall) := do
  guard (r.result != .procedure && r.body.sql?.isSome && (ValuesArguments.table? stmt).isSome)
  let .query q := stmt | none
  let .select s := q.body | none
  let [.expression expr alias] := s.items | none
  guard (alias.all exactIdentifier)
  let cmd ← application? r expr <|> variadicExpr? r expr
  guard (cmd.arguments.any fun
    | .column .. => true
    | .call path [.array [x],y] =>
      builtinName path == some "array_append" && ((x matches .column ..) || (y matches .column ..))
    | _ => false)
  return (alias.getD r.name,cmd)

/-- A positional call in isolation, or a SQL call over a single VALUES
relation. A target alias changes the single output label, including
when the function itself has several OUT parameters. -/
def ordinaryTarget? (r : Routine) (stmt : Advanced.Statement) :
    Option (Name × ProcedureCall) := do
  guard (r.result != .procedure && !anonymousSqlRecord r)
  if let some target := valuesTarget? r stmt then return target
  let .query q := stmt | none
  let .select s := q.body | none
  let [.expression (.call [ns,n] args) alias] := s.items | none
  guard ((r.body.sql?.isSome || (PLpgSQL.PolymorphicEntry.certify r).isSome) &&
    !PositionalArguments.variadic r)
  guard (alias.all exactIdentifier && ns == r.schema.getD "public" && n == r.name && exactIdentifier ns &&
    exactIdentifier n && q == {body := .select {items := s.items}})
  return (alias.getD n,{schema := some ns, name := n, arguments := args})

/-- Treat a single SELECT target and CALL uniformly. Leave the rest of
the query language to its own contracts. -/
def command? (r : Routine) (stmt : Advanced.Statement) : Option ProcedureCall := do
  if let some (_,cmd) := recordRange? r stmt then return cmd
  if let some (_,cmd) := declaredRange? r stmt then return cmd
  if let some (_,cmd) := ordinaryTarget? r stmt then return cmd
  if anonymousSqlRecord r then
    if let some (_,cmd) := valuesTarget? r stmt then return cmd
  let schema := r.schema.getD "public"
  if let .query q := stmt then
    if let some cmd := variadicCommand? r q then return cmd
    if let .select s := q.body then
      if let [.expression (.call [ns,n] args) none] := s.items then
        guard (anonymousSqlRecord r && !PositionalArguments.variadic r && ns == schema && n == r.name &&
          exactIdentifier ns && exactIdentifier n && q == {body := .select {items := s.items}})
        return {schema := some ns, name := n, arguments := args}
  let cmd ← match stmt with
    | .query q => do
      let .select s := q.body | none
      let [.expression (.namedCall [ns,n] args) none] := s.items | none
      guard (r.result != .procedure && q == {body := .select {items := s.items}})
      let names := args.zipIdx.filterMap fun (arg,i) => match arg with
        | .named key _ kind => some (i,key,kind)
        | _ => none
      pure ({schema := some ns, name := n, arguments := args.map CallArgument.expression, namedArguments := names} : ProcedureCall)
    | .procedureCall c => do
      guard (r.result == .procedure && c.modifier == .ordinary && c.orderBy.isEmpty)
      if c.variadic || (c.namedArguments.isEmpty && PositionalArguments.variadic r) then
        guard (c.namedArguments.isEmpty && (PositionalArguments.variadicFamily? r).isSome)
      pure c
    | _ => none
  if cmd.namedArguments.isEmpty then
    guard (r.result == .procedure && r.body.sql?.isSome &&
      exactIdentifier schema && exactIdentifier r.name)
  guard (cmd.schema == some schema && cmd.name == r.name &&
    cmd.namedArguments.all (fun (_,n,_) => exactIdentifier n))
  return cmd

/-- A VALUES scan reuses one parsed call and one resolved target across
all input rows. A uniform call supplies no particular row. -/
structure Request (r : Routine) (source : String) where
  syntaxTree : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree = none
  tree : Advanced.Statement
  parsed : Advanced.parse source = .ok tree
  cmd : ProcedureCall
  shape : command? r tree = some cmd

structure Call (r : Routine) (source : String) extends Request r source where
  values : List Value
  actuals : ∃ row, cmd.arguments.mapM (ValuesArguments.actualAt? tree row) = some values

/-- Every actual consumed by the declaration-order mapper has a
derivation at its original written position. -/
theorem Call.typed (c : Call r source) :
    c.cmd.arguments.length = c.values.length ∧
      ∃ index, ∀ e v, (e,v) ∈ c.cmd.arguments.zip c.values → ValuesArguments.Actual c.tree index e v := by
  obtain ⟨row,checked⟩ := c.actuals
  obtain ⟨len,read⟩ := ValuesArguments.aligned checked
  exact ⟨len,_,fun e v h => ValuesArguments.sound (read e v h)⟩

structure ValuesError (r : Routine) (source : String) extends Request r source where
  failure : ValuesArguments.Failure tree cmd.arguments

def request? (r : Routine) (source : String) : Option (Request r source) := do
  let syntaxTree ← (PostgresGrammar.parse source).toOption
  if raw : PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok tree =>
      match shape : command? r tree with
      | some cmd => return ⟨syntaxTree,raw,tree,parsed,cmd,shape⟩
      | none => none
    | .error _ => none
  none

def Request.apply (q : Request r source) (row : Option (ValuesArguments.Row q.tree))
    (args : q.cmd.arguments.mapM (ValuesArguments.actualAt? q.tree row) = some vs) :
    Call r source :=
  ⟨q,vs,⟨row,args⟩⟩

def Request.uniform? (q : Request r source) :
    Option (Except (ValuesError r source) (Call r source)) := do
  match args : q.cmd.arguments.mapM (ValuesArguments.actual? q.tree) with
  | some _ => return .ok (q.apply none args)
  | none => return .error ⟨q,← ValuesArguments.failure? q.tree q.cmd.arguments⟩

def readResult? (r : Routine) (source : String) :
    Option (Except (ValuesError r source) (Call r source)) :=
  (request? r source).bind Request.uniform?

def read? (r : Routine) (source : String) : Option (Call r source) :=
  (readResult? r source).bind Except.toOption

/-- The CALL mapper sees every slot for procedures. For functions drop
pure outputs, remapping default indices through their original positions.
A TABLE result has no callable positions of its own. -/
def signature (r : Routine) : Routine :=
  let visible := r.arguments.zipIdx.filter fun (a,_) => r.result == .procedure || a.mode != .output
  let defaults := visible.zipIdx.filterMap fun ((_,k),i) => (r.defaults.lookup k).map (i,·)
  {r with arguments := visible.map Prod.fst, result := .procedure, defaults}

def missing (r : Routine) (supplied : List Nat) : List Nat :=
  (List.range (signature r).arguments.length).filter fun i => !supplied.contains i

def place? (r : Routine) (positions : List Nat) (vs : List Value) : Option (List (Nat × Value)) := do
  guard (positions.length == vs.length)
  let defaults ← (missing r positions).mapM fun i => do
    let expr ← (signature r).defaults.lookup i
    return (i,← stored? expr)
  return positions.zip vs ++ defaults

variable {r : Routine} {source : String} {call : Call r source}

/-- If a caller spells VARIADIC on a named argument, the marked actual
must correspond to the last input of the declaration. -/
def positions? (r : Routine) (cmd : ProcedureCall) : Option (List Nat) := do
  let slots ← CallContract.namedPositions? (signature r) cmd
  if !cmd.variadic || slots.getLast? == some (PositionalArguments.fixed r) then return slots
  none

theorem marked_last (marked : cmd.variadic = true)
    (accepted : positions? r cmd = some slots) :
    slots.getLast? = some (PositionalArguments.fixed r) := by
  unfold positions? at accepted
  cases found : CallContract.namedPositions? (signature r) cmd with
  | none => simp [found] at accepted
  | some ds =>
    by_cases last : ds.getLast? = some (PositionalArguments.fixed r)
    · simp [found,marked,last] at accepted
      exact accepted ▸ last
    · simp [found,marked,last] at accepted

structure Layout (call : Call r source) where
  supplied : List Nat
  found : positions? r call.cmd = some supplied
  rows : List (Nat × Value)
  placed : place? r supplied call.values = some rows
  covers : (rows.map Prod.fst).Perm (List.range (signature r).arguments.length)

theorem Layout.marked (p : Layout call) (h : call.cmd.variadic = true) :
    p.supplied.getLast? = some (PositionalArguments.fixed r) :=
  marked_last h p.found

theorem Layout.once (p : Layout call) : (p.rows.map Prod.fst).Nodup :=
  p.covers.nodup_iff.mpr List.nodup_range

theorem Layout.each (p : Layout call) (i : Nat) :
    i ∈ p.rows.map Prod.fst ↔ i < (signature r).arguments.length :=
  p.covers.mem_iff.trans List.mem_range

theorem Layout.unique (p q : Layout call) : p.rows = q.rows := by
  have ord := Option.some.inj (p.found.symm.trans q.found)
  exact Option.some.inj (p.placed.symm.trans (ord.symm ▸ q.placed : place? r p.supplied call.values = some q.rows))

def layout? (call : Call r source) (ord : List Nat)
    (matched : positions? r call.cmd = some ord) : Option (Layout call) := do
  match placed : place? r ord call.values with
  | some rows =>
    if full : (rows.map Prod.fst).Perm (List.range (signature r).arguments.length) then
      return ⟨ord,matched,rows,placed,full⟩
    none
  | none => none

/-- CALL matches pure OUT placeholders during candidate selection. A typed
placeholder can constrain the family even when the input is untyped. -/
def Layout.trial (p : Layout call) : Routine :=
  let args := p.rows.attach.map fun (row : {x : Nat × Value // x ∈ p.rows}) =>
    have inBounds : row.val.1 < (signature r).arguments.length :=
      (p.each _).mp (List.mem_map.mpr ⟨row.val,row.property,rfl⟩)
    let a := (signature r).arguments[row.val.1]
    if a.mode == .output then {a with mode := .input} else a
  let outs := if r.result == .procedure then [] else r.arguments.filter (·.mode == .output)
  {r with arguments := args ++ outs, defaults := []}

/-- Every supplied slot has an actual expression and every remaining
slot has a stored default. Thus lookup sees one value for every
parameter, including any output placeholders of a procedure. -/
theorem Layout.size (p : Layout call) :
    p.rows.length = (signature r).arguments.length := by
  simpa using p.covers.length_eq

def Layout.raw (p : Layout call) := p.rows.map (·.2.type)

def Layout.flags (p : Layout call) : Option (List Bool) :=
  (signature r).arguments.zipIdx.filterMap (fun (a,i) =>
    if a.mode == .output then none else some i) |>.mapM fun i => (p.rows.lookup i).map (·.isNull)

structure Binding (p : Layout call) where
  assignment : UnknownArguments.Assignment p.trial
  actuals : assignment.raw = p.raw
  inputs : List ScalarType
  order : (inputArgs r).mapM (resolve? assignment.simple assignment.common) = some inputs
  concrete : Routine
  specialized : invocationRoutine r (some inputs) false = .ok concrete
  flags : List Bool
  nulls : p.flags = some flags

theorem Binding.unique {p : Layout call} (a b : Binding p) : a.inputs = b.inputs := by
  have same : a.assignment.arguments = b.assignment.arguments := by
    have ha := a.assignment.checked
    rw [a.actuals,← b.actuals] at ha
    exact Option.some.inj (ha.symm.trans b.assignment.checked)
  have s := a.assignment.simpleRule
  have c := a.assignment.commonRule
  rw [same] at s c
  have ordered := a.order
  rw [s.unique b.assignment.simpleRule,c.unique b.assignment.commonRule] at ordered
  exact Option.some.inj (ordered.symm.trans b.order)

def bind? (p : Layout call) (a : UnknownArguments.Assignment p.trial)
    (actual : a.raw = p.raw) : Option (Binding p) := do
  match order : (inputArgs r).mapM (resolve? a.simple a.common) with
  | some ts =>
    guard (ts.mapM (fun t => readType? (label t)) == some ts)
    match accepted : invocationRoutine r (some ts) false, flags : p.flags with
    | .ok inst, some bs => return ⟨a,actual,ts,order,inst,accepted,bs,flags⟩
    | _, _ => none
  | none => none

/-- Only supplied arguments participate in choosing a candidate.
If a stored default conflicts with a chosen element type, it fails
later in generic consistency and therefore reports 42804. -/
def Layout.candidate (p : Layout call) : Routine :=
  {p.trial with arguments := (inputArgs p.trial).take p.supplied.length}

def Layout.written (p : Layout call) := p.raw.take p.supplied.length

inductive Matched (p : Layout call) where
  | excluded (reason : Conflict p.candidate p.written)
  | noEnum (candidate : enumCandidate p.trial = true) (unknown : p.raw = [none])
  | defaultConflict (a : UnknownArguments.Assignment p.candidate) (supplied : a.raw = p.written)
      (omitted : p.supplied.length < p.raw.length) (reason : Conflict p.trial p.raw)
  | unresolved (a : UnknownArguments.Assignment p.trial) (actual : a.raw = p.raw)
      (unknown : (a.simple == .indeterminate || a.common == .indeterminate) = true)
  | missingArray (a : UnknownArguments.Assignment p.trial) (actual : a.raw = p.raw) (common : Bool)
      (demand : demandsArray a common = true) (seen : observesArray (a.family common) = true)
  | execute (args : Binding p)

def matchTypes? (p : Layout call) : Option (Matched p) := do
  if let some conflict := conflict? p.candidate p.written then return .excluded conflict
  if omitted : p.supplied.length < p.raw.length then
    if let some reason := conflict? p.trial p.raw then
      let a ← assign? p.candidate p.written
      if supplied : a.raw = p.written then return .defaultConflict a supplied omitted reason
      none
  if candidate : enumCandidate p.trial then
    if unknown : p.raw = [none] then return .noEnum candidate unknown
  let a ← assign? p.trial p.raw
  if actual : a.raw = p.raw then
    if demand : demandsArray a true then
      if seen : observesArray (a.family true) then return .missingArray a actual true demand seen
    if demand : demandsArray a false then
      if seen : observesArray (a.family false) then return .missingArray a actual false demand seen
    if unknown : a.simple == .indeterminate || a.common == .indeterminate then
      return .unresolved a actual unknown
    return .execute (← bind? p a actual)
  none

def expanding (call : Call r source) :=
  PositionalArguments.variadic r && !call.cmd.variadic

def writtenTypes (call : Call r source) := call.values.map Value.type

def expandedNulls (call : Call r source) :=
  ((call.values.take (PositionalArguments.fixed r)).map Value.isNull) ++ [false]

/-- The fixed prefix is forwarded in order and the nonempty tail becomes
one non-NULL array argument. The actuals may all be NULL. -/
structure Expansion (call : Call r source) where
  common : Bool
  resolved : PositionalArguments.Expansion r (writtenTypes call) common
  packed : PositionalArguments.Packed resolved

theorem Expansion.nonempty (x : Expansion call) :
    call.values.drop (PositionalArguments.fixed r) ≠ [] := by
  have pos := x.resolved.nonempty
  simp [writtenTypes] at pos
  intro h
  have size := congrArg List.length h
  simp at size
  omega

theorem Expansion.shape (x : Expansion call) :
    (expandedNulls call).length = x.packed.types.length ∧
      (expandedNulls call).getLast? = some false := by
  have pos := x.resolved.nonempty
  simp [writtenTypes] at pos
  simp [expandedNulls,PositionalArguments.Packed.types,x.packed.count]
  omega

theorem Expansion.unique (x y : Expansion call) : x.packed.types = y.packed.types := by
  obtain ⟨c,e,p⟩ := x
  obtain ⟨d,f,q⟩ := y
  have cd := Option.some.inj (e.form.symm.trans f.form)
  subst d
  have same : e.binding.arguments = f.binding.arguments := by
    have ha := e.binding.checked
    rw [e.supplied.trans f.supplied.symm] at ha
    exact Option.some.inj (ha.symm.trans f.binding.checked)
  have s := e.binding.simpleRule
  have k := e.binding.commonRule
  rw [same] at s k
  have simple := s.unique f.binding.simpleRule
  have common := k.unique f.binding.commonRule
  have leading := p.positions
  rw [simple,common] at leading
  have head := Option.some.inj (leading.symm.trans q.positions)
  have choice : e.choice = f.choice := by simp [PositionalArguments.Expansion.choice,simple,common]
  have item := Choice.bound.inj (p.chosen.symm.trans (choice.trans q.chosen))
  simp [PositionalArguments.Packed.types,head,item]

inductive Decision (call : Call r source) where
  | tooMany (limit : 100 < call.cmd.arguments.length)
  | syntaxError (bound : call.cmd.arguments.length ≤ 100) (order : CallContract.namesInOrder call.cmd = false)
  | variadic (bound : call.cmd.arguments.length ≤ 100) (order : CallContract.namesInOrder call.cmd = true)
      (expanded : expanding call = true) (named : call.cmd.namedArguments.isEmpty = false)
  | failedExpansion (expanded : expanding call = true) (positional : call.cmd.namedArguments.isEmpty = true)
      (d : PositionalArguments.Decision r (writtenTypes call)) (problem : Diagnostic) (failure : d.issue = some problem)
  | expanded (ordinary : expanding call = true) (positional : call.cmd.namedArguments.isEmpty = true)
      (args : Expansion call)
  | names (bound : call.cmd.arguments.length ≤ 100) (order : CallContract.namesInOrder call.cmd = true)
      (plain : expanding call = false)
      (failure : positions? r call.cmd = none)
  | matched (bound : call.cmd.arguments.length ≤ 100) (order : CallContract.namesInOrder call.cmd = true)
      (plain : expanding call = false)
      (p : Layout call) (answer : Matched p)

/-- Resolve a candidate before calling any input function for a bare
string. A caller must also certify the necessary conversions. -/
def candidate? (call : Call r source) : Option (Decision call) := do
  guard (SQLDefinition.polyDefaults r && hasPolySignature r && polyResultDeducible r)
  if bound : call.cmd.arguments.length ≤ 100 then
    if order : CallContract.namesInOrder call.cmd then
      if expanded : expanding call then
        if positional : call.cmd.namedArguments.isEmpty then
          let d ← PositionalArguments.decide? r (writtenTypes call)
          match err : d.issue with
          | some diag => return .failedExpansion expanded positional d diag err
          | none =>
            let .applicable _ _ (.pack e p) := d | none
            guard (p.types.mapM (fun t => readType? (label t)) == some p.types)
            return .expanded expanded positional ⟨_,e,p⟩
        else return .variadic bound order expanded (by simpa using positional)
      else
        have plain : expanding call = false := by simpa using expanded
        match matched : positions? r call.cmd with
        | none => return .names bound order plain matched
        | some pos =>
          let p ← layout? call pos matched
          return .matched bound order plain p (← matchTypes? p)
    else return .syntaxError bound (by simpa using order)
  else return .tooMany (Nat.lt_of_not_ge bound)

/-- A bare string has no input OID but is never a NULL. Function
positions already exclude OUT slots. Reading the resolved type at the
declaration position checks its conversion even after reordering.
For CALL the index is instead in the complete procedure signature. -/
def Value.unknownString (v : Value) : Bool := v.type.isNone && !v.isNull

/-- A procedure placeholder can need conversion even though the
body never reads it. The specialized declaration keeps every slot. -/
def Binding.target? {p : Layout call} (a : Binding p) (i : Nat) : Option ScalarType :=
  if r.result == .procedure then
    a.concrete.arguments[i]?.bind fun arg => routineType arg.type
  else a.inputs[i]?

def Decision.conversions (decision : Decision call) : Bool :=
  if call.values.any Value.unknownString then
    match decision with
    | .expanded _ _ x => call.values.zipIdx.all fun (v,i) =>
        let ty := x.packed.leading[i]?.getD x.packed.item
        !v.unknownString || ty == .text || ty == .varchar []
    | .matched _ _ _ p (.execute a) =>
      p.rows.all fun (i,v) =>
        !v.unknownString || decide (a.target? i = some .text ∨ a.target? i = some (.varchar []))
    | _ => false
  else true

def decide? (call : Call r source) : Option (Decision call) := do
  let d ← candidate? call
  if d.conversions then some d else none

theorem conversions_checked (h : decide? call = some d) : d.conversions = true := by
  unfold decide? at h
  cases e : candidate? call with
  | none => simp [e] at h
  | some cand =>
    cases k : cand.conversions <;> simp [e,k] at h
    exact h ▸ k

theorem string_target {p : Layout call} {a : Binding p} {i : Nat} {v : Value}
    (bound : call.cmd.arguments.length ≤ 100)
    (order : CallContract.namesInOrder call.cmd = true)
    (plain : expanding call = false)
    (decision : decide? call = some (.matched bound order plain p (.execute a)))
    (needed : call.values.any Value.unknownString = true)
    (mem : (i,v) ∈ p.rows) (str : v.unknownString = true) :
    a.target? i = some .text ∨ a.target? i = some (.varchar []) := by
  have h := conversions_checked decision
  simp only [Decision.conversions,needed,ite_true] at h
  have fits := List.all_eq_true.mp h _ mem
  simpa [str] using fits

def Decision.issue : Decision call → Option Diagnostic
  | .failedExpansion _ _ _ problem _ => some problem
  | .tooMany .. => some ⟨"postgresql.54023","Too many arguments"⟩
  | .syntaxError .. => some ⟨"postgresql.42601","Duplicate argument name or misplaced positional argument"⟩
  | .variadic .. => some ⟨"postgresql.42883","Named notation cannot expand a variadic argument"⟩
  | .names .. => some ⟨"postgresql.42883","No candidate matches these names or omitted positions"⟩
  | .matched _ _ _ _ (.noEnum ..) => some ⟨"postgresql.42883","Unknown input cannot identify an enum"⟩
  | .matched _ _ _ _ (.excluded _) => some ⟨"postgresql.42883","No candidate accepts these argument types"⟩
  | .matched _ _ _ _ (.missingArray ..) => some ⟨"postgresql.42704","No catalog array type for the selected element"⟩
  | .matched _ _ _ _ (.defaultConflict ..) => some ⟨"postgresql.42804","Stored defaults conflict with the polymorphic type"⟩
  | .matched _ _ _ _ (.unresolved ..) => some ⟨"postgresql.42804","Could not determine polymorphic type"⟩
  | _ => none

def Decision.stage : Decision call → String
  | .failedExpansion _ _ d .. => d.stage
  | .expanded .. => "bound"
  | .tooMany .. => "argument-count"
  | .syntaxError .. => "notation"
  | .variadic .. | .names .. => "name-lookup"
  | .matched _ _ _ _ (.noEnum ..) | .matched _ _ _ _ (.excluded _) => "candidate-lookup"
  | .matched _ _ _ _ (.defaultConflict ..)
  | .matched _ _ _ _ (.unresolved ..) | .matched _ _ _ _ (.missingArray ..) => "argument-resolution"
  | .matched _ _ _ _ (.execute _) => "bound"

def Decision.inputs : Decision call → Option (List ScalarType × List Bool)
  | .expanded _ _ x => some (x.packed.types,expandedNulls call)
  | .matched _ _ _ _ (.execute a) => some (a.inputs,a.flags)
  | _ => none

theorem Decision.ready (d : Decision call) : d.issue = none ↔ d.inputs.isSome = true := by
  cases d with
  | matched _ _ _ _ result => cases result <;> simp [issue,inputs]
  | _ => simp [issue,inputs]

def Decision.report {call : Call r source} (d : Decision call) : Json :=
  let base := [("stage",toJson d.stage),("supplied",toJson call.cmd.arguments.length)]
  let base := base ++ (ValuesArguments.scope? call.tree).toList.map fun s => ("valuesSource",s.report)
  let base := base ++ d.issue.toList.map (fun diag => ("sqlstate",toJson (diag.code.drop "postgresql.".length).toString))
  let base := base ++ d.inputs.toList.flatMap fun (ts,bs) =>
    [("inputTypes",toJson (ts.map label)),("nullInputs",toJson bs)]
  let base := if call.cmd.variadic then ("variadic",toJson "explicit") :: base else base
  Json.mkObj (base ++ match d with
    | .expanded _ _ x => [("variadic",toJson "expanded"),
        ("variadicElements",toJson (call.values.length - PositionalArguments.fixed r)),
        ("elementType",toJson (label x.packed.item))]
    | .failedExpansion .. => [("variadic",toJson "expanded")]
    | .matched _ _ _ p _ => [("positions",toJson p.supplied),("defaults",toJson (missing r p.supplied))]
    | _ => [])

/-- A NULL supplied by a Var of a multirow VALUES scan is invisible
to strict constant folding. The planner can inspect the SQL body for
scalar inlining before any per-row call is skipped. A literal NULL,
including one from a pulled-up singleton, avoids that inspection.
This judgment applies only after the strict null action is established. -/
def strictPlan? (call : Call r source) : Option Bool := do
  let some t := ValuesArguments.table? call.tree | return false
  let behavior ← (functionBehavior r).toOption
  if t.rows.length == 1 || behavior.securityDefiner ||
      (effectiveResult r matches .setOf _ | .table _) ||
      r.properties.any (fun p => p matches .config _) then return false
  guard (!anonymousSqlRecord r && (outputArgs r).length ≤ 1 &&
    (inputArgs r).length ≤ call.cmd.arguments.length)
  if !expanding call && call.cmd.arguments.any (fun e => (Literal.value? e).any (·.isNull)) then
    return false
  guard (call.cmd.arguments.all (fun e => e matches .column ..))
  return true

theorem strictPlan_multirow (call : Call r source) (h : strictPlan? call = some true) :
    ∃ t, ValuesArguments.table? call.tree = some t ∧ 1 < t.rows.length := by
  unfold strictPlan? at h
  cases rows : ValuesArguments.table? call.tree with
  | none => simp [rows] at h
  | some t =>
    refine ⟨t,rfl,?_⟩
    have ne : t.rows.length ≠ 0 := fun h => t.filled (List.length_eq_zero_iff.mp h)
    by_cases one : t.rows.length = 1
    · cases behavior : (functionBehavior r).toOption <;> simp [rows,one,behavior] at h
    · omega

def variadicConditions := [
  "The SQL declaration is installed and is the only candidate in the given schema, defaulting to public. PostgreSQL 16.15 stock types, casts and range constructors apply. A VARIADIC actual is already packed. An ordinary positional tail creates one non-NULL array."]

def conditions := [
  "An installed declaration is the only candidate in the named schema. An unqualified declaration belongs to public. The call uses the PostgreSQL 16.15 stock types, casts and range constructors and no explicit VARIADIC keyword."]

end SQLean.RoutineContract.NamedArguments
