import SQLean.VisibleScalar.Ranking

/-! Single-call projections with a supplied overload set. The argument
derivation fixes the known parameter OIDs before path resolution. A second,
independent SELECT derivation checks the context of the selected result.
No declaration body or catalog function is executed. -/
namespace SQLean.VisibleScalar
open Advanced SelectContract

abbrev E := Advanced.Expr
abbrev Q := Advanced.Query

structure Call where
  name : String
  arguments : List E
  marked : Bool

/-- Qualify the same stock type in cast targets and stored declarations.
The source call and the exact normalization remain part of the certificate. -/
def Call.resolved (call : Call) : List E :=
  call.arguments.map fun
    | .cast arg t => .cast arg (stockType t)
    | e => e

/-- Closed arguments cannot read a relation, a caller slot or another
overloaded call. Unknown constants have no exact input identity. -/
private def closed : Nat → E → Bool
  | _ + 1, .literal _ | _ + 1, .null | _ + 1, .decimal _ => true
  | _ + 1, .unary .neg (.literal (.int _)) | _ + 1, .unary .neg (.decimal _) => true
  | fuel + 1, .cast e _ => closed fuel e
  | fuel + 1, .array xs => xs.all (closed fuel)
  | _, _ => false

/-- Applications whose arguments have already been traversed use the same
name and marker checks as isolated calls. The caller supplies the scope. -/
def visibleApplication (s : Snapshot) (e : E) : Option Call := do
  let c ← match e with
    | .call [n] args => some (Call.mk n args false)
    | .pgScalar (.quantifiedCall .variadic [n] labels []) args => do
      guard (!args.isEmpty && labels.length == args.length && labels.all Option.isNone)
      return ⟨n,args,true⟩
    | _ => none
  guard (s.names.contains c.name && c.arguments.length ≤ 100)
  return c

private def application (s : Snapshot) (e : E) : Option Call := do
  let c ← visibleApplication s e
  guard (c.arguments.all (closed 1024))
  return c

inductive Context where
  | direct
  | unary (op : UnOp)
  | test (negated : Bool)
  | cast (target : Advanced.DataType)
  | stock (path : List String)
  | left (op : BinOp) (rhs : E)
  | right (op : BinOp) (lhs : E)
  | subquery (label : Option String)

def Context.apply (e : E) : Context → E
  | .direct => e
  | .unary op => .unary op e
  | .test neg => .isNull e neg
  | .cast t => .cast e t
  | .stock path => .call path [e]
  | .left op rhs => .binary op e rhs
  | .right op lhs => .binary op lhs e
  | .subquery label => .scalarQuery {body := .select {items := [.expression e label]}}

private def focus (s : Snapshot) (e : E) : Option (E × Context) := do
  if (application s e).isSome then return (e,.direct)
  match e with
  | .unary op a => return (a,.unary op)
  | .isNull a neg => return (a,.test neg)
  | .cast a t => return (a,.cast t)
  | .binary op a b =>
    if closed 1024 b then return (a,.left op b)
    guard (a matches .literal _ | .null)
    return (b,.right op a)
  | .scalarQuery ⟨.select ⟨[.expression a label],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (label.all TableNamespace.idOK)
    return (a,.subquery label)
  | .call path [a] =>
    let n ← builtinName path
    guard (path == ["pg_catalog",n] || !s.names.contains n)
    return (a,.stock path)
  | _ => none

inductive Position where
  | target
  | filter (projection : E)
  | sort (projection : E) (direction : SortDirection) (nullsFirst : Option Bool)

structure Site where
  position : Position
  label : Option String
  context : Context
  term : E

/-- A scalar subquery inherits the label of its only projection. Substitution
of the selected type must not replace that label with the parameter name. -/
private def Site.outputName (site : Site) : String :=
  match site.context with
  | .subquery label => label.getD (outputLabel site.term).2
  | _ => (outputLabel (site.context.apply site.term)).2

def Site.query (site : Site) (e : E) (lift : Bool) : Q :=
  let value := site.context.apply e
  let item := fun x => Advanced.SelectItem.expression x site.label
  match site.position with
  | .target =>
    let label := if lift then some (site.label.getD site.outputName)
      else site.label
    {body := .select {items := [.expression value label]}}
  | .filter x => {body := .select {items := [item x], whereClause := some value}}
  | .sort x dir nulls => {body := .select {items := [item x]},orderBy := [⟨value,dir,nulls⟩]}

private def site? (s : Snapshot) (q : Q) : Option Site := do
  let ⟨.select ⟨[.expression e label],none,pred,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ := q | none
  guard (label.all TableNamespace.idOK)
  let (expr,pos) ← match pred,orders with
    | none,[] => some (e,Position.target)
    | some w,[] => do guard (e matches .literal _); pure (w,Position.filter e)
    | none,[o] => do guard (e matches .literal _); pure (o.expr,Position.sort e o.direction o.nullsFirst)
    | _,_ => none
  let (term,context) ← focus s expr
  return ⟨pos,label,context,term⟩

def Call.supplied (call : Call) (types : List SelectContract.ExprType) :=
  scalarInputs call.resolved types

/-- The function receives the selected input types even when a typmod
was present in the call. A NAME operand can supply C collation to a
TEXT result. Retain that derivation at a direct projection. -/
private def argumentCollation (args : List E) (types : List SelectContract.ExprType)
    (effects : List CollationDerivation) (inputs : List ScalarType) : Option CollationDerivation := do
  let coerced ← coercedCollations args types effects inputs
  CollationDerivation.mergeList coerced

/-- A stock nullary result can already have a non-null guarantee
(for example, current_database()). Do not transfer that guarantee to
an application declaration with the same input signature. -/
private def nullable (r : Entry) (t : ScalarType) (types : List SelectContract.ExprType) : Bool :=
  if r.stockOid.isNone then true
  else if r.name == "make_interval" then
    -- The omitted stock parameters are non-null integer or float zeros.
    types.any SelectContract.ExprType.nullable
  else if r.inputs.isEmpty then
    (callSignature ["pg_catalog",r.name] []).all fun ty => ty.base != t || ty.nullable
  else true

private def directColumn (site : Site) (r : Entry) (input : CollationDerivation) (t : ScalarType)
    (types : List SelectContract.ExprType) : OutputColumn :=
  ⟨site.label.getD (outputLabel site.term).2,⟨t,nullable r t types⟩,(t.collationResult input).identity⟩

/-- A fresh parameter models a nested result only if its OID and
collation are identical to the selected return descriptor. -/
private def compatibleResult (input : CollationDerivation) (out : ScalarType) : Bool :=
  concreteType (RoutineContract.storedOidType out) == some out &&
    (out.collationResult input).identity == out.defaultCollation

def Site.lifted (site : Site) : Q := site.query (.parameter (.numbered 1)) true

private def binding (t : ScalarType) : SelectContract.ParameterEnv := [⟨1,RoutineContract.storedOidType t,true⟩]

/-- For a surrounding stock call, the selected user result is concrete.
Absence requires a closed stock family and a failed ordinary lookup. -/
private def missingOuter (site : Site) (t : ScalarType) : Bool :=
  match site.position,site.context with
  | .target,.stock path =>
    let args := [ScalarInput.known ⟨t,true⟩]
    (callSignature path args).isNone &&
      (stockCallFailure? path args).any (fun f => f.1 == "42883")
  | _,_ => false

abbrev Decision := SuppliedBoundary.Decision

inductive Judgment (site : Site) (r : Entry) (input : CollationDerivation)
    (types : List SelectContract.ExprType) : Decision → Prop where
  | wrongKind (other : r.kind ≠ .function) : Judgment site r input types (.reject "42809")
  | direct (kind : r.kind = .function) (returns : r.result = some t)
      (target : site.position = .target) (bare : site.context = .direct) :
      Judgment site r input types (.project [directColumn site r input t types])
  | project (kind : r.kind = .function) (returns : r.result = some t)
      (collation : compatibleResult input t = true)
      (typed : SelectContract.SelectValid .basicV37 [] (binding t) site.lifted cols) :
      Judgment site r input types (.project cols)
  | missing (kind : r.kind = .function) (returns : r.result = some t)
      (absent : missingOuter site t = true) : Judgment site r input types (.reject "42883")

private def decideSite (site : Site) (r : Entry) (input : CollationDerivation)
    (types : List SelectContract.ExprType) :
    Option {out // Judgment site r input types out} := do
  if kind : r.kind = .function then
    match returns : r.result with
    | none => none
    | some t =>
      match target : site.position, bare : site.context with
      | .target,.direct => return ⟨_,.direct kind returns target bare⟩
      | _,_ => pure ()
      if safe : compatibleResult input t = true then
        match SelectContract.checkQuery .basicV37 [] (binding t) site.lifted with
        | .ok cert => return ⟨_,.project kind returns safe cert.valid⟩
        | .error _ =>
          if absent : missingOuter site t = true then return ⟨_,.missing kind returns absent⟩
          none
      else none
  else return ⟨_,.wrongKind kind⟩

/-- Check an untyped string using its selected input OID. A cast
expression has its own input judgment. Both kind errors and overload
ambiguity precede invocation of the unknown argument's input function. -/
def Call.conversion (call : Call) (r : Entry) (inputs : Signature) : LiteralInput.Outcome :=
  if r.kind == .function then
    positionalLiteralInputs inputs (call.resolved.map functionStringLiteral)
  else .accepted

inductive Resolution (site : Site) (call : Call) {s n args marked} (choice : Choice s n args marked)
    (input : CollationDerivation)
    (types : List SelectContract.ExprType) : Decision → Prop where
  | chosen (single : choice.tied = [])
      (converted : call.conversion choice.entry args = .accepted)
      (checked : Judgment site choice.entry input types out) :
      Resolution site call choice input types out
  | inputError (single : choice.tied = [])
      (refused : call.conversion choice.entry args = .refused code) :
      Resolution site call choice input types (.reject code)
  | ambiguous (more : choice.tied ≠ []) : Resolution site call choice input types (.reject "42725")

private def resolveSite (site : Site) (call : Call) {s n args marked} (choice : Choice s n args marked)
    (input : CollationDerivation)
    (types : List SelectContract.ExprType) : Option {out // Resolution site call choice input types out} := do
  if single : choice.tied = [] then
    match converted : call.conversion choice.entry args with
    | .outside => none
    | .refused _ => return ⟨_,.inputError single converted⟩
    | .accepted =>
      let out ← decideSite site choice.entry input types
      return ⟨out.val,.chosen single converted out.property⟩
  else return ⟨_,.ambiguous single⟩

/-- A tie between different effective signatures has no selected
declaration. For one surviving vector the path can still leave several
declarations tied, for instance after omission of default arguments. -/
inductive Binding (s : Snapshot) (site : Site) (call : Call)
    (types : List SelectContract.ExprType) (effects : List CollationDerivation) : Decision → Type where
  | chosen (inputs : Signature)
      (only : signatures? s call.name call.marked (call.supplied types) = some [inputs])
      (choice : Choice s call.name inputs call.marked) (input : CollationDerivation)
      (derived : argumentCollation call.resolved types effects inputs = some input)
      (proof : Resolution site call choice input types out) :
      Binding s site call types effects out
  | missing (excluded : signatures? s call.name call.marked (call.supplied types) = some []) :
      Binding s site call types effects (.reject "42883")
  | ambiguous (first second : Signature) (rest : List Signature)
      (ranked : signatures? s call.name call.marked (call.supplied types) = some (first :: second :: rest))
      (distinct : (first :: second :: rest).Nodup) :
      Binding s site call types effects (.reject "42725")

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decode schema = some snapshot
  tables : Advanced.decodeCatalogJson schema = .ok []
  site : Site
  context : site? snapshot q = some site
  shape : site.query site.term false = q
  call : Call
  applicationShape : application snapshot site.term = some call
  types : List SelectContract.ExprType
  checked : ExprListValidCore (QueryValid .basicV37 [] []) [] [] .empty call.resolved types []
  effects : List CollationDerivation
  collations : ExprCollationListValidCore (QueryValid .basicV37 [] []) .basicV37 [] []
    .empty call.resolved types effects
  decision : Decision
  binding : Binding snapshot site call types effects decision

private def bindCall? (s : Snapshot) (site : Site) (call : Call)
    (types : List SelectContract.ExprType) (effects : List CollationDerivation) :
    Option ((out : Decision) × Binding s site call types effects out) := do
  match ranked : signatures? s call.name call.marked (call.supplied types) with
  | none => none
  | some [] => return ⟨_,.missing ranked⟩
  | some [args] =>
    let choice ← choose? s call.name args call.marked
    match derived : argumentCollation call.resolved types effects args with
    | none => none
    | some input =>
      let out ← resolveSite site call choice input types
      return ⟨out.val,.chosen args ranked choice input derived out.property⟩
  | some (a :: b :: rest) =>
    if distinct : (a :: b :: rest).Nodup then
      return ⟨_,.ambiguous a b rest ranked distinct⟩
    none

/-- Bind the typed, collated argument list in the actual FROM namespace.
An isolated application has empty scope. Nested calls use the scope
certified by the containing SELECT. -/
structure Invocation (snap : Snapshot) (scope : SelectContract.Scope) (site : Site) (call : Call) where
  types : List SelectContract.ExprType
  checked : ExprListValidCore (QueryValid .basicV37 [] []) [] [] scope call.resolved types []
  effects : List CollationDerivation
  collations : ExprCollationListValidCore (QueryValid .basicV37 [] []) .basicV37 [] []
    scope call.resolved types effects
  decision : Decision
  binding : Binding snap site call types effects decision

def invoke? (snap : Snapshot) (scope : SelectContract.Scope) (site : Site) (call : Call) :
    Option (Invocation snap scope site call) := do
  let sub := checkExpressionSubquery 1024 .basicV37 [] []
  let typed ← (checkExprListCore _ [] sub 1024 [] scope call.resolved).toOption
  let coll ← (checkCollationListCore _ [] sub 1024 .basicV37 [] scope call.resolved).toOption
  if same : coll.types = typed.types then
    if closedArgs : typed.uses = [] then
      let ⟨decision,proof⟩ ← bindCall? snap site call typed.types coll.derivations
      return ⟨typed.types,closedArgs ▸ typed.valid,coll.derivations,same ▸ coll.valid,decision,proof⟩
  none

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  match supplied : decode schema, tables : Advanced.decodeCatalogJson schema with
  | some snap,.ok [] =>
    match context : site? snap q with
    | none => none
    | some site =>
      match app : application snap site.term with
      | none => none
      | some call =>
        if shape : site.query site.term false = q then
          let r ← invoke? snap .empty site call
          return ⟨snap,supplied,tables,site,context,shape,call,app,r.types,r.checked,
            r.effects,r.collations,r.decision,r.binding⟩
        none
  | _,_ => none

end SQLean.VisibleScalar
