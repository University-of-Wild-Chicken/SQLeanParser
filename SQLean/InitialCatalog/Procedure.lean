import SQLean.InitialCatalog.RoutineLookup
import SQLean.SelectContract.CollationChecker

/-! Analysis of a standalone CALL in the initial catalog. Transform arguments
from left to right, then check arity and labels, then look up the target.
No argument is evaluated. -/
namespace SQLean.InitialCatalog.Procedure
open Advanced SelectContract

inductive ArgumentError where
  | defaultValue
  | subquery
  | column
  | range
  | literal (state : String)
  | typeName
  | aggregate
  | ambiguous
  | setReturning
  | boolean
  | noFunction

def ArgumentError.diagnostic : ArgumentError → Diagnostic
  | .defaultValue => ⟨"postgresql.42601", "DEFAULT is not allowed in a CALL argument"⟩
  | .subquery => ⟨"postgresql.0A000", "A CALL argument cannot contain a subquery"⟩
  | .column => ⟨"postgresql.42703", "CALL has no input columns"⟩
  | .range => ⟨"postgresql.42P01", "CALL has no input relations"⟩
  | .literal state => ⟨"postgresql." ++ state, "Invalid input to an explicit cast"⟩
  | .typeName => ⟨"postgresql.42704", "The cast target type does not exist"⟩
  | .aggregate => ⟨"postgresql.42803","Aggregate functions are not allowed in CALL arguments"⟩
  | .ambiguous => ⟨"postgresql.42725","No unique aggregate overload for an unknown input"⟩
  | .setReturning => ⟨"postgresql.0A000","Set-returning functions are not allowed in CALL arguments"⟩
  | .boolean => ⟨"postgresql.42804","A Boolean operator requires Boolean arguments"⟩
  | .noFunction => ⟨"postgresql.42883","No visible function matches the argument expression"⟩

/-- Only follow operands that must be transformed first. SubLink rejects
the entire construct in EXPR_KIND_CALL_ARGUMENT before inspecting the
test expression. The superficially similar ANY(array) has no SubLink.
BETWEEN rewrites its operands, so only handle a direct DEFAULT there. -/
def transformIssue : Nat → Advanced.Expr → Option ArgumentError
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .setToDefault => some .defaultValue
    | .scalarQuery _ | .arrayQuery _ | .exists _ | .inQuery .. | .quantifiedQuery ..
    | .pgScalar (.quantifiedOperator _ _ true) [_, .scalarQuery _] => some .subquery
    | .column none n none => if TableNamespace.idOK n then some .column else none
    | .column (some t) n s =>
      if (s.toList ++ [t,n]).all TableNamespace.idOK then some .range else none
    | .between .setToDefault .. | .pgScalar (.symmetricBetween _) [.setToDefault,_,_] =>
      some .defaultValue
    | .binary op a b =>
      match op, a with
      | .and, .literal (.bool _) | .or, .literal (.bool _) => transformIssue fuel b
      | .and, _ | .or, _ => transformIssue fuel a
      | _, .literal (.int n) => if n ≤ 2147483647 then transformIssue fuel b else none
      | _, _ => transformIssue fuel a
    | .isNull a _ | .unary _ a | .collate a _ | .fieldSelect a _
    | .pattern a .. | .regex a .. | .concat a _ | .distinctFrom a .. | .inList a _
    | .quantifiedComparison _ _ a _
    | .pgScalar (.booleanTest ..) [a] | .pgScalar (.document _) [a]
    | .pgScalar (.jsonTest ..) [a] | .pgScalar (.normalized ..) [a]
    | .pgScalar (.quantifiedOperator _ _ false) [a,_] => transformIssue fuel a
    | .cast a target => do
      -- Target lookup precedes even a rejected DEFAULT in the operand.
      guard target.modifiers.isEmpty
      if let .named none n := target.name then
        if TableNamespace.idOK n && !catalogNames.contains n && (concreteType target).isNone then
          return .typeName
      let some ty := concreteType target | none
      guard ([.smallInt, .int32, .int64, .bool, .text].contains ty)
      if let .literal (.text raw) := a then
        if let .refused state := LiteralInput.classify ty raw then return .literal state
      transformIssue fuel a
    | _ => none

private def unknownInput : Advanced.Expr → Bool
  | .null | .literal (.text _) => true
  | _ => false

/-- The complete single-input SUM/AVG stock overload sets only use
numeric and timespan categories. Both are represented and no string
candidate can break the tie at the sole unknown argument. -/
private def competingCategories (fn : AggregateFn) : Bool :=
  (fn == .sum || fn == .avg) &&
  (aggregateSignature fn .doublePrecision).isSome &&
  (aggregateSignature fn (.interval [])).isSome &&
  (aggregateSignature fn .text).isNone

/-- CALL has its own expression context. Establish overload selection
before rejecting an aggregate or a set-returning function. Boolean
coercion of the left operand precedes transformation of the right one.
A missing function is resolved within the argument, before CALL itself. -/
inductive Placement : Advanced.Expr → ArgumentError → Prop where
  | count : Placement .countAll .aggregate
  | aggregate (fits : n ≤ 2147483647) (resolved : aggregateSignature fn .int32 = some t) :
      Placement (.aggregate fn (.literal (.int n)) distinct) .aggregate
  | ambiguous (unknownArg : unknownInput arg = true) (conflict : competingCategories fn = true) :
      Placement (.aggregate fn arg distinct) .ambiguous
  | unnest (builtin : path = ["unnest"] ∨ path = ["pg_catalog","unnest"])
      (items : xs.all (fun e => match e with | .literal (.int n) => n ≤ 2147483647 | _ => false) = true)
      (typed : ExprValidCore NoSubqueries [] [] .empty (.array xs) (some ⟨.array .int32,nullable⟩) []) :
      Placement (.call path [.array xs]) .setReturning
  | boolean (op : BinOp) (logical : op = .and ∨ op = .or) (fits : n ≤ 2147483647) :
      Placement (.binary op (.literal (.int n)) right) .boolean
  | missing (lookup : QueryLookup.callFailure path [] false = some (.noRoutine name)) :
      Placement (.call path []) .noFunction

private def placement? : (arg : Advanced.Expr) → Option {why // Placement arg why}
  | .countAll => some ⟨.aggregate,.count⟩
  | .aggregate fn (.literal (.int n)) _ => do
    if fits : n ≤ 2147483647 then
      match h : aggregateSignature fn .int32 with
      | some _ => return ⟨.aggregate,.aggregate fits h⟩
      | none => none
    none
  | .aggregate fn arg _ => do
    if unknownArg : unknownInput arg then
      if conflict : competingCategories fn then return ⟨.ambiguous,.ambiguous unknownArg conflict⟩
    none
  | .call path [.array xs] => do
    if builtin : path = ["unnest"] ∨ path = ["pg_catalog","unnest"] then
      if items : xs.all (fun e => match e with | .literal (.int n) => n ≤ 2147483647 | _ => false) then
        let cert ← (checkCompleteExpr 1024 .basicV37 [] .empty (.array xs)).toOption
        match ty : cert.type, uses : cert.uses with
        | some ⟨.array .int32,_⟩, [] =>
          return ⟨.setReturning,.unnest builtin items (by rw [← ty,← uses]; exact cert.valid)⟩
        | _,_ => none
    none
  | .binary op (.literal (.int n)) _ => do
    if logical : op = .and ∨ op = .or then
      if fits : n ≤ 2147483647 then return ⟨.boolean,.boolean op logical fits⟩
    none
  | .call path [] => do
    match h : QueryLookup.callFailure path [] false with
    | some (.noRoutine _) => return ⟨.noFunction,.missing h⟩
    | _ => none
  | _ => none

/-- A later failure can only be used after deriving both type and
collation of each preceding expression in the empty CALL namespace.
No subquery judgment or invocation parameters are available here. -/
inductive Arguments : List Advanced.Expr → Option ArgumentError → Prop where
  | nil : Arguments [] none
  | placement (h : Placement arg why) : Arguments (arg :: rest) (some why)
  | error (h : transformIssue 1024 arg = some why) : Arguments (arg :: rest) (some why)
  | next (ok : transformIssue 1024 arg = none)
      (valid : ExprValidCore NoSubqueries [] [] .empty arg ty uses)
      (collation : ExprCollationValidCore NoSubqueries .basicV37 [] [] .empty arg ty coll)
      (tail : Arguments rest why) : Arguments (arg :: rest) why

def arguments : (xs : List Advanced.Expr) → Option {why // Arguments xs why}
  | [] => some ⟨none, .nil⟩
  | arg :: rest => do
    if let some ⟨why,h⟩ := placement? arg then return ⟨some why,.placement h⟩
    match h : transformIssue 1024 arg with
    | some why => return ⟨some why, .error h⟩
    | none =>
      let .ok cert := checkCompleteExpr 1024 .basicV37 [] .empty arg | none
      let ⟨why,tail⟩ ← arguments rest
      return ⟨why, .next h cert.valid cert.collationValid tail⟩

private def labels (cmd : ProcedureCall) : Bool :=
  cmd.namedArguments.map Prod.fst ==
    (List.range cmd.arguments.length).drop (cmd.arguments.length - cmd.namedArguments.length) &&
  (cmd.namedArguments.map (·.2.1)).eraseDups.length == cmd.namedArguments.length

private def wrongKind (cmd : ProcedureCall) : Bool :=
  cmd.namedArguments.isEmpty && !cmd.variadic && match cmd.name, cmd.arguments with
    | "random", [] | "version", [] | "now", [] | "count", [] => true
    -- A type-like call can resolve to an ordinary coercion. CALL rejects that kind.
    | "int4", [.literal (.int n)] => cmd.modifier == .ordinary && cmd.orderBy.isEmpty && n ≤ 2147483647
    | "count", [.literal (.int n)] | "sum", [.literal (.int n)] => n ≤ 2147483647
    | _,_ => false

/-- A star supplies zero actual arguments. Aggregate decoration on a CALL
does not introduce extra procedure operands. A missing routine is resolved
before any aggregate ORDER BY clause could be considered. -/
private def lookupIssue (cmd : ProcedureCall) : Option String := do
  guard (cmd.modifier != .star || (cmd.arguments.isEmpty && !cmd.variadic && cmd.orderBy.isEmpty))
  if cmd.arguments.length > 100 then return "54023"
  guard (cmd.namedArguments.length ≤ cmd.arguments.length &&
    cmd.namedArguments.all (fun p => p.1 < cmd.arguments.length && TableNamespace.idOK p.2.1))
  let positions := cmd.namedArguments.map Prod.fst
  guard (positions == positions.eraseDups.mergeSort)
  if !labels cmd then return "42601"
  match RoutineLookup.namespaceOf (cmd.schema.toList ++ [cmd.name]) with
  | .error (.sql code) => return code
  | .error .outside => none
  | .ok (ns,n) =>
    if ns == some "public" then return "42883"
    if wrongKind cmd then return "42809"
    -- Type-name calls can resolve through PostgreSQL's coercion syntax.
    guard (!routineNames.contains n && !catalogNames.contains n)
    return "42883"

/-- Extended Parse with no specified parameter OIDs infers the first
parameter from its explicit integer cast. A simple-query request with
no parameter slots has a different analysis context. -/
private def castInput := Advanced.Expr.cast (.parameter (.numbered 1)) ⟨.int,[]⟩
private def inferred : SelectContract.ParameterEnv := [⟨1,⟨.int,[]⟩,true⟩]

inductive Rejection (cmd : ProcedureCall) where
  | inferredParameter (shape : cmd.arguments = [castInput])
      (typed : ExprValidCore NoSubqueries inferred [] .empty castInput (some ⟨.int32,true⟩) [.numbered 1])
      (absent : lookupIssue cmd = some "42883")

  | argument (h : Arguments cmd.arguments (some why))
  | missing (typed : Arguments cmd.arguments none) (h : lookupIssue cmd = some "42883")
  | namespaceMissing (typed : Arguments cmd.arguments none) (h : lookupIssue cmd = some "3F000")
  | function (typed : Arguments cmd.arguments none) (h : lookupIssue cmd = some "42809")
  | arity (typed : Arguments cmd.arguments none) (h : lookupIssue cmd = some "54023")
  | notation (typed : Arguments cmd.arguments none) (h : lookupIssue cmd = some "42601")

def refute? (cmd : ProcedureCall) : Option (Diagnostic × Rejection cmd) := do
  if cmd.modifier == .ordinary && !cmd.variadic && cmd.orderBy.isEmpty && cmd.namedArguments.isEmpty then
    match shape : cmd.arguments with
    | [.cast (.parameter (.numbered 1)) ⟨.int,[]⟩] =>
      let cert ← (checkCompleteExpr 1024 .basicV37 inferred .empty castInput).toOption
      if ty : cert.type = some ⟨.int32,true⟩ then
        if used : cert.uses = [.numbered 1] then
          if absent : lookupIssue cmd = some "42883" then
            return (⟨"postgresql.42883","No visible procedure matches the inferred integer argument"⟩,
              .inferredParameter shape (by rw [← ty,← used]; exact cert.valid) absent)
    | _ => pure ()
  match ← arguments cmd.arguments with
  | ⟨some why,h⟩ => return (why.diagnostic, .argument h)
  | ⟨none,typed⟩ =>
    match eq : lookupIssue cmd with
    | some "42883" => return (⟨"postgresql.42883", "No visible procedure matches this call"⟩, .missing typed eq)
    | some "3F000" => return (⟨"postgresql.3F000", "The procedure schema does not exist"⟩, .namespaceMissing typed eq)
    | some "42809" => return (⟨"postgresql.42809", "CALL requires a procedure"⟩, .function typed eq)
    | some "54023" => return (⟨"postgresql.54023", "CALL accepts at most 100 arguments"⟩, .arity typed eq)
    | some "42601" => return (⟨"postgresql.42601", "Invalid named argument order or duplicate label"⟩, .notation typed eq)
    | _ => none

/-- The SQLSTATE projection keeps the original lookup interface while
ensuring the result is backed by a complete argument-prefix derivation. -/
def issue (cmd : ProcedureCall) : Option String :=
  (refute? cmd).map fun (d,_) => (d.code.drop "postgresql.".length).toString

end SQLean.InitialCatalog.Procedure
