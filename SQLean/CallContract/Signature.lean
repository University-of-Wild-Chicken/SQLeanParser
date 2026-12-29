import SQLean.SelectContract.Spec

namespace SQLean.RoutineContract
open Advanced

/-- The built-in routine profile resolves an unqualified refcursor declaration
against pg_catalog. Explicit user-schema type names keep their identity. -/
private def builtinRoutineName : TypeName → TypeName
  | .named none "refcursor" => .named (some "pg_catalog") "refcursor"
  | .named none "bpchar" => .named (some "pg_catalog") "bpchar"
  | .named none n =>
    if SelectContract.stockRanges.any (fun (r,m) => r.name == n || m.name == n) then
      .named (some "pg_catalog") n else .named none n
  | .array t => .array (builtinRoutineName t)
  | other => other

def storageType (t : DataType) : DataType := {t with name := builtinRoutineName t.name}

/-- pg_proc stores the unmodified type OID. The typnames pg_catalog.bpchar
and pg_catalog.bit express no typmod, including inside an array. -/
def storedOidType : SelectContract.ScalarType → DataType
  | .char _ => ⟨.named (some "pg_catalog") "bpchar",[]⟩
  | .bit _ => ⟨.named (some "pg_catalog") "bit",[]⟩
  | .array element => ⟨.array (storedOidType element).name,[]⟩
  | other => other.unmodified.dataType

def routineType (t : DataType) := SelectContract.concreteType (storageType t)

def inputArgs (r : Routine) := r.arguments.filter (fun a => a.mode != .output)

def inputOnly (a : RoutineArgument) : Bool := a.mode == .input || a.mode == .variadic

/-- Function OUT parameters may follow a default. Procedure OUT parameters
occupy CALL argument positions and cannot follow the first default. -/
def defaultOrder (r : Routine) : Bool := Id.run do
  let indices := r.defaults.map Prod.fst
  unless indices.Nodup && indices.all (· < r.arguments.length) do return false
  let mut started := false
  for (a,i) in r.arguments.zipIdx do
    if indices.contains i then
      if a.mode == .output then return false
      started := true
    else if started && (a.mode != .output || r.result == .procedure) then return false
  return true

inductive VariadicError where | order | nonArray | unsupported
  deriving BEq

/-- pg_proc.provariadic stores the element OID. The ordinary input
identity and the parameter bound inside the body use the array OID. -/
def variadicElement (r : Routine) : Except VariadicError (Option SelectContract.ScalarType) := do
  match r.arguments.dropWhile (·.mode != .variadic) with
  | [] => return none
  | a :: after =>
    if !(after.all fun x => x.mode == .output) || (r.result == .procedure && !after.isEmpty) then throw .order
    match routineType a.type with
    | some (.array t) => return some t.unmodified
    | some _ => throw .nonArray
    | none => throw .unsupported

def allArgs (r : Routine) := r.arguments ++ match r.result with
  | .table cols => cols.map (fun (n,t) => (⟨some n, t, .output⟩ : RoutineArgument))
  | _ => []

end SQLean.RoutineContract

namespace SQLean.CallContract
open Advanced SelectContract

structure DropConditions where
  mayDropAll : Bool
  noDependents : Bool
  deriving Repr, BEq, Inhabited

/-- Available namespaces, effective CREATE privileges, and replacement authority
at routine-definition time. The registry covers existing input signatures. -/
structure CreationContext where
  currentSchema : Option Name
  namespaces : List Name
  writableSchemas : List Name
  mayReplaceAll : Bool
  deriving Repr, BEq, Inhabited

structure Registry where
  searchPath : List Name
  definitions : List Routine
  dropConditions : Option DropConditions := none
  deriving Repr, BEq, Inhabited

def signature (r : Routine) : List ScalarType :=
  (RoutineContract.inputArgs r).filterMap (fun a => (RoutineContract.routineType a.type).map ScalarType.unmodified)

/-- CALL supplies actual expressions for OUT positions as well as input
positions. The persistent pg_proc identity continues to use input OIDs. -/
def callSignature (r : Routine) : List ScalarType :=
  (RoutineContract.allArgs r).filterMap (fun a => (RoutineContract.routineType a.type).map ScalarType.unmodified)

/-- Search-path precedence hides an identical signature. Differently typed
overloads remain candidates even when declared in a later schema. -/
def visibleBy (key : Routine → List ScalarType) (reg : Registry) (schema : Option Name) (name : Name) (arity : Nat) : List Routine :=
  let matching := reg.definitions.filter (fun r => r.name == name && (key r).length == arity)
  let path := schema.map List.singleton |>.getD reg.searchPath
  matching.filter fun r =>
    (path.find? fun s => matching.any (fun other => other.schema == some s && key other == key r)).any
      (fun firstSchema => r.schema == some firstSchema)

abbrev visible := visibleBy signature

def candidates (reg : Registry) (cmd : ProcedureCall) := visibleBy callSignature reg cmd.schema cmd.name cmd.arguments.length

def exact (args : List ScalarInput) (r : Routine) : Bool :=
  args.map (fun a => a.base.map ScalarType.unmodified) == (callSignature r).map some

/-- These conversions apply without running a target input function.
Unknown strings for other target types are checked after overload selection. -/
def coerces : ScalarInput → ScalarType → Bool
  | .known t, target => implicitCast t.base target
  | .unknown true, _ => true
  | .unknown false, target => target.isString

def accepts (args : List ScalarInput) (r : Routine) : Bool :=
  args.length == (callSignature r).length && (args.zip (callSignature r)).all (fun (a,t) => coerces a t)

def visibleNamed (reg : Registry) (cmd : ProcedureCall) : List Routine :=
  let path := cmd.schema.map List.singleton |>.getD reg.searchPath
  reg.definitions.filter (fun r => r.name == cmd.name && r.schema.any path.contains)

/-- The native parser accepts positional and named expressions in any source order.
Parse analysis checks that all named arguments form a suffix and each name occurs once. -/
def namesInOrder (cmd : ProcedureCall) : Bool :=
  let names := cmd.namedArguments
  let start := cmd.arguments.length - names.length
  names.length ≤ cmd.arguments.length &&
    names.zipIdx.all (fun ((pos,_,_),i) => pos == start + i) && (names.map (·.2.1)).Nodup

/-- Map each supplied expression to its declared argument position, including OUT
placeholders. Every omitted position must have a default in the routine declaration. -/
def namedPositions? (r : Routine) (cmd : ProcedureCall) : Option (List Nat) := do
  let formals := RoutineContract.allArgs r
  let positions ← (List.range cmd.arguments.length).mapM fun i =>
    match cmd.namedArguments.lookup i with
    | none => if i < formals.length then some i else none
    | some (n,_) => formals.findIdx? (·.name == some n)
  guard (positions.Nodup && (List.range formals.length).all (fun i => positions.contains i || (r.defaults.lookup i).isSome))
  return positions

def namedCoercions (r : Routine) (positions : List Nat) (inputs : List ScalarInput) : Bool :=
  inputs.length == positions.length && (inputs.zip positions).all fun (a,i) => ((callSignature r)[i]?).any (coerces a)

def ordinaryCall (cmd : ProcedureCall) : Bool :=
  cmd.orderBy.isEmpty && (cmd.modifier == .ordinary || cmd.modifier == .all)

def fixedCall (reg : Registry) (cmd : ProcedureCall) : Bool :=
  cmd.namedArguments.isEmpty && !cmd.variadic && !(visibleNamed reg cmd).any (fun r => !r.defaults.isEmpty || r.arguments.any (·.mode == .variadic))

/-- Positional CALL to the only visible routine with this name. The packed
case uses its declared array; normal notation requires at least one element. -/
def variadicCall (r : Routine) (cmd : ProcedureCall) (args : List ScalarInput) : Bool := Id.run do
  if !cmd.namedArguments.isEmpty then return false
  let .ok (some elem) := RoutineContract.variadicElement r | return false
  if r.result != .procedure || !(r.arguments.all RoutineContract.inputOnly) then return false
  if cmd.variadic then return accepts args r
  let fixed := (signature r).dropLast
  if args.length ≤ fixed.length then return false
  return ((args.take fixed.length).zip fixed).all (fun (a,t) => coerces a t) &&
    (args.drop fixed.length).all (coerces · elem)

/-- Default expansion is unambiguous for a sole visible procedure. Every
omitted position must have a checked default in its declaration. -/
def defaultCall (r : Routine) (cmd : ProcedureCall) (args : List ScalarInput) : Bool := Id.run do
  if !cmd.namedArguments.isEmpty || cmd.variadic || r.defaults.isEmpty || r.arguments.any (·.mode == .variadic) then return false
  let types := callSignature r
  if args.length > types.length then return false
  return (args.zip types).all (fun (v,t) => coerces v t) &&
    ((List.range types.length).drop args.length).all (fun i => (r.defaults.lookup i).isSome)

/-- A CALL candidate has pg_proc input identity and a possibly different
list of effective types at the written operand positions. -/
structure Offered where
  routine : Routine
  types : List ScalarType
  expanded : Bool

private def stockAtom : ScalarType → Bool
  | .smallInt | .int32 | .int64 | .numeric _ | .real | .doublePrecision
  | .text | .varchar _ | .bool => true
  | _ => false

private def stockType (t : ScalarType) : Bool :=
  match t.unmodified with
  | .array a => stockAtom a
  | a => stockAtom a

private def canRank (r : Routine) : Bool :=
  r.arguments.all RoutineContract.inputOnly &&
  (r.defaults.isEmpty || !r.arguments.any (·.mode == .variadic)) &&
  r.typeColumns.isEmpty && r.writtenTypes.isEmpty && (signature r).length == r.arguments.length &&
  (signature r).all stockType && (RoutineContract.variadicElement r).isOk

private def offer (cmd : ProcedureCall) (r : Routine) : Option Offered := do
  let types := signature r
  let .ok var := RoutineContract.variadicElement r | none
  if let some elem := var then
    if !cmd.variadic then
      -- A named call cannot address unnamed expanded elements.
      guard cmd.namedArguments.isEmpty
      let fixed := types.dropLast
      guard (cmd.arguments.length > fixed.length)
      return ⟨r, fixed ++ List.replicate (cmd.arguments.length - fixed.length) elem, true⟩
  let positions ← namedPositions? r cmd
  let offered ← positions.mapM (fun i => types[i]?)
  return ⟨r, offered, false⟩

/-- Earlier namespaces take precedence on equal effective argument lists.
Within one namespace an explicit fixed signature hides one that expanded
a variadic array to that same list. -/
private def offers (reg : Registry) (cmd : ProcedureCall) : List Offered := Id.run do
  let path := cmd.schema.map List.singleton |>.getD reg.searchPath
  let named := (visibleNamed reg cmd).filterMap (offer cmd)
  return named.filter fun o =>
    let same := named.filter (·.types == o.types)
    let first := path.find? (fun ns => same.any (·.routine.schema == some ns))
    o.routine.schema == first &&
      (!o.expanded || !(same.any (fun c => c.routine.schema == first && !c.expanded)))

/-- Keep the largest count of matches at known positions. The second
pass may count a preferred target in the same type category. -/
private def strongest (args : List ScalarInput) (choices : List Offered)
    (preferred : Bool) : List Offered :=
  let score := fun (c : Offered) => ((args.zip c.types).filter fun (a,t) =>
    a.base.any fun b => b.unmodified == t ||
      (preferred && typeCategory b == typeCategory t && preferredType t)).length
  let best := (choices.map score).foldl max 0
  choices.filter (score · == best)

/-- Resolve all unknown positions against the same remaining candidates.
A category conflict, or an empty intersection of slot preferences, leaves
the whole set for PostgreSQL's common-known-type tie breaker. -/
private def narrowUnknown (args : List ScalarInput) (choices : List Offered) : List Offered :=
  let fits := fun (i : Nat) (t : ScalarType) =>
    let slot := choices.filterMap (fun o => o.types[i]?)
    let category := typeCategory t
    let compatible := if slot.any ScalarType.isString then t.isString
      else slot.all (fun s => typeCategory s == category)
    compatible && (preferredType t || !(slot.any (fun s => typeCategory s == category && preferredType s)))
  let retained := choices.filter fun c => (args.zip c.types).zipIdx.all fun ((a,t),i) =>
    a.base.isSome || fits i t
  if retained.isEmpty then choices else retained

private def choose (args : List ScalarInput) (choices : List Offered) : Option Offered := do
  let best := strongest args (strongest args choices false) true
  let filtered := narrowUnknown args best
  if let [winner] := filtered then return winner
  let known := args.filterMap (fun a => a.base.map ScalarType.unmodified)
  let first :: rest := known | none
  guard (known.length < args.length && rest.all (· == first))
  let [winner] := filtered.filter (fun c => c.types.all (implicitCast first)) | none
  return winner

inductive Ranking where
  | selected (r : Routine)
  | absent
  | ambiguous
  | badInput (code : String)
  | outside

/-- Input-only procedure lookup in the stock cast matrix. Conversion to
a selected target must still admit each operand. In particular unknown
non-NULL strings cannot skip the target's literal input check. -/
private def rankWhen (kind : Routine → Bool) (expression : Bool)
    (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput) : Ranking := Id.run do
  let named := visibleNamed reg cmd
  unless namesInOrder cmd && ordinaryCall cmd && inputs.length == cmd.arguments.length &&
      !named.isEmpty && named.all (fun r => kind r && canRank r) && inputs.all (fun i => i.base.all stockType) do return .outside
  let eligible := (offers reg cmd).filter fun o =>
    (inputs.zip o.types).all fun (arg,t) => acceptsInput arg t
  if eligible.isEmpty then return .absent
  let some winner := choose inputs eligible | return .ambiguous
  -- parse_func.c checks the position of a named VARIADIC argument
  -- after selecting the best signature, before coercing its inputs.
  if cmd.variadic && !cmd.namedArguments.isEmpty then
    let some slots := namedPositions? winner.routine cmd | return .outside
    if slots.getLast? != some (inputs.length - 1) then return .absent
  -- In a function expression PostgreSQL checks the selected object's
  -- kind before calling input routines for any unknown literals.
  if expression && winner.routine.result == .procedure then return .selected winner.routine
  for ((arg,t),expr) in (inputs.zip winner.types).zip cmd.arguments do
    unless coerces arg t do
      let .unknown false := arg | return .outside
      let .literal (.text text) := expr | return .outside
      match LiteralInput.classify t text with
      | .accepted => pure ()
      | .refused state => return .badInput state
      | .outside => return .outside
  return .selected winner.routine

/-- A same-named scalar overload whose parameter list excludes a
supplied named slot cannot compete with the procedure. Restrict this
elimination to fixed input-only signatures with a known argument map. -/
def rank (reg : Registry) (cmd : ProcedureCall) :=
  rankWhen (fun r => r.result == .procedure ||
    (!cmd.namedArguments.isEmpty && !cmd.variadic && r.defaults.isEmpty &&
      r.arguments.all (·.mode == .input) && (namedPositions? r cmd).isNone)) false reg cmd

/-- A scalar expression shares the ordinary overload search with CALL.
Restrict the entire candidate set before ranking, so a hidden procedure
or a function with output parameters cannot be silently dropped. -/
def rankScalar := rankWhen (fun r => (r.result matches .scalar _) && r.arguments.all (·.mode == .input)) false

/-- Function expressions may select procedures. With only IN parameters
the effective argument lists of both kinds are computed in the same way,
including omission of trailing parameters with defaults. -/
def rankApplication := rankWhen (fun r =>
  (r.result matches .scalar _ | .voidFunction | .procedure) && r.arguments.all (·.mode == .input)) true

theorem rankedUnique {reg cmd inputs r other}
    (a : rank reg cmd inputs = .selected r) (b : rank reg cmd inputs = .selected other) : r = other :=
  Ranking.selected.inj (a.symm.trans b)

inductive Binding (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput) : Routine → Prop where
  | ranked (selected : rank reg cmd inputs = .selected r) : Binding reg cmd inputs r
  | named (present : cmd.namedArguments ≠ []) (ordering : namesInOrder cmd = true)
      (sole : visibleNamed reg cmd = [r]) (ordinary : cmd.variadic = false ∧ r.arguments.any (·.mode == .variadic) = false)
      (bound : namedPositions? r cmd = some positions) (coercions : namedCoercions r positions inputs = true) :
      Binding reg cmd inputs r
  | defaulted (sole : visibleNamed reg cmd = [r]) (binding : defaultCall r cmd inputs = true) : Binding reg cmd inputs r
  | variadic (sole : visibleNamed reg cmd = [r]) (binding : variadicCall r cmd inputs = true) : Binding reg cmd inputs r
  | exactMatch (fixed : fixedCall reg cmd = true) (identity : (candidates reg cmd).filter (exact inputs) = [r]) : Binding reg cmd inputs r
  | sole (fixed : fixedCall reg cmd = true) (only : candidates reg cmd = [r]) (coercions : accepts inputs r = true) : Binding reg cmd inputs r

structure Resolved (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput) (r : Routine) : Prop where
  binding : Binding reg cmd inputs r
  ordinary : ordinaryCall cmd = true

/-- CALL lookup may classify an absent signature only in the supplied complete, concrete inventory. -/
def Registry.concrete (reg : Registry) : Bool :=
  reg.searchPath.Nodup && reg.definitions.all (fun r => r.schema.isSome && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && RoutineContract.defaultOrder r &&
    (RoutineContract.allArgs r).all (fun a => (RoutineContract.routineType a.type).isSome)) &&
    (reg.definitions.map (fun r => (r.schema,r.name,signature r))).Nodup

/-- A function application and a CALL share ordinary overload search when all
visible candidates have only IN parameters. Function lookup excludes OUT positions
in pg_proc, so mixed candidate sets need their own resolver. -/
def expressionCall? (names : List Name) (args : List Advanced.Expr) : Option ProcedureCall := do
  match names with
  | [name] => return {schema := none,name,arguments := args}
  | [schema,name] => return {schema := some schema,name,arguments := args}
  | _ => none

def hasVisibleFunctionName (reg : Registry) (names : List Name) : Bool :=
  (expressionCall? names []).any fun call => !(visibleNamed reg call).isEmpty

def functionCall? (reg : Registry) (names : List Name) (args : List Advanced.Expr) : Option ProcedureCall := do
  let call ← expressionCall? names args
  let candidates := visibleNamed reg call
  guard (!candidates.isEmpty && args.length ≤ 100 && candidates.all fun r =>
    r.arguments.all (·.mode == .input) && r.defaults.isEmpty)
  return call

structure FunctionBinding (reg : Registry) (names : List Name) (args : List Advanced.Expr)
    (inputs : List ScalarInput) (r : Routine) : Prop where
  concrete : reg.concrete = true
  selected : ∃ call, functionCall? reg names args = some call ∧ Resolved reg call inputs r
  /-- Arguments with distinct explicit collations require collation reconciliation. -/
  ordinaryCollation : args.length ≤ 1 ∨ uniformDefaultExprs args = true

end SQLean.CallContract

/-! Errors in the argument expression precede lookup of the CALL target.
Top-level SQL, SQL routines and PL/pgSQL use different variable scopes.
Only traverse expressions whose first transformed operand is known. -/
namespace SQLean.CallContract
open Advanced SelectContract

/-- PostgreSQL disallows subqueries, aggregates and set-returning calls at a
CALL argument site. This operand fragment includes bound parameters. -/
def operand : Advanced.Expr → Bool
  | .null | .literal _ | .decimal _ | .parameter _ => true
  | .unary _ e | .cast e _ => operand e
  | .binary _ a b => operand a && operand b
  | .array es => es.attach.all (fun e =>
      have : sizeOf e.val < sizeOf es := List.sizeOf_lt_of_mem e.property
      operand e.val)
  | _ => false
termination_by e => sizeOf e
decreasing_by all_goals (simp_all <;> omega)

namespace ArgumentAnalysis

inductive Issue where
  | defaultValue | subquery | column | logicalType
  deriving BEq, DecidableEq

def Issue.diagnostic : Issue → Diagnostic
  | .defaultValue => ⟨"postgresql.42601","DEFAULT is not allowed in a CALL argument"⟩
  | .subquery => ⟨"postgresql.0A000","A CALL argument cannot contain a subquery"⟩
  | .column => ⟨"postgresql.42703","The CALL argument name has no visible binding"⟩
  | .logicalType => ⟨"postgresql.42804","A Boolean operand is required"⟩

/-- These literals transform without resolving a user-defined type,
operator or function. Their coercion to a formal type happens later. -/
def literal : Advanced.Expr → Bool
  | .null | .literal (.bool _) => true
  | .literal (.int n) => n ≤ 2147483647
  | .literal (.text s) => !s.contains (Char.ofNat 0)
  | _ => false

/-- SubLink checks placement before transforming either argument.
ANY(array) is a scalar-array operator, so its left input is processed first.
Type name lookup can precede transformation of an explicit cast input. -/
def first (unbound : Name → Bool) : Advanced.Expr → Option Issue
  | .setToDefault => some .defaultValue
  | .column none n none =>
    if !n.isEmpty && n.utf8ByteSize ≤ 63 && unbound n then some .column else none
  | .scalarQuery _ | .arrayQuery _ | .exists _ | .inQuery .. | .quantifiedQuery ..
  | .pgScalar (.quantifiedOperator _ _ true) [_,.scalarQuery _] => some .subquery
  | .between .setToDefault .. | .pgScalar (.symmetricBetween _) [.setToDefault,_,_] =>
    some .defaultValue
  | .binary op a b =>
    if op == .and || op == .or then
      match a with
      | .literal (.int n) => if n ≤ 2147483647 then some .logicalType else none
      | .literal (.bool _) | .null => first unbound b
      | _ => first unbound a
    else if literal a then first unbound b else first unbound a
  | .unary _ a | .isNull a _ | .collate a _ | .fieldSelect a _
  | .pattern a .. | .regex a .. | .concat a _ | .distinctFrom a .. | .inList a _
  | .quantifiedComparison _ _ a _ | .pgScalar (.booleanTest ..) [a]
  | .pgScalar (.document _) [a] | .pgScalar (.jsonTest ..) [a]
  | .pgScalar (.normalized ..) [a] | .pgScalar (.quantifiedOperator _ _ false) [a,_] =>
    first unbound a
  | _ => none

inductive Fails (unbound : Name → Bool) : List Advanced.Expr → Issue → Prop where
  | here (error : first unbound a = some issue) (excluded : operand a = false) :
      Fails unbound (a :: rest) issue
  | later (ok : literal a = true) (next : Fails unbound rest issue) :
      Fails unbound (a :: rest) issue

def check? (unbound : Name → Bool) :
    (args : List Advanced.Expr) → Option {why // Fails unbound args why}
  | [] => none
  | a :: rest => do
    if ok : literal a = true then
      let next ← check? unbound rest
      return ⟨_,.later ok next.property⟩
    match h : first unbound a with
    | some why =>
      if excluded : operand a = false then return ⟨why,.here h excluded⟩
      none
    | none => none

end ArgumentAnalysis
end SQLean.CallContract
