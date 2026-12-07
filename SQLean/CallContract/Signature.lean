import SQLean.SelectContract.Spec

namespace SQLean.RoutineContract
open Advanced

/-- The built-in routine profile resolves an unqualified refcursor declaration
against pg_catalog. Explicit user-schema type names keep their identity. -/
private def builtinRoutineName : TypeName → TypeName
  | .named none "refcursor" => .named (some "pg_catalog") "refcursor"
  | .named none "bpchar" => .named (some "pg_catalog") "bpchar"
  | .named none n => if ["int4range","int8range","numrange","tsrange","tstzrange","daterange"].contains n then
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

/-- Only known exact signatures win in an overloaded set. A sole candidate
also accepts implicit casts, untyped NULL, and string inputs to string types.
Other literal input functions and non-exact overload rankings remain open. -/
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

inductive Binding (reg : Registry) (cmd : ProcedureCall) (inputs : List ScalarInput) : Routine → Prop where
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
