import SQLean.WindowContract.Spec
import SQLean.CursorContract.Spec
import SQLean.WithContract.Spec
import SQLean.MutationTreeContract.Spec
import SQLean.UtilityRules
import SQLean.PLpgSQL.Spec
import SQLean.RoutineContract.Polymorphic

namespace SQLean.RoutineContract
open Advanced SelectContract

def profileName := "sqlean-pg16-routine-body-v0.1"

def outputArgs (r : Routine) := (allArgs r).filter (fun a => !inputOnly a)

def outputColumns? (r : Routine) : Option (List OutputColumn) :=
  let outs := outputArgs r
  outs.zipIdx.mapM fun (a,i) => do
    let ty ← routineType a.type
    let label := if outs.length == 1 && r.result != .procedure then r.name else "column" ++ toString (i+1)
    return ⟨a.name.getD label,⟨ty.unmodified,true⟩,ty.defaultCollation⟩

def outputType (r : Routine) : DataType :=
  match outputArgs r with
  | [a] => a.type
  | _ => ⟨.named (some "pg_catalog") "record", []⟩

def effectiveResult (r : Routine) : RoutineResult :=
  match r.result with
  | .inferredOutput => .scalar (outputType r)
  | .table _ => .setOf (outputType r)
  | x => x

def agreesWithOutputs (r : Routine) : Bool :=
  let outs := outputArgs r
  match r.result with
  | .procedure => true
  | .inferredOutput => !outs.isEmpty
  | .table cols => !cols.isEmpty && r.arguments.all inputOnly
  | .voidFunction => outs.isEmpty
  | .setOf t | .scalar t =>
    if outs.isEmpty then true else
    if outs.length == 1 then (routineType t).any (fun x => (routineType (outputType r)).any (fun y => x.unmodified == y.unmodified))
    else t.modifiers.isEmpty && match t.name with
      | .named schema "record" => schema.isNone || schema == some "pg_catalog"
      | _ => false

/-- The catalog stores the polymorphic signature. Its composite element OID
and descriptor are supplied at invocation. SQL-language bodies use a separate
parameter environment and are outside this PL-only form. -/
def arrayPolymorphic (r : Routine) : Bool :=
  r.defaults.isEmpty && r.result == .voidFunction && (r.body matches .plpgsql _) && match r.arguments with
    | [⟨none,⟨.named schema "anyarray",[]⟩,.input⟩] => schema.isNone || schema == some "pg_catalog"
    | _ => false

def parameters (r : Routine) : SelectContract.ParameterEnv :=
  if arrayPolymorphic r then [] else (inputArgs r).zipIdx.map fun (arg, i) => ⟨i + 1, storageType arg.type, true⟩

def namedScope (r : Routine) : SelectContract.Scope :=
  let columns := (inputArgs r).filterMap fun arg => do
    let name ← arg.name
    let type ← routineType arg.type
    pure ({name, type := ⟨type, true⟩} : OutputColumn)
  .ofOutput r.name columns

def exactIdentifier (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize ≤ 63

/-- Procedure signatures store type OIDs, discarding typmods. Bare CHAR has
an implicit width and interval field masks carry precision information. -/
private def modifierFreeName : Advanced.TypeName → Bool
  | .bit | .char | .intervalRange _ => false
  | .array element | .declaredArray element .. => modifierFreeName element
  | _ => true

def signatureType (t : Advanced.DataType) : Bool :=
  t.modifiers.isEmpty && modifierFreeName t.name && (routineType t).isSome

def signatureNamesValid (r : Routine) : Bool :=
  ((outputArgs r).filterMap RoutineArgument.name).Nodup &&
  ((inputArgs r).filterMap RoutineArgument.name).Nodup &&
  (!(r.body matches .plpgsql _) || ((allArgs r).filterMap RoutineArgument.name).Nodup)

inductive Volatility where
  | immutable | stable | volatile
  deriving BEq, DecidableEq, Repr

def Volatility.keyword : Volatility → String
  | .immutable => "immutable" | .stable => "stable" | .volatile => "volatile"

structure FunctionBehavior where
  volatility : Volatility := .volatile
  strict : Bool := false
  securityDefiner : Bool := false
  parallelSafety : Name := "unsafe"
  cost : Nat := 100
  rows : Nat := 0
  deriving BEq, DecidableEq, Repr

inductive PropertyError where
  | duplicate | procedure | invalidEstimate | invalidParallel | unsupported
  deriving BEq, Repr

/-- CREATE and CREATE OR REPLACE both start with the PostgreSQL defaults.
The presence flags distinguish an explicit default from an omitted option. -/
def functionBehavior (r : Routine) : Except PropertyError FunctionBehavior := do
  let isSet := effectiveResult r matches .setOf _ | .table _
  let mut result : FunctionBehavior := {rows := if isSet then 1000 else 0}
  let mut seen : List String := []
  for property in r.properties do
    let key := match property with
      | .volatility _ => "volatility" | .strict _ => "strict" | .security _ => "security"
      | .leakproof _ => "leakproof" | .parallelSafety _ => "parallel" | .cost _ => "cost"
      | .rows _ => "rows" | .support _ => "support" | .config _ => "config"
    if r.result == .procedure && key != "security" && key != "config" then throw .procedure
    if key != "config" && seen.contains key then throw .duplicate
    seen := key :: seen
    match property with
    | .volatility level =>
      let resolved ← match level with
        | "immutable" => pure Volatility.immutable | "stable" => pure .stable | "volatile" => pure .volatile
        | _ => throw .unsupported
      result := {result with volatility := resolved}
    | .strict enabled => result := {result with strict := enabled}
    | .security definer => result := {result with securityDefiner := definer}
    | .parallelSafety level =>
      unless ["unsafe","restricted","safe"].contains level do throw .invalidParallel
      result := {result with parallelSafety := level}
    | .leakproof false => pure ()
    | .cost literal | .rows literal =>
      let some v := (literal.dropPrefix "+").toString.toInt? | throw .unsupported
      if v ≤ 0 then throw .invalidEstimate
      if v > 16777216 then throw .unsupported
      if key == "cost" then result := {result with cost := v.toNat}
      else if !isSet then throw .invalidEstimate
      else result := {result with rows := v.toNat}
    | .support _ | .config _ | .leakproof true => throw .unsupported
  return result

inductive NullInputAction where
  | enterBody | returnNull | returnEmptySet
  deriving BEq, DecidableEq, Repr

/-- Caller nullness is indexed by input arguments only, including INOUT. -/
def nullInputAction? (r : Routine) (nullInputs : List Bool) : Option NullInputAction := do
  guard (r.result != .procedure && nullInputs.length == (inputArgs r).length)
  let behavior ← (functionBehavior r).toOption
  if behavior.strict && nullInputs.contains true then
    return if effectiveResult r matches .setOf _ then .returnEmptySet else .returnNull
  return .enterBody

inductive VariadicActuals where
  | expanded (elementsNull : List Bool)
  | packed (arrayNull : Bool)

/-- A nonempty list of expanded arguments forms a non-NULL array, including
when every element is NULL. VARIADIC accepts an explicitly NULL array. -/
def variadicNullAction? (r : Routine) (fixedNulls : List Bool) (actuals : VariadicActuals) : Option NullInputAction := do
  let some _ ← (variadicElement r).toOption | none
  let last ← match actuals with
    | .expanded [] => none
    | .expanded (_ :: _) => some false
    | .packed isNull => some isNull
  nullInputAction? r (fixedNulls ++ [last])

/- A nested SELECT can acquire row locks even when the outer SELECT has no FOR
clause. Walk every expression, range item and CTE that belongs to the command.
Called routines have their own authorization and volatility contracts. -/
mutual
  private def readExpr (e : Advanced.Expr) : Bool :=
    match e with
    | .literal .. | .rowNumber .. | .null | .setToDefault | .contextValue .. | .decimal ..
    | .parameter .. | .column .. | .countAll => true
    | .binary _ a b | .concat a b | .distinctFrom a b _ | .pattern a b _ | .regex a b ..
    | .jsonAccess _ a b | .jsonExistence _ a b | .containment a b _ | .overlap a b
    | .quantifiedComparison _ _ a b | .nullIf a b | .filteredAggregate a b => readExpr a && readExpr b
    | .unary _ a | .aggregate _ a _ | .fieldSelect a _ | .isNull a _ | .extract _ a | .cast a _
    | .collate a _ => readExpr a
    | .pgScalar _ xs | .substring _ xs | .array xs | .row xs | .call _ xs | .coalesce xs
    | .greatest xs | .least xs => xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; readExpr x.val
    | .between a b c _ => readExpr a && readExpr b && readExpr c
    | .inList a xs => readExpr a && xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; readExpr x.val
    | .quantifiedQuery _ _ a q | .inQuery a q => readExpr a && readQuery q
    | .scalarQuery q | .arrayQuery q | .exists q => readQuery q
    | .namedCall _ args => args.attach.all fun x =>
        have := List.sizeOf_lt_of_mem x.property
        match _h : x.val with | .positional a | .named _ a _ => readExpr a
    | .subscript a xs => readExpr a && xs.attach.all fun x =>
        have := List.sizeOf_lt_of_mem x.property
        match _h : x.val with
        | .index i => readExpr i
        | .slice lo hi => (match _h : lo with | some i => readExpr i | none => true) &&
                          (match _h : hi with | some i => readExpr i | none => true)
    | .caseExpr subject branches otherwise =>
        (match _h : subject with | some y => readExpr y | none => true) &&
        (branches.attach.all fun (x : {z : Advanced.Expr × Advanced.Expr // z ∈ branches}) =>
          have := List.sizeOf_lt_of_mem x.property
          have : sizeOf x.val.1 < sizeOf x.val := by cases x.val; simp; omega
          have : sizeOf x.val.2 < sizeOf x.val := by cases x.val; simp; omega
          readExpr x.val.1 && readExpr x.val.2) &&
        (match _h : otherwise with | some y => readExpr y | none => true)
  termination_by sizeOf e
  decreasing_by all_goals (simp_all <;> omega)

  private def readFrom (f : Advanced.From) : Bool :=
    match f with
    | .table .. => true
    | .rangeFunction e .. => readExpr e
    | .functionTable _ es | .xmlTable _ es .. =>
        es.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
    | .decorated base _ es => readFrom base &&
        es.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
    | .derived q .. | .derivedAnonymous q .. => readQuery q
    | .join _ l r cond => readFrom l && readFrom r &&
        match cond with | .on e => readExpr e | _ => true
  termination_by sizeOf f
  decreasing_by all_goals (simp_all <;> omega)

  private def readSelect (s : Advanced.Select) : Bool :=
    match s with
    | ⟨items,source,predicate,groups,having,_,keys⟩ =>
      (items.attach.all fun x =>
        have := List.sizeOf_lt_of_mem x.property
        match _h : x.val with | .all .. => true | .expression e _ => readExpr e) &&
      (match _h : source with | some f => readFrom f | none => true) &&
      (match _h : predicate with | some e => readExpr e | none => true) &&
      (groups.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val) &&
      (match _h : having with | some e => readExpr e | none => true) &&
      (keys.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val)
  termination_by sizeOf s
  decreasing_by all_goals (simp_all <;> omega)

  private def readQuery (q : Advanced.Query) : Bool :=
    match q with
    | ⟨body,ctes,_,orders,limit,offset,_,_⟩ =>
      CursorContract.topRowLock? q == some false &&
      (ctes.attach.all fun c =>
        have := List.sizeOf_lt_of_mem c.property
        match _h : c.val with | ⟨_,child,_,_⟩ => readQuery child) &&
      (orders.attach.all fun o =>
        have := List.sizeOf_lt_of_mem o.property
        match _h : o.val with | ⟨e,_,_⟩ => readExpr e) &&
      (match _h : limit with | some e => readExpr e | none => true) &&
      (match _h : offset with | some e => readExpr e | none => true) &&
      match body with
      | .select s => readSelect s
      | .fetchWithTies child => readQuery child
      | .set _ _ l r => readQuery l && readQuery r
      | .namedWindows s _ es => readSelect s &&
          es.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
      | .values rows => rows.attach.all fun row =>
          have := List.sizeOf_lt_of_mem row.property
          row.val.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
  termination_by sizeOf q
  decreasing_by all_goals (simp_all <;> omega)
end

private def readDeclaration : PLDeclaration → Bool
  | .typeRef _ _ _ _ init _ => init.all readExpr
  | .specified _ _ _ _ _ init => init.all (fun | .inl e => readExpr e | .inr q => readQuery q)
  | .scalar d => d.initializer.all readExpr
  | .cursor _ _ q _ => readQuery q
  | _ => true

private def readProgram : PLProgram → Bool
  | .done => true
  | .configured _ b => readProgram b
  | .namedBlock _ ds b n | .declared ds b n => ds.all readDeclaration && readProgram b && readProgram n
  | .block b n => readProgram b && readProgram n
  | .branchQuery q y b n => readQuery q && readProgram y && readProgram b && readProgram n
  | .assignQuery _ _ q n => readQuery q && readProgram n
  | .branch e y b n => readExpr e && readProgram y && readProgram b && readProgram n
  | .loopStmt _ cond b n => cond.all readExpr && readProgram b && readProgram n
  | .forEachTargets _ _ _ e b n | .forEach _ _ _ e b n _ => readExpr e && readProgram b && readProgram n
  | .forRange _ _ _ a b step action n => readExpr a && readExpr b && step.all readExpr && readProgram action && readProgram n
  | .forRows _ _ (.statement (.query q)) b n | .forQuery _ _ q b n => readQuery q && readProgram b && readProgram n
  | .transfer _ _ cond n => cond.all readExpr && readProgram n
  | .rethrow n | .skip n | .returnVoid n | .returnNextOutputs n | .diagnosticFields _ _ n | .diagnostics _ _ n => readProgram n
  | .returnSource q n => readQuery q && readProgram n
  | .assign _ e n | .assignField _ _ e n | .returnValue e n | .returnNext e n | .perform e n => readExpr e && readProgram n
  | .assignSubscript _ _ indices e n => (PLpgSQL.boundExpressions indices).all readExpr && readExpr e && readProgram n
  | .assertion e msg n | .returnQuery e msg n => readExpr e && msg.all readExpr && readProgram n
  | .returnRows q n | .performRows q n | .intoRows q _ _ n => readQuery q && readProgram n
  | .selectInto vals _ _ pred n => vals.all readExpr && pred.all readExpr && readProgram n
  | .raiseMessage _ _ args n => args.all readExpr && readProgram n
  | .raiseStructured _ form opts n =>
    (match form with | .format _ args => args.all readExpr | _ => true) &&
      opts.all (fun opt => readExpr opt.2) && readProgram n
  | _ => false

/-- Nonvolatile functions execute in a read-only SPI context. A conservative
body predicate rules out modifying commands and locking queries; nested
function execution and the author's volatility promise are external. -/
def bodyAccessSupported (r : Routine) : Bool :=
  match functionBehavior r with
  | .error _ => false
  | .ok behavior => behavior.volatility == .volatile || match r.body with
    | .plpgsql p => readProgram p
    | .directReturn e => readExpr e
    | .atomic cmds e => e.all readExpr && cmds.all fun | .query q => readQuery q | _ => false
    | .quoted cmds => cmds.all fun | .query q => readQuery q | _ => false
    | .atomicCommands cmds e => e.all readExpr && cmds.all fun
        | .ordinary (.query q) => readQuery q | .intermediateReturn v => readExpr v | _ => false
    | .quotedCommands cmds => cmds.all fun | .ordinary (.query q) => readQuery q | _ => false

inductive SignatureError where
  | shape | missingTable | missingColumn | ambiguous | type | setArgument | anchorArity
  deriving Repr, BEq

private def resolvedType (catalog : Catalog) (t : DataType) : Option Name → Except SignatureError DataType
  | none => pure t
  | some col => do
    let ⟨.named schema table,[]⟩ := t | throw .shape
    let tab ← match catalog.filter (·.matchesReference table schema) with
      | [] => throw .missingTable | [x] => pure x | _ => throw .ambiguous
    let attr ← match tab.columns.filter (·.name == col) with
      | [] => throw .missingColumn | [x] => pure x | _ => throw .ambiguous
    let some ty := concreteType attr.type | throw .type
    let stored := storedOidType ty
    if routineType stored != some ty.unmodified then throw .type
    return stored

/-- PostgreSQL checks the written type modifier and stores the type OID.
All written array dimensions designate the same PostgreSQL array type. -/
private def resolveWritten (catalog : Catalog) (t : DataType) (column : Option Name)
    (spelling : Option RoutineTargetType) : Except SignatureError DataType := do
  let some spelling := spelling | return ← resolvedType catalog t column
  if column.isSome then throw .shape
  let (ty,set) ← match spelling with
    | .named n => do
      unless t == n.lookupType do throw .shape
      unless decide (DataTypeWellFormed t) do throw .type
      let some scalar := routineType t | throw .type
      let stored := storedOidType scalar
      unless routineType stored == some scalar.unmodified do throw .type
      pure (stored,n.setOf)
    | .columnType set names => do
      let ty ← match names with
        | [rel,col] => resolvedType catalog ⟨.named none rel,[]⟩ (some col)
        | [ns,rel,col] => resolvedType catalog ⟨.named (some ns) rel,[]⟩ (some col)
        | [_,_,_,_] => throw .type
        | _ => throw .anchorArity
      pure (ty,set)
    | .modified .. => throw .type
  if set then throw .setArgument
  return ty

/-- CREATE resolves a %TYPE reference once to the column's type OID.
Neither the attribute typmod nor its relation identity is stored in pg_proc. -/
def resolveSignature (catalog : Catalog) (r : Routine) : Except SignatureError Routine := do
  if r.typeColumns.isEmpty && r.writtenTypes.isEmpty then return r
  let positions := r.typeColumns.map Prod.fst ++ r.writtenTypes.map Prod.fst
  let legal : RoutineTypePosition → Bool := fun pos => match pos with
    | .argument i => i < r.arguments.length
    | .result => (r.result matches .setOf _ | .scalar _)
    | .tableColumn i => match r.result with | .table cs => i < cs.length | _ => false
  if !positions.Nodup || !positions.all legal then throw .shape
  let resolve := fun (pos : RoutineTypePosition) (t : DataType) =>
    resolveWritten catalog t (r.typeColumns.lookup pos) (r.writtenTypes.lookup pos)
  let args ← r.arguments.zipIdx.mapM fun (arg,i) => do
    return {arg with type := ← resolve (.argument i) arg.type}
  let result ← match r.result with
    | .scalar t => RoutineResult.scalar <$> resolve .result t
    | .setOf t => RoutineResult.setOf <$> resolve .result t
    | .table cols => do
      let out ← cols.zipIdx.mapM fun ((n,t),i) => do return (n,← resolve (.tableColumn i) t)
      pure (.table out)
    | other => pure other
  return {r with arguments := args, result, typeColumns := [], writtenTypes := []}

def defaultOperand : Advanced.Expr → Bool
  | .null | .literal _ | .decimal _ | .contextValue _ => true
  | .unary _ e | .cast e _ => defaultOperand e
  | .binary _ a b | .concat a b => defaultOperand a && defaultOperand b
  | .array es | .call _ es => es.attach.all (fun x =>
      have : sizeOf x.val < sizeOf es := List.sizeOf_lt_of_mem x.property
      defaultOperand x.val)
  | _ => false
termination_by e => sizeOf e
decreasing_by all_goals (simp_all <;> omega)

def defaultAssignable (e : Advanced.Expr) (t : ExprType) (target : ScalarType) : Bool :=
  AssignmentContract.assignable e t target || (t.any (·.base.numericRank.isSome) && target.numericRank.isSome) ||
    match e with
    | .literal (.text s) => (s.trimAscii.toString.toInt?).any (fun n => match target with
      | .smallInt => -32768 ≤ n && n ≤ 32767
      | .int32 => -2147483648 ≤ n && n ≤ 2147483647
      | .int64 => -9223372036854775808 ≤ n && n ≤ 9223372036854775807
      | _ => false)
    | _ => false

inductive DefaultsValid (p : Profile) (catalog : Catalog) (r : Routine) : List (Nat × Advanced.Expr) → Prop where
  | nil : DefaultsValid p catalog r []
  | cons (arg : r.arguments[i]? = some a) (allowed : defaultOperand e = true)
      (binding : routineType a.type = some target)
      (typed : ExprValidCore (QueryValid p catalog []) [] [] .empty e t [])
      (coll : ExprCollationValidCore (QueryValid p catalog []) p [] [] .empty e t derivation)
      (coercion : defaultAssignable e t target = true) (tail : DefaultsValid p catalog r remaining) :
      DefaultsValid p catalog r ((i,e) :: remaining)

def sqlVoidType (r : Routine) (t : DataType) : Bool :=
  !(r.body matches .plpgsql _) && t.modifiers.isEmpty &&
    (t.name == .named none "void" || t.name == .named (some "pg_catalog") "void")

private def headerSupportedWith (r : Routine) (rowInput : RoutineArgument → Bool) : Bool :=
  defaultOrder r && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && (variadicElement r).isOk && (functionBehavior r).isOk && exactIdentifier r.name && r.schema.all exactIdentifier && (inputArgs r).length ≤ 100 && agreesWithOutputs r &&
    ((allArgs r).filterMap RoutineArgument.name).all exactIdentifier &&
    signatureNamesValid r &&
    (arrayPolymorphic r || (allArgs r).all (fun arg => signatureType arg.type || rowInput arg)) &&
    match r.result with
    | .setOf type | .scalar type => signatureType type || (r.result == .setOf type && sqlVoidType r type) ||
        (((r.body matches .plpgsql _) || !(outputArgs r).isEmpty) && type.modifiers.isEmpty && (type.name matches .named ..))
    | _ => true

def headerSupported (r : Routine) : Bool := headerSupportedWith r (fun _ => false)

private def compositeInput? (catalog : Catalog) (caller : PLpgSQL.Caller) (arg : RoutineArgument) :
    Option (List OutputColumn) := do
  guard (arg.mode == .input)
  let ⟨.named schema name,[]⟩ := arg.type | none
  PLpgSQL.tableRow? (catalog ++ caller.compositeTypes) schema name

def headerSupportedAt (catalog : Catalog) (caller : PLpgSQL.Caller) (r : Routine) : Bool :=
  headerSupportedWith r fun arg => (r.body matches .plpgsql _) && (compositeInput? catalog caller arg).isSome

/-- Composite PL/pgSQL arguments have ordered field descriptors in the procedure context.
The scalar SQL environment retains the original positions of all other parameters. -/
def scalarParameters (r : Routine) : ParameterEnv :=
  if r.body matches .plpgsql _ then (parameters r).filter (fun b => (concreteType b.type).isSome)
  else parameters r

/-- SQL routine parameters are PostgreSQL numbered arguments. A bare '?'
template is not a routine argument declaration. -/
def nativeUses (uses : List Parameter) : Bool :=
  uses.all (fun p => match p with | .numbered n => n > 0 | .anonymous _ => false)

/-- A SQL-language argument is a fallback for a ColumnRef. The query's
columns and whole-row relation names have priority. The function qualifier
also exposes shadowed arguments. Colliding relation qualifiers require the
whole-row and composite-field lookup rules. -/
def argumentReadScope (r : Routine) (target : Scope) : Option Scope := do
  let arguments := namedScope r
  let relations := target.relations.filter (·.visible) |>.map (·.name)
  guard (!relations.contains r.name && !arguments.output.any (fun c => relations.contains c.name))
  return {
    relations := target.relations ++ arguments.relations
    output := target.output ++ arguments.output.filter (fun arg => !target.output.any (·.name == arg.name))}

/-- PostgreSQL expands a star against actual relations. A scalar target can
also refer to a function parameter that is absent from the query namespace. -/
def itemScope (readScope target : Scope) : Advanced.SelectItem → Scope
  | .all .. => target
  | .expression .. => readScope

inductive ArgumentItems (profile : Profile) (catalog : Catalog) (r : Routine) (readScope target : Scope) :
    List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | framed (checked : WindowContract.FramedValid profile catalog (parameters r) target readScope w es c uses)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ArgumentItems profile catalog r readScope target items output others) :
      ArgumentItems profile catalog r readScope target (.expression (.pgScalar (.windowed w) es) alias :: items)
        ({c with name := alias.getD c.name} :: output) (uses ++ others)
  | nil : ArgumentItems profile catalog r readScope target [] [] []
  | cons (head : ItemsValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (itemScope readScope target item) [item] cols uses)
      (tail : ArgumentItems profile catalog r readScope target rest output otherUses) :
      ArgumentItems profile catalog r readScope target (item :: rest) (cols ++ output) (uses ++ otherUses)

inductive MutationTail (profile : Profile) (catalog : Catalog) (r : Routine) (target : Scope)
    (predicate : Option Advanced.Expr) (items : List Advanced.SelectItem) : List OutputColumn → List Parameter → Prop where
  | checked (binding : argumentReadScope r target = some readScope)
      (guard : PredicateValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) [] readScope predicate condUses)
      (result : ArgumentItems profile catalog r readScope target items output uses) :
      MutationTail profile catalog r target predicate items output (condUses ++ uses)

/-- Named arguments form a scalar namespace in source-free target expressions.
Queries with their own FROM namespace use the independent query rules. -/
inductive CommandValid (profile : Profile) (catalog : Catalog) (r : Routine) :
    Advanced.WithBody → List OutputColumn → List Parameter → Prop where
  | query (valid : QueryValid profile catalog (parameters r) [] q output uses) :
      CommandValid profile catalog r (.query q) output uses
  | projectSet (valid : SetReturningContract.Valid profile catalog (parameters r) [] q output uses) :
      CommandValid profile catalog r (.query q) output uses
  | argumentSets (source : SourceValid profile catalog (parameters r) [] src target sourceUses)
      (bound : argumentReadScope r target = some readScope) (present : items.any SetReturningContract.direct = true)
      (projection : SetReturningContract.Items profile catalog (parameters r) [] readScope items output uses)
      (noStar : items.all (fun i => match i with | .all .. => false | _ => true) = true)
      (predicate : PredicateValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) [] readScope filterExpr filterUses) :
      CommandValid profile catalog r (.query ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩)
        output (uses ++ sourceUses ++ filterUses)
  | arguments (source : SourceValid profile catalog (parameters r) [] src target sourceUses)
      (bound : argumentReadScope r target = some readScope)
      (nonempty : items ≠ [])
      (projection : ArgumentItems profile catalog r readScope target items output uses)
      (predicate : PredicateValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) [] readScope filterExpr filterUses) :
      CommandValid profile catalog r (.query ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩)
        output (uses ++ sourceUses ++ filterUses)
  | namedInsert (header : i.headerAllowed = true) (plain : i.onConflict = none)
      (target : SourceValid profile catalog (parameters r) [] (some (.table i.table i.alias [] i.schema)) scope targetUses)
      (input : MutationContract.InsertInput profile catalog (parameters r) [] (namedScope r) scope.output i.columns i.source writeUses)
      (remaining : MutationTail profile catalog r scope none i.returning output resultUses) :
      CommandValid profile catalog r (.insert i) output (targetUses ++ writeUses ++ resultUses)
  | namedUpdate (single : u.fromSource = none)
      (target : SourceValid profile catalog (parameters r) [] (some (.table u.table u.alias [] u.schema)) scope targetUses)
      (binding : argumentReadScope r scope = some readScope) (nonempty : u.assignments ≠ [])
      (targets : MutationContract.namedTargets scope.output (u.assignments.map Advanced.Assignment.column) = some written)
      (writes : MutationContract.WriteRow profile catalog (parameters r) [] readScope (u.assignments.map Advanced.Assignment.value) written writeUses)
      (remaining : MutationTail profile catalog r scope u.whereClause u.returning output tailUses) :
      CommandValid profile catalog r (.update u) output (targetUses ++ writeUses ++ tailUses)
  | namedDelete (single : d.usingSource = none)
      (target : SourceValid profile catalog (parameters r) [] (some (.table d.table d.alias [] d.schema)) scope targetUses)
      (remaining : MutationTail profile catalog r scope d.whereClause d.returning output tailUses) :
      CommandValid profile catalog r (.delete d) output (targetUses ++ tailUses)
  | mutation (write : ¬ (cmd matches .query _))
      (positional : r.arguments.all (fun a => a.name.isNone) = true)
      (valid : WithContract.BodyValid profile catalog (parameters r) [] cmd output uses) :
      CommandValid profile catalog r cmd output uses

/-- SQL-language EXPLAIN examines its child at definition and can run it at
invocation. Its utility result cannot supply the SQL function's return row. -/
inductive ExplainedChild (p : Profile) (catalog : Catalog) (r : Routine) :
    ExplainChild → List Parameter → Prop where
  | written (noInputs : parameters r = []) (child : MutationTreeContract.Valid p catalog [] tree out) :
      ExplainedChild p catalog r (.mutationTree tree) []
  | writtenParameters (lowered : MutationTreeContract.ordinary tree = some command)
      (child : MutationTreeContract.Valid p catalog (parameters r) tree out)
      (slots : MutationContract.BodyValid p catalog (parameters r) command out uses) :
      ExplainedChild p catalog r (.mutationTree tree) uses
  | insert (child : CommandValid p catalog r (.insert i) out uses) : ExplainedChild p catalog r (.insert i) uses
  | update (child : CommandValid p catalog r (.update u) out uses) : ExplainedChild p catalog r (.update u) uses
  | delete (child : CommandValid p catalog r (.delete d) out uses) : ExplainedChild p catalog r (.delete d) uses
  | merge (child : MutationContract.BodyValid p catalog (parameters r) (.merge m) out uses) :
      ExplainedChild p catalog r (.merge m) uses
  | writableWith (child : WithContract.Valid p catalog (parameters r) w out uses) :
      ExplainedChild p catalog r (.withStatement w) uses
  | declare (child : CursorContract.DefinitionValid p catalog (parameters r) d out) :
      ExplainedChild p catalog r (.declare d) []
  | refresh (name : CursorContract.nameValid n && ns.all CursorContract.nameValid) :
      ExplainedChild p catalog r (.materialization (.refresh c ns n data)) []

/-- Every command is certified, even when its result is discarded. -/
inductive QueriesValid (profile : Profile) (catalog : Catalog) (r : Routine) :
    List Advanced.WithBody → Option (List OutputColumn) → Prop where
  | nil : QueriesValid profile catalog r [] none
  | cons (head : CommandValid profile catalog r q columns uses)
      (numbered : nativeUses uses = true)
      (tail : QueriesValid profile catalog r qs last) :
      QueriesValid profile catalog r (q :: qs) (last.orElse fun _ => some columns)

/-- SQL-standard bodies reject utility statements during definition.
Quoted SQL admits NOTIFY with a checked channel and payload. Every command
is checked even when a later statement supplies the function result. -/
inductive GeneralCommand (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) (atomic : Bool) :
    RoutineCommand → List OutputColumn → List Parameter → Prop where
  | intermediateReturn (standard : atomic = true)
      (typed : ExprValidCore (QueryValid profile catalog (parameters r)) (parameters r) [] (namedScope r) e t uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog (parameters r)) profile (parameters r)
        [] (namedScope r) e t d) :
      GeneralCommand profile catalog r caller atomic (.intermediateReturn e) [⟨"?column?",projectedType t,projectedCollation e t d⟩] uses
  | ordinary (typed : CommandValid profile catalog r cmd cols uses) :
      GeneralCommand profile catalog r caller atomic (.ordinary cmd) cols uses
  | merge (typed : MutationContract.BodyValid profile catalog (parameters r) (.merge m) cols uses) :
      GeneralCommand profile catalog r caller atomic (.merge m) cols uses
  | writableWith (typed : WithContract.Valid profile catalog (parameters r) w cols uses) :
      GeneralCommand profile catalog r caller atomic (.withStatement w) cols uses
  | explain (quoted : atomic = false) (options : ExplainContract.OptionsValid opts)
      (query : CommandValid profile catalog r (.query q) cols uses) :
      GeneralCommand profile catalog r caller atomic (.explain opts q) [] uses
  | explainCommand (quoted : atomic = false) (options : ExplainContract.OptionsValid opts)
      (child : ExplainedChild profile catalog r cmd uses) :
      GeneralCommand profile catalog r caller atomic (.explainCommand opts cmd) [] uses
  | call (quoted : atomic = false) (supplied : caller.registry = some reg)
      (concrete : reg.concrete = true) (arity : cmd.arguments.length ≤ 100)
      (arguments : ExprListValidCore (QueryValid profile catalog (parameters r)) (parameters r) []
        (namedScope r) cmd.arguments types uses)
      (collations : ExprCollationListValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (namedScope r) cmd.arguments types ds)
      (binding : CallContract.Resolved reg cmd (scalarInputs cmd.arguments types) callee)
      (procedure : callee.result = .procedure) (noOutput : outputArgs callee = []) :
      GeneralCommand profile catalog r caller atomic (.procedureCall cmd) [] uses
  | maintenance (quoted : atomic = false)
      (operation : MaintenanceContract.Certificate caller.privileges .active cmd) :
      GeneralCommand profile catalog r caller atomic (.maintenance cmd) [] []
  | declareCursor (quoted : atomic = false) (typed : CursorContract.DefinitionValid profile catalog (parameters r) d output) :
      GeneralCommand profile catalog r caller atomic (.cursor (.declare d)) [] []
  | notify (quoted : atomic = false) (operands : UtilityContract.Valid (.notify name msg) [] []) :
      GeneralCommand profile catalog r caller atomic (.utility (.notify name msg)) [] []

inductive GeneralCommands (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) (atomic : Bool) :
    List RoutineCommand → Option (List OutputColumn) → Prop where
  | nil : GeneralCommands profile catalog r caller atomic [] none
  | cons (head : GeneralCommand profile catalog r caller atomic c cols uses) (numbered : nativeUses uses = true)
      (tail : GeneralCommands profile catalog r caller atomic cs last) :
      GeneralCommands profile catalog r caller atomic (c :: cs) (last.orElse (fun _ => some cols))

def queryResult (result : RoutineResult) (last : Option (List OutputColumn)) : Bool :=
  match result, last with
  | .setOf target, some [column] | .scalar target, some [column] => (routineType target).any (implicitCast column.type.base)
  | .setOf _, _ | .scalar _, _ => false
  | _, _ => true

/-- SQL RETURN is transformed as a SELECT target. An untyped NULL or string
therefore resolves to text before the function result coercion. -/
def exprResult (result : RoutineResult) (type : ExprType) : Bool :=
  match result with
  | .setOf target | .scalar target => (routineType target).any (implicitCast (projectedType type).base)
  | _ => true

/-- SQL-language OUT results are taken from the final statement in ordinal
order. Their input namespace includes IN and INOUT arguments alone. -/
def bodyOutputFits (r : Routine) (last : Option (List OutputColumn)) : Bool :=
  if (outputArgs r).isEmpty then
    match r.result with
    | .setOf t => sqlVoidType r t || queryResult r.result last
    | _ => queryResult r.result last
  else
  match outputColumns? r, last with
  | some dest, some cols => dest.length == cols.length && (cols.zip dest).all (fun (c,d) =>
      implicitCast c.type.base d.type.base || ((r.result matches .table _) && c.type.base.numericRank.isSome && d.type.base.numericRank.isSome))
  | _, _ => false

def bodyExprFits (r : Routine) (t : ExprType) : Bool :=
  if (outputArgs r).isEmpty then exprResult r.result t
  else bodyOutputFits r (some [⟨"?column?",projectedType t,(projectedType t).base.defaultCollation⟩])

inductive ReturnValid (profile : Profile) (catalog : Catalog) (r : Routine) : Advanced.Expr → Prop where
  | expression (typed : ExprValidCore (QueryValid profile catalog (parameters r)) (parameters r)
        [] (namedScope r) e type uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog (parameters r)) profile (parameters r)
        [] (namedScope r) e type derivation)
      (numbered : nativeUses uses = true) (result : bodyExprFits r type = true) :
      ReturnValid profile catalog r e

inductive TriggerKind where | data | event
  deriving Repr, BEq, DecidableEq

def pseudoTrigger? (t : DataType) : Option TriggerKind := do
  guard t.modifiers.isEmpty
  let .named schema name := t.name | none
  guard (schema.isNone || schema == some "pg_catalog")
  match name with | "trigger" => return .data | "event_trigger" => return .event | _ => none

def triggerKind? (r : Routine) : Option TriggerKind :=
  match r.result with | .scalar t | .setOf t => pseudoTrigger? t | _ => none

def triggerLocals (kind : TriggerKind) : PLpgSQL.Locals :=
  let variables : List (Name × ScalarType) := match kind with
    | .event => [("tg_event", .text), ("tg_tag", .text)]
    | .data => [("tg_name", .name), ("tg_when", .text), ("tg_level", .text), ("tg_op", .text),
        ("tg_relid", .catalogAtom .oid), ("tg_relname", .name), ("tg_table_name", .name),
        ("tg_table_schema", .name), ("tg_nargs", .int32), ("tg_argv", .array .text)]
  variables.map fun (n,t) => ⟨n,⟨t,true⟩,false,none⟩

/-- Parameters have a permanent positional alias. Named parameters may also
be referenced by the routine's implicit outer block label. The automatic
FOUND variable hides a same-named argument, whose positional alias survives. -/
def plContext? (r : Routine) (catalog : Catalog := []) (caller : PLpgSQL.Caller := {}) : Option PLpgSQL.Context := do
  let fields ← if arrayPolymorphic r then some <$> (caller.arrayInvocation >>= PLpgSQL.ArrayInvocation.descriptor?) else pure none
  let behavior ← (functionBehavior r).toOption
  let nonAtomic := !caller.atomic && r.result == .procedure && !behavior.securityDefiner
  let base : PLpgSQL.Context := {catalog, label := some r.name, arrayFields := fields, nonAtomic, registry := caller.registry, catalogObjects := caller.catalogObjects, settings := caller.settings, materialization := caller.materialization, placement := caller.placement, indexes := caller.indexes, foreign := caller.foreign, foreignTables := caller.foreignTables, extensions := caller.extensions, callables := caller.callables, routineCreation := caller.routineCreation, tableNamespace := caller.tableNamespace, views := caller.views, heaps := caller.heaps, strictMultiAssignment := caller.strictMultiAssignment, compositeTypes := caller.compositeTypes}
  let context ← (if fields.isSome then [] else allArgs r).zipIdx.foldlM (init := base) fun ctx (arg,idx) => do
    guard (!arg.name.any (fun name => name.startsWith "$"))
    let names := ("$" ++ toString (idx + 1)) :: arg.name.toList
    if let some ty := routineType arg.type then
      let vars := names.map (fun n => (⟨n,⟨ty,true⟩,false,none⟩ : PLpgSQL.Local))
      return {ctx with arguments := ctx.arguments ++ vars}
    let cols ← compositeInput? catalog caller arg
    let visible := names.filter (· != "found")
    guard (visible.all fun n => decide (PLpgSQL.recordShape ctx n cols))
    return visible.foldl (fun c n => c.withMutableRow n false cols) ctx
  if let some kind := triggerKind? r then
    guard (r.arguments.isEmpty && !(r.result matches .setOf _))
    let base := {context with arguments := triggerLocals kind}
    match kind with
    | .event => return base
    | .data =>
      let ctx := (base.withRecord "new" []).withRecord "old" []
      return {ctx with triggerImages := ["new","old"], rowResult := some .triggerUnknown}
  if !(outputArgs r).isEmpty then
    let cols ← outputColumns? r
    let set := effectiveResult r matches .setOf _
    return {context with outputVariables := true, rowSet := set, rowResult := if set then some (.named cols) else none}
  let (ty, returnsSet) ← match r.result with
    | .setOf ty => pure (some ty,true)
    | .scalar ty => pure (some ty,false)
    | _ => pure (none,false)
  let some t := ty | return context
  if let some base := routineType t then
    return if returnsSet then {context with setElement := some base} else {context with result := some base}
  let .named schema name := t.name | none
  let result ← if name == "record" && (schema.isNone || schema == some "pg_catalog") then pure ((caller.expectedRecord.map PLpgSQL.RowResult.named).getD .record)
    else PLpgSQL.RowResult.named <$> context.compositeRow? schema name
  return {context with rowResult := some result, rowSet := returnsSet}

/-- One firing on an ordinary table. Transition relations are read-only
ephemeral named relations from an AFTER trigger on a single event. -/
structure TriggerSite where
  schema : Name
  table : Name
  operation : String
  timing : String
  rowLevel : Bool
  oldTable : Option Name := none
  newTable : Option Name := none
  deriving Repr, BEq, Inhabited

def TriggerSite.valid (site : TriggerSite) : Bool :=
  ["insert","update","delete","truncate"].contains site.operation && ["before","after"].contains site.timing &&
  !(site.operation == "truncate" && site.rowLevel) &&
  (site.oldTable.isNone || (site.timing == "after" && ["delete","update"].contains site.operation)) &&
  (site.newTable.isNone || (site.timing == "after" && ["insert","update"].contains site.operation)) &&
  (site.oldTable.isNone || site.oldTable != site.newTable)

/-- Temporary transition relations occupy the SELECT namespace. Physical
mutation target lookup still uses the supplied base catalog. -/
def triggerContext? (r : Routine) (catalog : Catalog) (site : TriggerSite) (caller : PLpgSQL.Caller := {}) : Option PLpgSQL.Context := do
  guard (triggerKind? r == some .data && site.valid)
  let ctx ← plContext? r catalog caller
  let [table] := catalog.filter (·.matchesReference site.table (some site.schema)) | none
  let cols ← PLpgSQL.tableRow? catalog (some site.schema) site.table
  guard (!cols.isEmpty && decide (PLpgSQL.recordShape ctx "new" cols) && decide (PLpgSQL.recordShape ctx "old" cols))
  let names := site.oldTable.toList ++ site.newTable.toList
  guard (names.all fun n => exactIdentifier n && !catalog.any (·.name == n))
  let colsRead := table.columns.map fun c => ({name := c.name, type := c.type, nullable := some true} : Column)
  let tables := names.map fun name => ({name, columns := colsRead, columnCollations := table.columnCollations} : CatalogTable)
  let ctx := (ctx.withMutableRow "new" false cols).withMutableRow "old" false cols
  return {ctx with rowResult := some (.triggerRow cols), activeTable := some (site.schema,site.table), transitionTables := tables}

structure TriggerCertificate (profile : Profile) (catalog : Catalog) (r : Routine) (site : TriggerSite) (caller : PLpgSQL.Caller := {}) where
  block : PLProgram
  context : PLpgSQL.Context
  language : r.body = .plpgsql block
  header : headerSupported r = true
  bodyAccess : bodyAccessSupported r = true
  siteContext : triggerContext? r catalog site caller = some context
  environment : WellFormedEnvironment catalog (parameters r)
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog (parameters r)
  statements : PLpgSQL.Compiled profile context context.entryLocals block
  returns : ¬ PLpgSQL.FallsThrough block

/-- An SQL function returning one application, including the single-row SELECT
used by the upstream SQL/PL recursive pair to prevent inlining. -/
def functionReturn? : RoutineBody → Option (List Name × List Advanced.Expr)
  | .directReturn (.call names args) | .atomic [] (some (.call names args)) =>
      some (names,args)
  | .quoted [.query ⟨.select ⟨[.expression (.call names args) _],none,none,[],none,false,[]⟩,[],
      false,[],limit,none,[],false⟩] =>
      if limit.isNone || limit == some (1 : Advanced.Expr) then some (names,args) else none
  | _ => none

inductive BodyValidIn (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) : RoutineBody → Prop where
  | registeredReturn (shape : functionReturn? body = some (names,args)) (supplied : caller.registry = some reg)
      (arguments : ExprListValidCore (QueryValid profile catalog (parameters r)) (parameters r) []
        (namedScope r) args types uses)
      (collations : ExprCollationListValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (namedScope r) args types derivations)
      (numbered : nativeUses uses = true) (binding : CallContract.FunctionBinding reg names args (scalarInputs args types) callee)
      (result : callee.result = .scalar declared) (oid : routineType declared = some t)
      (scalar : r.result = .scalar rt) (fits : bodyExprFits r (some ⟨t.unmodified,true⟩) = true) :
      BodyValidIn profile catalog r caller body
  | atomicCommands (commands : GeneralCommands profile catalog r caller true cs last) (result : bodyOutputFits r last = true) :
      BodyValidIn profile catalog r caller (.atomicCommands cs none)
  | atomicCommandsReturn (commands : GeneralCommands profile catalog r caller true cs last) (result : ReturnValid profile catalog r e) :
      BodyValidIn profile catalog r caller (.atomicCommands cs (some e))
  | quotedCommands (commands : GeneralCommands profile catalog r caller false cs last) (result : bodyOutputFits r last = true) :
      BodyValidIn profile catalog r caller (.quotedCommands cs)
  | direct (valid : ReturnValid profile catalog r e) : BodyValidIn profile catalog r caller (.directReturn e)
  | atomicQuery (valid : QueriesValid profile catalog r qs last) (result : bodyOutputFits r last = true) :
      BodyValidIn profile catalog r caller (.atomic qs none)
  | atomicReturn (commands : QueriesValid profile catalog r qs last) (valid : ReturnValid profile catalog r e) :
      BodyValidIn profile catalog r caller (.atomic qs (some e))
  | quoted (valid : QueriesValid profile catalog r qs last) (result : bodyOutputFits r last = true) :
      BodyValidIn profile catalog r caller (.quoted qs)
  | plpgsql (signature : plContext? r catalog caller = some ctx)
      (valid : PLpgSQL.Compiled profile ctx ctx.entryLocals block)
      (returns : ctx.needsReturn = true → ¬ PLpgSQL.FallsThrough block) :
      BodyValidIn profile catalog r caller (.plpgsql block)

abbrev BodyValid (profile : Profile) (catalog : Catalog) (r : Routine) := BodyValidIn profile catalog r {}

structure ConcreteCertificate (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller := {}) : Prop where
  environment : WellFormedEnvironment catalog (scalarParameters r)
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog (scalarParameters r)
  header : headerSupportedAt catalog caller r = true
  bodyAccess : bodyAccessSupported r = true
  defaults : DefaultsValid profile catalog r r.defaults
  body : BodyValidIn profile catalog r caller r.body

inductive Certificate (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller := {}) : Prop where
  | atInvocation (resolution : invocationRoutine r caller.routineInvocationTypes (arrayPolymorphic r) = .ok concrete)
      (checked : ConcreteCertificate profile catalog concrete caller) : Certificate profile catalog r caller

structure DeclaredCertificate (p : Profile) (catalog : Catalog) (source : Routine) (caller : PLpgSQL.Caller := {}) where
  effective : Routine
  resolution : resolveSignature catalog source = .ok effective
  valid : Certificate p catalog effective caller

end SQLean.RoutineContract
