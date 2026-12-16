import SQLean.RoutineContract.Checker
import SQLean.LanguageRoutineContract.Json
import SQLean.PostgresScript.PLDefinition

/-!
PL/pgSQL first use under a supplied pg_type snapshot. Registration has
already checked the original argument and result OIDs and compiled the body.
The restricted projections below preserve variable identities, return paths
and subscript operations. They require separate evidence for every erased
domain, binary cast, or opaque value. No declaration is installed by this
module. Domain checks on nonconstant arguments still run at execution.
-/
namespace SQLean.PLpgSQL.CatalogInvocation
open Advanced SelectContract
abbrev State := LanguageRoutineContract.State

/-- For domains, checks is the complete list of pg_get_expr(conbin,0)
expressions. int4Binary is a positive pg_cast entry with castmethod = 'b'.
The snapshot must describe the backend used for the invocation. -/
structure Binding where
  oid : Nat
  schema : Name
  name : Name
  kind : String
  parentOid : Nat
  typmod : Int
  notNull : Bool
  checks : List String
  int4Binary : Bool
  deriving Lean.FromJson, Lean.ToJson

def decode (source : String) : Option (List Binding) := do
  let doc ← (Lean.Json.parse source).toOption
  let raw ← (doc.getObjVal? "plpgsqlScalarTypes").toOption
  let entries : List Binding ← (Lean.fromJson? raw).toOption
  guard (Lean.toJson entries == raw)
  return entries

private def corresponds (s : State) (b : Binding) : Bool :=
  b.schema != "pg_catalog" && b.oid ≥ 16384 &&
  s.types.any (fun t => t.oid == b.oid && t.schema == b.schema && t.name == b.name &&
    t.ordinary && t.composite == some false && (s.superuser || t.usage)) &&
  if b.kind == "d" then !b.int4Binary && b.parentOid > 0 && b.parentOid != b.oid &&
    s.types.any (fun t => t.oid == b.parentOid && t.ordinary && t.composite == some false &&
      match t.oid with
      | 23 => t.schema == "pg_catalog" && t.name == "int4"
      | 25 => t.schema == "pg_catalog" && t.name == "text"
      | 1007 => t.schema == "pg_catalog" && t.name == "_int4"
      | 1231 => t.schema == "pg_catalog" && t.name == "_numeric"
      | _ => t.schema != "pg_catalog")
  else (b.kind == "b" || b.kind == "e") && b.parentOid == 0 && b.typmod == -1 &&
    !b.notNull && b.checks.isEmpty && (!b.int4Binary || b.kind == "b")

private def lookup (s : State) (bs : List Binding) (t : DataType) : Option Binding := do
  guard (t.modifiers.isEmpty && (t.name matches .named ..))
  let oid ← (LanguageRoutineContract.typeOid s t).toOption
  bs.find? (·.oid == oid)

private def usableName (n : Name) : Bool :=
  ConversionContract.nameOk n && !n.startsWith "$" && n != "found"

private def arg (a : RoutineArgument) (i : Nat) (e : Advanced.Expr) : Bool :=
  e == .parameter (.numbered i) || a.name.any (fun n => e == .column none n none)

private def localRef (d : PLLocalDecl) : Advanced.Expr := .column none d.name none
private def integer : DataType := ⟨.int,[]⟩
private def ints : DataType := ⟨.array .int,[]⟩

private def changeTypes (r : Routine) (types : List DataType) (result : RoutineResult)
    (body : PLProgram) : Routine :=
  {r with arguments := (r.arguments.zip types).map fun (a,t) => {a with type := t},
          result, body := .plpgsql body}

private def changeLocal (d : PLLocalDecl) (t : DataType) (body : PLProgram) : PLProgram :=
  .declared [.scalar {d with type := t}] body .done

private def plain (b : Binding) (oid : Nat) : Bool :=
  b.kind == "d" && b.parentOid == oid && b.typmod == -1 && !b.notNull && b.checks.isEmpty

/-- For a scalar value returned untouched we need no input/output or cast
properties at all. For comparison we require actual binary casts on both
operands. Coalescing takes place only *after* the explicit int4 casts. -/
private def scalar (s : State) (bs : List Binding) (r : Routine) (t : DataType)
    (body : PLProgram) : Option Routine := do
  match r.arguments, body with
  | [a], .returnValue value .done =>
    if arg a 1 value && a.type == t then
      let b ← lookup s bs t
      guard (b.kind == "b" || b.kind == "e")
      return changeTypes r [integer] (.scalar integer) body
    if let .cast x target := value then
      let b ← lookup s bs target
      guard (plain b 25 && t == target && a.type == ⟨.text,[]⟩ && arg a 1 x)
      return changeTypes r [a.type] (.scalar a.type) (.returnValue (.cast x a.type) .done)
    let .concat (.cast x ⟨.text,[]⟩) (.literal (.text _)) := value | none
    let b ← lookup s bs a.type
    guard (b.kind == "e" && arg a 1 x && t == ⟨.text,[]⟩)
    return changeTypes r [t] (.scalar t) body
  | [a,b], .returnValue (.call ["array_eq"] [x,y]) .done =>
    let binding ← lookup s bs a.type
    guard (plain binding 1007 && a.type == b.type && (LanguageRoutineContract.typeOid s t).toOption == some 16 &&
      arg a 1 x && arg b 2 y && r.name != "array_eq" && s.closedRoutines.contains "array_eq" &&
      s.existing.filter (·.name == "array_eq") == [⟨"pg_catalog","array_eq",[2277,2277]⟩])
    return changeTypes r [ints,ints] (.scalar t) (.returnValue (.binary .eq x y) .done)
  | [a,b], .branch (.binary .and (.isNull x false) (.isNull y false))
      (.returnValue (.literal (.bool _)) .done) (.returnValue (.binary .eq lhs rhs) .done) .done =>
    let binding ← lookup s bs a.type
    guard (binding.int4Binary && a.type == b.type && (LanguageRoutineContract.typeOid s t).toOption == some 16 && arg a 1 x && arg b 2 y)
    let cast := fun v => Advanced.Expr.cast v integer
    let converted := fun v e => e == cast v || e == .coalesce [cast v,.literal (.int 0)]
    guard (converted x lhs && converted y rhs)
    return changeTypes r [integer,integer] (.scalar t) body
  | _,_ => none

/-- Unconstrained domain over numeric(precision, scale)[], possibly through
one more unconstrained domain. The value-dependent numeric typmod is retained
as a call condition. No use here depends on the pre-rounding value. -/
private def numericArray (bs : List Binding) (b : Binding) : Bool := Id.run do
  let root ← if b.parentOid == 1231 then pure b else do
    let some parent := bs.find? (·.oid == b.parentOid) | return false
    unless plain b parent.oid do return false
    pure parent
  return root.kind == "d" && root.parentOid == 1231 && !root.notNull && root.checks.isEmpty &&
    (root.typmod == -1 || root.typmod == 262150)

private def ordered (b : Binding) : Bool :=
  b.kind == "d" && b.parentOid == 1007 && b.typmod == -1 && !b.notNull &&
  b.checks == ["((VALUE)[1] < (VALUE)[2])"]

private def positive (b : Binding) : Bool :=
  b.kind == "d" && b.parentOid == 23 && b.typmod == -1 && b.notNull && b.checks == ["(VALUE > 0)"]

private def simpleLocal (r : Routine) (d : PLLocalDecl) : Bool :=
  !d.constant && !d.notNull && usableName d.name && !r.arguments.any (·.name == some d.name)

private def domain (s : State) (bs : List Binding) (r : Routine) (t : DataType)
    (block : PLProgram) : Option Routine := do
  let .declared [.scalar d] body .done := block | none
  guard (simpleLocal r d)
  let binding ← lookup s bs d.type
  match r.arguments, body with
  | [a], .assign n value (.returnValue output .done) =>
    guard (n == d.name && t == d.type)
    if plain binding 23 then
      guard (a.type == integer && d.initializer.isNone && output == localRef d)
      let projected ← match value with
        | .cast e target => do
          guard (target == d.type && arg a 1 e)
          pure (Advanced.Expr.cast e integer)
        | e => do guard (arg a 1 e); pure e
      return changeTypes r [integer] (.scalar integer)
        (changeLocal d integer (.assign n projected (.returnValue output .done)))
    guard (positive binding && a.type == d.type)
    let some (.literal (.int start)) := d.initializer | none
    let .binary .sub x (.literal (.int first)) := value | none
    let .binary .sub y (.literal (.int last)) := output | none
    guard (start > 0 && start ≤ 2147483647 && first + last < 2147483647 && arg a 1 x && y == localRef d)
    return changeTypes r [integer] (.scalar integer) (changeLocal d integer body)
  | [a], .assignSubscript n none [.index (.literal (.int i))] x
      (.returnValue (.subscript y [.index (.literal (.int j))]) .done) =>
    guard (n == d.name && arg a 1 x && y == localRef d && i == j && a.type == t)
    if numericArray bs binding then
      guard (d.initializer.isNone && i == 1 && t == ⟨.numeric,[]⟩)
      return changeTypes r [t] (.scalar t) (changeLocal d ⟨.array .numeric,[]⟩ body)
    guard (ordered binding && i == 2 && t == integer && d.initializer == some (.literal (.text "{1,2}")))
    return changeTypes r [t] (.scalar t) (changeLocal d ints body)
  | [a,b], .assign n (.array [x,y]) (.returnValue output .done) =>
    guard (plain binding 1007 && n == d.name && t == d.type && d.initializer.isNone &&
      a.type == integer && b.type == integer && arg a 1 x && arg b 2 y && output == localRef d)
    return changeTypes r [integer,integer] (.scalar ints) (changeLocal d ints body)
  | [a,b,c], .assign n (.array [x,y]) (.assignSubscript other none [.index (.literal (.int 2))] z
      (.returnValue output .done)) =>
    guard (ordered binding && n == d.name && other == d.name && t == d.type && d.initializer.isNone &&
      a.type == integer && b.type == integer && c.type == integer &&
      arg a 1 x && arg b 2 y && arg c 3 z && output == localRef d)
    return changeTypes r [integer,integer,integer] (.scalar ints) (changeLocal d ints body)
  | _,_ => none

/-- The slice is passed unchanged to NOTICE. No field access, subscript or
element coercion is permitted in the loop. Both sides must name exactly the
invocation's array OID, including its row type and ordered descriptor. -/
private def slice (s : State) (caller : Caller) (r : Routine) (block : PLProgram) : Option Routine := do
  guard (RoutineContract.arrayPolymorphic r && caller.routineInvocationTypes.isNone)
  let site ← caller.arrayInvocation
  let fields ← site.descriptor?
  guard (!fields.isEmpty && s.types.any fun e => e.schema == site.schema && e.name == site.name &&
    e.oid == site.elementOid && e.arrayOid == some site.arrayOid && e.composite == some true)
  let .declared [.scalar d] sliceBody .done := block | none
  let .forEach none n 1 (.parameter (.numbered 1)) (.raiseMessage .notice "%" [x] .done) .done [] := sliceBody | none
  guard (simpleLocal r d && d.initializer.isNone && n == d.name && x == localRef d &&
    (LanguageRoutineContract.typeOid s d.type).toOption == some site.arrayOid)
  return changeTypes r [ints] .voidFunction (changeLocal d ints sliceBody)

private def header (s : State) (bs : List Binding) (r : Routine) : Bool :=
  s.closedTypes && s.checkFunctionBodies &&
  (s.searchPath == ["pg_catalog","public"] ||
    s.temporarySchema.any fun n => s.searchPath == [n,"pg_catalog","public"]) &&
  (LanguageRoutineContract.typeOid s ⟨.text,[]⟩).toOption == some 25 &&
  (bs.map (·.oid)).Nodup && bs.all (corresponds s) &&
  r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
  r.arguments.all (fun a => a.mode == .input && a.name.all usableName) &&
  (r.arguments.filterMap (·.name)).Nodup &&
  r.properties.all (fun | .volatility _ => true | _ => false)

def project (s : State) (bs : List Binding) (caller : Caller) (r : Routine) : Option Routine := do
  guard (header s bs r)
  let .plpgsql block := r.body | none
  match r.result with
  | .voidFunction => slice s caller r block
  | .scalar t => scalar s bs r t block <|> domain s bs r t block
  | _ => none

/-- A successful judgment keeps the link to the *original* declaration.
Both the catalog-guarded projection and ordinary PL checks are required. -/
structure Certificate (s : State) (bs : List Binding) (caller : Caller) (r : Routine)
    (p : Profile) (catalog : Catalog) where
  lowered : Routine
  binding : project s bs caller r = some lowered
  checked : RoutineContract.Certificate p catalog lowered {}

def check (s : State) (bs : List Binding) (caller : Caller) (r : Routine)
    (p : Profile) (catalog : Catalog) (fuel : Nat) : Option (Certificate s bs caller r p catalog) := do
  match h : project s bs caller r with
  | none => none
  | some lowered =>
    let cert ← (RoutineContract.check p catalog lowered fuel {}).toOption
    return ⟨lowered,h,cert.down⟩

/-- First errors in blocks with one declaration and no earlier executable
operation. The registration check on the original block takes precedence. -/
def refute? (s : State) (bs : List Binding) (caller : Caller) (r : Routine)
    (reason : String) : Option Diagnostic := do
  guard (header s bs r)
  let .plpgsql block := r.body | none
  if reason == "routine_plpgsql_fallthrough" && RoutineContract.triggerKind? r == some .data &&
      r.arguments.isEmpty && block == .done then
    return ⟨"postgresql.2F005","The trigger reaches its end without a RETURN."⟩
  let .scalar t := r.result | none
  if reason == "routine_signature" then
    let .declared [.scalar d] _ .done := block | none
    let [a] := r.arguments | none
    guard (a.type == d.type && t == d.type)
    let binding ← lookup s bs d.type
    guard (positive binding && simpleLocal r d)
    match d.initializer with
    | none => return ⟨"postgresql.23502","The first domain local is implicitly initialized to NULL."⟩
    | some (.literal (.int 0)) =>
      return ⟨"postgresql.23514","The first local initializer violates the domain's positive-value constraint."⟩
    | _ => none
  else if reason == "plpgsql_return_record" && r.arguments.isEmpty then
    let .named ns name := t.name | none
    let oid ← (LanguageRoutineContract.typeOid s t).toOption
    guard (s.types.any fun x => x.oid == oid && x.composite == some true &&
      caller.compositeTypes.any (fun y => y.schema == some x.schema && y.name == name && y.matchesReference name ns))
    match block with
    | .returnValue (.binary .add (.literal (.int x)) (.literal (.int y))) .done =>
      guard (x + y ≤ 2147483647)
    | .declared [.scalar d] (.returnValue x .done) .done =>
      let some (.literal (.int n)) := d.initializer | none
      guard (simpleLocal r d && d.type == integer && n ≤ 2147483647 && x == localRef d)
    | _ => none
    return ⟨"postgresql.42804","An integer value cannot be returned as a named composite."⟩
  else
    guard (reason == "plpgsql_expression" && t == integer && r.arguments.isEmpty)
    let .declared [.scalar d] (.assign n (.row [.literal (.int x),.literal (.text _)])
      (.returnValue y .done)) .done := block | none
    guard (simpleLocal r d && d.initializer.isNone && n == d.name && y == localRef d && x ≤ 2147483647)
    let .named ns name := d.type.name | none
    let oid ← (LanguageRoutineContract.typeOid s d.type).toOption
    let [first,second] ← tableRow? caller.compositeTypes ns name | none
    guard (first.type.base == .int32 && second.type.base == .varchar [] &&
      s.types.any fun z => z.oid == oid && z.composite == some true &&
        caller.compositeTypes.any (fun y => y.schema == some z.schema && y.name == name && y.matchesReference name ns))
    return ⟨"postgresql.22P02","Record output begins with a parenthesis and cannot be parsed by int4in."⟩

/-- An immutable unary PL/pgSQL predicate reached by the domain constraint's
pg_depend edge. Its body is parsed again, rather than trusting its name.
The snapshot supplies the identity of the installed hstore subscript handler. -/
structure Predicate where
  domainOid : Nat
  functionOid : Nat
  name : Name
  argName : Name
  argType : Nat
  body : String
  deriving Lean.FromJson, Lean.ToJson

structure SubscriptHandler where
  typeOid : Nat
  handlerOid : Nat
  handler : Name
  extensionName : Name
  extensionVersion : String
  deriving Lean.FromJson, Lean.ToJson

structure InlineFacts where
  predicates : List Predicate
  handlers : List SubscriptHandler
  deriving Lean.FromJson, Lean.ToJson

private def inlineFacts (source : String) : Option InlineFacts := do
  let doc ← (Lean.Json.parse source).toOption
  let raw ← (doc.getObjVal? "plpgsqlInlineFacts").toOption
  let facts : InlineFacts ← (Lean.fromJson? raw).toOption
  guard (Lean.toJson facts == raw)
  return facts

private def widthError (s : State) (catalog : Catalog) (caller : Caller) (d : PLLocalDecl)
    (body : PLProgram) : Option Diagnostic := do
  guard (caller.strictMultiAssignment && d.initializer.isNone)
  let .named ns name := d.type.name | none
  let oid ← (LanguageRoutineContract.typeOid s d.type).toOption
  let rel ← s.declarationRelations.find? (·.rowType == oid)
  let [table] := catalog.filter (·.matchesReference name ns) | none
  guard (table.schema == some rel.schema && !table.columns.isEmpty &&
    table.columns.all (·.type == integer) && rel.columns == table.columns.map (fun c => (c.name,23)))
  let writes := fun (values : List Advanced.Expr) =>
    !values.isEmpty && values.length ≤ 1600 &&
    values.all (fun | .literal (.int n) => n ≤ 2147483647 | _ => false)
  let last ← match body with
    | .selectInto xs false [n] none (.raiseMessage .notice msg [] tail) => do
      guard (n == d.name && writes xs && xs.length == rel.columns.length && formatSlots msg.toList == 0)
      pure tail
    | other => some other
  let .selectInto xs false [n] none .done := last | none
  guard (n == d.name && writes xs && xs.length != rel.columns.length)
  return ⟨"postgresql.42804","strict_multi_assignment rejects unequal source and live record widths."⟩

/-- A non-NULL scalar or first element must be strictly positive. Implicit
NULL initialization is allowed. Only constant values are evaluated here. -/
private def predicateFits (facts : InlineFacts) (b : Binding) : Bool := Id.run do
  let [p] := facts.predicates.filter (·.domainOid == b.oid) | return false
  unless b.kind == "d" && !b.notNull && b.typmod == -1 && b.parentOid == p.argType &&
      b.checks == [p.name ++ "(VALUE)"] && usableName p.argName && p.functionOid ≥ 16384 do return false
  let .ok (.returnValue (.binary .gt x (.literal (.int 0))) .done) := Advanced.parsePLBlock p.body | return false
  let argRef := Advanced.Expr.column none p.argName none
  return (p.argType == 23 && x == argRef) ||
    (p.argType == 1007 && x == .subscript argRef [.index (.literal (.int 1))])

private def domainAssignment (facts : InlineFacts) (b : Binding) (d : PLLocalDecl) (body : PLProgram) :
    Option (PLProgram × Bool) := do
  guard (predicateFits facts b)
  if b.parentOid == 23 then
    let .assign n (.literal (.int result)) .done := body | none
    guard (n == d.name && result ≤ 2147483647 &&
      d.initializer.all (fun | .literal (.int x) => x > 0 && x ≤ 2147483647 | _ => false))
    return (changeLocal d integer body, result > 0)
  let (first,tail) ← match d.initializer, body with
    | none, .assign n (.array [.literal (.int first)]) tail => do guard (n == d.name); pure (first,tail)
    | some (.array [.literal (.int first)]), _ => some (first,body)
    | _,_ => none
  guard (first > 0 && first ≤ 2147483647)
  let .assign n (.concat x y) .done := tail | none
  guard (n == d.name)
  if x == localRef d then
    let .literal (.int last) := y | none
    guard (last ≤ 2147483647)
    return (changeLocal d ints body,true)
  let .literal (.int newFirst) := x | none
  guard (newFirst ≤ 2147483647 && y == localRef d)
  return (changeLocal d ints body,newFirst > 0)

/-- With one literal key and no aliasing, hstore storage has one address.
Only a write followed by NOTICE of the container and that same key qualifies. -/
private def keyAssignment (facts : InlineFacts) (b : Binding) (d : PLLocalDecl) (body : PLProgram) :
    Option (PLProgram × Bool) := do
  let [h] := facts.handlers.filter (·.typeOid == b.oid) | none
  guard (b.kind == "b" && b.name == "hstore" && h.handlerOid ≥ 16384 &&
    h.handler == "hstore_subscript_handler" && h.extensionName == "hstore" &&
    h.extensionVersion == "1.8" && d.initializer.isNone)
  let .assignSubscript n none [.index (.literal (.text key))] (.literal (.text value))
    (.raiseMessage .notice msg [container,element] .done) := body | none
  guard (n == d.name && key.utf8ByteSize ≤ 1024 && value.utf8ByteSize ≤ 1024 && container == localRef d &&
    element == .subscript container [.index (.literal (.text key))] && formatSlots msg.toList == 2)
  let slot := Advanced.Expr.literal (.int 1)
  let notice := PLProgram.raiseMessage .notice msg [container,.subscript container [.index slot]] .done
  return (changeLocal d ⟨.array .text,[]⟩ (.assignSubscript n none [.index slot] (.literal (.text value)) notice),true)

def inlineProjection (s : State) (bs : List Binding) (facts : InlineFacts) (block : PLProgram) :
    Option (PLProgram × Bool) := do
  let .declared [.scalar d] body .done := block | none
  guard (!d.constant && !d.notNull && usableName d.name)
  let b ← lookup s bs d.type
  domainAssignment facts b d body <|> keyAssignment facts b d body

structure InlineCertificate (s : State) (bs : List Binding) (facts : InlineFacts)
    (block : PLProgram) (p : Profile) (catalog : Catalog) (caller : Caller) where
  lowered : PLProgram
  satisfied : Bool
  binding : inlineProjection s bs facts block = some (lowered,satisfied)
  checked : PLpgSQL.Certificate p lowered catalog caller

private def checkInline (s : State) (bs : List Binding) (facts : InlineFacts)
    (block : PLProgram) (p : Profile) (catalog : Catalog) (caller : Caller) (fuel : Nat) :
    Option (InlineCertificate s bs facts block p catalog caller) := do
  match h : inlineProjection s bs facts block with
  | none => none
  | some (lowered,satisfied) =>
    let cert ← (PLpgSQL.check p fuel lowered catalog caller).toOption
    return ⟨lowered,satisfied,h,cert.down⟩

def decideInline (schema source : String) (block : PLProgram) (p : Profile) (catalog : Catalog)
    (caller : Caller) (fuel : Nat) (reason : String) : Option (Except Diagnostic String) := do
  let facts ← inlineFacts schema
  let bindings ← decode schema
  let some s ← (LanguageRoutineContract.decode schema).toOption | none
  guard (LanguageRoutineContract.legal s && s.closedTypes && s.checkFunctionBodies &&
    s.temporarySchema.any (fun n => s.searchPath == [n,"pg_catalog","public"]) &&
    (bindings.map (·.oid)).Nodup && bindings.all (corresponds s))
  let stored ← Advanced.inlinePLSource? source
  let _ ← (PostgresScript.PLDefinition.checkBlock stored block
    (PostgresScript.PLDefinition.inlineContext (some s))).toOption
  let .declared [.scalar d] body .done := block | none
  guard (!d.constant && !d.notNull && usableName d.name)
  if reason == "plpgsql_record_assignment" then
    return .error (← widthError s catalog caller d body)
  guard (reason == "plpgsql_local_type")
  let cert ← checkInline s bindings facts block p catalog caller fuel
  if cert.satisfied then
    return .ok "The supplied domain predicate bodies, subscript handlers and live attributes describe this backend. Built-in integer operators and PL/pgSQL have stock semantics."
  return .error ⟨"postgresql.23514","The constant assignment fails the domain's positive-value predicate."⟩

end SQLean.PLpgSQL.CatalogInvocation
