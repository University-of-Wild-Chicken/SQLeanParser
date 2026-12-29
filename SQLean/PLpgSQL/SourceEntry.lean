import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.LocalValue
import SQLean.SelectContract.ExactBuiltinCatalog
import SQLean.InitialCatalog.FunctionInventory

/-! Closed first-use obligations in an explicitly supplied schema.
A table snapshot is not evidence that a routine, trigger or relation is
missing. No negative name lookup uses that inference here. Installation
is checked separately from first use. -/
namespace SQLean.PLpgSQL.SourceEntry
open Advanced SelectContract

private def ordinary (n : Name) : Bool :=
  localNameValid n && !n.startsWith "$" &&
    !["found","sqlstate","sqlerrm","tg_tag","tg_event"].contains n

private def int4 (n : Nat) : Bool := n ≤ 2147483647

def conditions := [
  "The reviewed call uses PostgreSQL 16.15 with stock types, operators, casts, visible pg_catalog functions and privileges, default PL/pgSQL settings and no interfering hooks.",
  "A function call presupposes successful installation. An inline block starts after compilation. Resource and asynchronous failures remain external."]

/-- A complete, canonical one-dimensional input. The parser checks both
bounds and every element before considering the target subscript. -/
structure Extent where
  lo : Int
  hi : Int
  values : List String

def extent? (raw : String) : Option Extent := do
  let [dims,items] := raw.splitOn "]={" | none
  let [first,last] := (dims.drop 1).toString.splitOn ":" | none
  let lo ← first.toInt?
  let hi ← last.toInt?
  let values := (items.dropEnd 1).toString.splitOn ","
  guard (raw.startsWith "[" && items.endsWith "}" && first == toString lo && last == toString hi &&
    -2147483648 ≤ lo && lo ≤ hi && hi < 2147483647 && hi - lo + 1 == Int.ofNat values.length &&
    values.length ≤ 1024 && values.all (fun n => n.toNat?.any (fun i => int4 i && n == toString i)))
  return ⟨lo,hi,values⟩

private def overflowBlock (n raw : String) (idx value : Nat) : PLProgram :=
  let ty : DataType := ⟨.array .int,[]⟩
  .declared [.scalar {name := n, type := ty}]
    (.assign n (.cast (.literal (.text raw)) ty)
      (.assignSubscript n none [.index (.literal (.int idx))] (.literal (.int value)) .done)) .done

/-- SPI parses the whole string separately. The inner block has its own
zero-initialized local, independent of the outer loop variable. -/
def division? (sql : String) : Option PLProgram := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains '\u0000')
  let parsed ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  let .doBlock inner ← (Advanced.parse sql).toOption | none
  let .declared [.scalar d] (.assign dest (.binary .div (.literal (.int a))
      (.column none divisor none)) .done) .done := inner | none
  guard (ordinary dest && d == ({name := dest,type := ⟨.int,[]⟩,initializer := some (.literal (.int 0))} : PLLocalDecl) &&
    dest == divisor && int4 a)
  return inner

/-- Each VALUES query supplies a single column of text. Conversion to a
text array precedes the protected subtransaction and cannot be justified
by its OTHERS arm. -/
private def textValues? (q : Advanced.Query) : Option (List String) := do
  let .values rows := q.body | none
  guard (q == {body := .values rows} && !rows.isEmpty && rows.length ≤ 64)
  rows.mapM fun row => do
    let [.literal (.text t)] := row | none
    guard (t.utf8ByteSize ≤ 128 && !t.contains '\u0000')
    return t

private def addressArray (s : String) : Bool :=
  s.utf8ByteSize ≤ 128 && (s == "{}" || (s.startsWith "{" && s.endsWith "}" &&
    (((s.drop 1).dropEnd 1).toString.splitOn ",").all (fun t =>
      let word := t.trimAscii.toString
      !word.isEmpty && word != "null" && word.toList.all (fun c => c.isLower || c == '_')))) &&
  LiteralInput.classify (.array .text) s == .accepted

private def addressFunction : InitialCatalog.FunctionInventory.Signature :=
  ⟨"pg_get_object_address",3954,[25,1009,1009],0,false,2249,false,
    [("classid",26),("objid",26),("objsubid",23)]⟩

structure AddressPlan where
  calls : Nat
  unsupportedLabels : Bool
  locals : Locals
  handlers : PLHandlers
  warning : List Advanced.Expr

private def addressPlan? (b : PLProgram) : Option AddressPlan := do
  let .declared ds (.forQuery none [obj] types body .done) .done := b | none
  let labels ← textValues? types
  let get := fun n => Advanced.Expr.column none n none
  let scalar := fun n t => PLDeclaration.scalar {name := n,type := ⟨t,[]⟩}
  let kind := scalar obj .text
  let var := fun n t => ({name := n,type := ⟨t,true⟩,constant := false,collation := none} : Local)
  let base := var obj .text :: initialLocals
  guard (ordinary obj)
  if let .handled [] (.perform (.call ["pg_get_object_address"]
      [v,.literal (.text names),.literal (.text args)]) .done) hs .done := body then
    guard (ds == [kind] && v == get obj && addressArray names && addressArray args &&
      knownHandlers hs && labels.all fun label => ["toast table","index column","sequence column",
        "toast table column","view column","materialized view column"].contains label)
    return ⟨labels.length,true,base,hs,[v,get "sqlerrm"]⟩
  let .forQuery none [names] qs (.forQuery none [args] qt (.handled []
    (.perform (.call ["pg_get_object_address"] fields) .done) hs .done) .done) .done := body | none
  let .last [.others] _ := hs | none
  let ns ← textValues? qs
  let ts ← textValues? qt
  let count := labels.length * ns.length * ts.length
  guard (ordinary names && ordinary args && [obj,names,args].Nodup &&
    ds == [kind,scalar names (.array .text),scalar args (.array .text)] &&
    ns.all addressArray && ts.all addressArray && count ≤ 512 &&
    fields == [get obj,get names,get args])
  let scope := var names (.array .text) :: var args (.array .text) :: base
  return ⟨count,false,scope,hs,fields ++ [get "sqlerrm"]⟩

/-- Unsupported relkind labels force 22023 before object lookup. In the
cross-product case OTHERS handles ordinary lookup errors. Successful
lookups discard the record. No object is assumed present or absent. -/
structure AddressUse (b : PLProgram) (p : AddressPlan) : Prop where
  shape : addressPlan? b = some p
  signature : InitialCatalog.FunctionInventory.signatures.contains addressFunction = true
  handled : ∃ msg fields, (fields == p.warning) = true ∧ Selects "22023" p.handlers (.raiseMessage .warning msg fields .done) ∧
    ValidProgram .basicV37 (Context.forHandler {}) [] (handlerLocals p.locals)
      (.raiseMessage .warning msg fields .done)

private def address? (b : PLProgram) : Option {p // AddressUse b p} := do
  match shape : addressPlan? b with
  | none => none
  | some p =>
    if signature : InitialCatalog.FunctionInventory.signatures.contains addressFunction = true then
      let arm ← Initial.choose "22023" p.handlers
      match act : arm.action with
      | .raiseMessage .warning msg fields .done =>
        if equal : (fields == p.warning) = true then
          let typed ← (checkProgram .basicV37 (Context.forHandler {}) 256 [] (handlerLocals p.locals)
            (.raiseMessage .warning msg fields .done)).toOption
          let selected : Selects "22023" p.handlers (.raiseMessage .warning msg fields .done) := act ▸ arm.selected
          return ⟨p,shape,signature,⟨msg,fields,equal,selected,typed.down⟩⟩
        none
      | _ => none
    else none

/-- A first text-array target is assigned before the inner protected
block is entered. Restrict the failure to a bare alphabetic token, with
no array delimiters, and retain the array input judgment. -/
private def firstBadArray? (b : PLProgram) : Option String := do
  let .declared ds (.forQuery none [obj] types
    (.forQuery none [names] qs _ .done) .done) .done := b | none
  let [.scalar a,.scalar d,.scalar x] := ds | none
  guard (ordinary obj && ordinary names && ordinary x.name && [obj,names,x.name].Nodup &&
    a == ({name := obj,type := ⟨.text,[]⟩} : PLLocalDecl) &&
    d == ({name := names,type := ⟨.array .text,[]⟩} : PLLocalDecl) &&
    x == ({name := x.name,type := ⟨.array .text,[]⟩} : PLLocalDecl))
  let _ ← textValues? types
  let (raw :: _) ← textValues? qs | none
  guard (!raw.isEmpty && raw.toList.all Char.isAlpha)
  return raw

inductive InlineResult where
  | tooLarge (lower : Int) (target : Nat)
  | notices (iterations : Nat)
  | addresses (count : Nat) (labels : Bool)
  | unknownLabel
  | badArray

inductive Inline : PLProgram → InlineResult → Prop where
  | rejectedLabel (shape : addressPlan? b = some p)
      (signature : InitialCatalog.FunctionInventory.signatures.contains addressFunction = true)
      (labels : p.unsupportedLabels = true) (uncaught : Initial.choose "22023" p.handlers = none) :
      Inline b .unknownLabel
  | arrayInput (first : firstBadArray? b = some s)
      (input : LiteralInput.classify (.array .text) s = .refused "22P02") : Inline b .badArray
  | address (proof : AddressUse b p) : Inline b (.addresses p.calls p.unsupportedLabels)
  | overflow (scope : ordinary name = true) (parsed : extent? raw = some ext)
      (bounds : int4 idx && int4 value) (tooLarge : 2147483647 < Int.ofNat idx - ext.lo + 1)
      (shape : (b == overflowBlock name raw idx value) = true) :
      Inline b (.tooLarge ext.lo idx)
  | exceptionLoop (scope : ordinary idx = true)
      (bounds : first ≤ last ∧ last ≤ 2147483647 ∧ last - first < 64)
      (parsed : division? sql = some inner)
      (bound : Certificate .basicV37 inner [] {})
      (known : knownHandlers hs = true)
      (chosen : Selects "22012" hs (.raiseMessage .notice msg [] .done))
      (typed : Certificate .basicV37 (.raiseMessage .notice msg [] .done) [] {}) :
      Inline (.forRange none idx false (.literal (.int first)) (.literal (.int last)) none
        (.handled [] (.executeSQL (.runtime (.literal (.text sql))) [] .discard .done) hs .done) .done)
        (.notices (last - first + 1))

private def loop? : (b : PLProgram) → Option {o // Inline b o}
  | .forRange none idx false (.literal (.int first)) (.literal (.int last)) none
      (.handled [] (.executeSQL (.runtime (.literal (.text sql))) [] .discard .done) hs .done) .done => do
    if ok : ordinary idx = true ∧ (first ≤ last ∧ last ≤ 2147483647 ∧ last - first < 64) ∧
        knownHandlers hs = true then
      match h : division? sql with
      | none => none
      | some inner =>
        let bound ← (PLpgSQL.check .basicV37 256 inner).toOption
        let arm ← Initial.choose "22012" hs
        match action : arm.action with
        | .raiseMessage .notice msg [] .done =>
          let typed ← (PLpgSQL.check .basicV37 256 (.raiseMessage .notice msg [] .done)).toOption
          return ⟨_, .exceptionLoop ok.1 ok.2.1 h bound.down ok.2.2 (action ▸ arm.selected) typed.down⟩
        | _ => none
    else none
  | _ => none

def inline? (b : PLProgram) (source reason : String) : Option {o // Inline b o} := do
  guard (LocalValue.tablesOnly source)
  if reason == "function_signature" || reason == "plpgsql_query_assignment" then
    if let some plan := address? b then return ⟨_,.address plan.property⟩
    if reason == "plpgsql_query_assignment" then
      match first : firstBadArray? b with
      | some s =>
        if input : LiteralInput.classify (.array .text) s = .refused "22P02" then
          return ⟨_,.arrayInput first input⟩
        none
      | none => none
    else
      match shape : addressPlan? b with
      | none => none
      | some p =>
        if ok : InitialCatalog.FunctionInventory.signatures.contains addressFunction = true ∧
            p.unsupportedLabels = true then
          match caught : Initial.choose "22023" p.handlers with
          | some _ => none
          | none => return ⟨_,.rejectedLabel shape ok.1 ok.2 caught⟩
        else none
  if reason == "plpgsql_dynamic_sql" then return ← loop? b
  guard (reason == "literal_input")
  let .declared _ (.assign n (.cast (.literal (.text raw)) _)
      (.assignSubscript _ _ [.index (.literal (.int idx))] (.literal (.int value)) _)) _ := b | none
  match parsed : extent? raw with
  | none => none
  | some ext =>
    if ok : ordinary n = true ∧ (int4 idx && int4 value) = true ∧ 2147483647 < Int.ofNat idx - ext.lo + 1 ∧
        (b == overflowBlock n raw idx value) = true then
      return ⟨_,.overflow ok.1 parsed ok.2.1 ok.2.2.1 ok.2.2.2⟩
    none

def InlineResult.diagnostic : InlineResult → Option Diagnostic
  | .tooLarge .. => some ⟨"postgresql.54000","Extending the int4 array needs more than 2147483647 elements"⟩
  | .unknownLabel => some ⟨"postgresql.22023","The object type label has no reverse lookup and no matching handler"⟩
  | .badArray => some ⟨"postgresql.22P02","The first text-array loop target fails input conversion before the protected block"⟩
  | .notices .. | .addresses .. => none

def InlineResult.fields : InlineResult → List (String × Lean.Json)
  | .tooLarge lo idx => [("arrayLowerBound",Lean.toJson lo),("arrayTarget",Lean.toJson idx),
      ("requiredElements",Lean.toJson (Int.ofNat idx - lo + 1))]
  | .unknownLabel => [("addressFunctionOid",Lean.toJson 3954),("firstFailure","object-type-label")]
  | .badArray => [("firstFailure","array-loop-target")]
  | .addresses count labels => [("addressCallCount",Lean.toJson count),("addressFunctionOid",Lean.toJson 3954),
      ("addressHandling",Lean.toJson (if labels then "22023" else "ordinary-errors"))]
  | .notices count => [("caughtSqlstate","22012"),("noticeExecutions",Lean.toJson count)]

private def baseHeader (r : Routine) : Bool :=
  r.schema.all (· == "public") && RoutineContract.headerSupported r && r.defaults.isEmpty

private def oidType : DataType := ⟨.named none "regprocedure",[]⟩

private def oidCompatible (r : Routine) : Bool :=
  r.properties.isEmpty && r.result == .scalar oidType &&
    (r.arguments.isEmpty || r.arguments == [⟨none,⟨.text,[]⟩,.input⟩])

private def oidBlock (n : Name) : PLProgram :=
  .declared [.scalar {name := n, type := oidType}]
    (.diagnostics false [(n,.routineOid)] (.returnValue (.column none n none) .done)) .done

private def readonlyBool (r : Routine) : Bool :=
  r.arguments.isEmpty &&
    (r.result == .scalar ⟨.bool,[]⟩ || r.result == .scalar ⟨.named none "bool",[]⟩) &&
    (r.properties == [.volatility "immutable"] || r.properties == [.volatility "stable"])

private def readTx (path : List Name) : Advanced.Query :=
  {body := .select {items := [.expression (.call path []) none]}}

private def readsOnly (q : Advanced.Query) : Bool :=
  q == readTx ["txid_current"] || q == readTx ["pg_catalog","txid_current"]

private def singleInt (e : Advanced.Expr) : Advanced.Expr :=
  .scalarQuery {body := .select {items := [.expression (.cast e ⟨.int,[]⟩) none]}}

private def fixedLocal (n : Name) (a : Nat) : PLLocalDecl :=
  {name := n,type := ⟨.int,[]⟩,notNull := true,initializer := some (.literal (.int a))}

private def protectedAssign (n : Name) (a : Nat) (hs : PLHandlers) : PLProgram :=
  .declared [.scalar (fixedLocal n a)]
    (.handled [] (.assign n (singleInt .null) .done) hs (.returnValue (.column none n none) .done)) .done

inductive FunctionResult where
  | transactionId (value : Bool)
  | routineOid
  | recovered (value : Nat)
  | uncaughtNull

/-- A declaration with a scalar initializer outside a protected block
remains in scope in both its handler and the continuation. -/
structure RequiredLocal (r : Routine) (b : PLProgram) (n : Name) (a : Nat) (hs : PLHandlers) : Prop where
  header : (r.properties.isEmpty && r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩) = true
  name : ordinary n = true
  initial : int4 a = true
  known : knownHandlers hs = true
  shape : (b == protectedAssign n a hs) = true

/-- The integer query in the handler has one non-null row. Lower that
singleton to a literal only after recognizing its complete query. The
protected query has the same cardinality and a NULL int4 result. -/
inductive FunctionUse (r : Routine) : PLProgram → FunctionResult → Prop where
  | current (header : readonlyBool r = true) (command : readsOnly q = true)
      (builtin : exactBuiltinCatalog "txid_current" = [⟨2943,[],.int64,true⟩]) :
      FunctionUse r (.executeSQL (.template (.query q)) [] .discard
        (.returnValue (.literal (.bool x)) .done)) (.transactionId x)
  | oid (header : oidCompatible r = true) (scope : ordinary n = true)
      (shape : (b == oidBlock n) = true)
      (area : diagnosticArea false .routineOid = true)
      (input : diagnosticFits .routineOid (.catalogAtom .oid) = true) :
      FunctionUse r b .routineOid
  | handled (localProof : RequiredLocal r b n a hs) (context : RoutineContract.plContext? r = some ctx)
      (selected : Selects "22004" hs action)
      (shape : (action == PLProgram.assign n (singleInt (.literal (.int v))) .done) = true)
      (bounded : int4 v = true)
      (arm : ValidProgram .basicV37 ctx.forHandler []
        (handlerLocals (bindLocal ctx.entryLocals (fixedLocal n a) .int32))
        (.assign n (.literal (.int v)) .done))
      (done : ValidProgram .basicV37 ctx [] (bindLocal ctx.entryLocals (fixedLocal n a) .int32)
        (.returnValue (.column none n none) .done)) :
      FunctionUse r b (.recovered v)
  | unhandled (localProof : RequiredLocal r b n a hs)
      (noHandler : Initial.choose "22004" hs = none) : FunctionUse r b .uncaughtNull

private def nullAssignment? (r : Routine) (b : PLProgram) : Option {o // FunctionUse r b o} := do
  let .declared [.scalar d] (.handled [] _ hs _) .done := b | none
  let some (.literal (.int a)) := d.initializer | none
  let n := d.name
  if ok : (r.properties.isEmpty && r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩) = true ∧
      ordinary n = true ∧ int4 a = true ∧ knownHandlers hs = true ∧
      (b == protectedAssign n a hs) = true then
    let required : RequiredLocal r b n a hs := ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
    match chosen : Initial.choose "22004" hs with
    | none => return ⟨_,.unhandled required chosen⟩
    | some arm =>
      let .assign _ (.scalarQuery q) .done := arm.action | none
      let .select s := q.body | none
      let [.expression (.cast (.literal (.int v)) _) _] := s.items | none
      if selected : (arm.action == PLProgram.assign n (singleInt (.literal (.int v))) .done) = true ∧
          int4 v = true then
        match context : RoutineContract.plContext? r with
        | none => none
        | some ctx =>
          let locals := bindLocal ctx.entryLocals (fixedLocal n a) .int32
          let assign ← (checkProgram .basicV37 ctx.forHandler 256 [] (handlerLocals locals)
            (.assign n (.literal (.int v)) .done)).toOption
          let done ← (checkProgram .basicV37 ctx 256 [] locals
            (.returnValue (.column none n none) .done)).toOption
          return ⟨_,.handled required context arm.selected selected.1 selected.2 assign.down done.down⟩
      else none
  else none

private def call? (r : Routine) (reason : String) : (b : PLProgram) → Option {o // FunctionUse r b o}
  | .executeSQL (.template (.query q)) [] .discard (.returnValue (.literal (.bool _)) .done) => do
    guard (reason == "nonvolatile_function_body")
    if ok : readonlyBool r = true ∧ readsOnly q = true then return ⟨_, .current ok.1 ok.2 rfl⟩
    none
  | b => do
    if reason == "plpgsql_nullable_value" then return ← nullAssignment? r b
    guard (reason == "routine_plpgsql_arguments")
    let .declared [.scalar d] _ .done := b | none
    if ok : oidCompatible r = true ∧ ordinary d.name = true ∧ (b == oidBlock d.name) = true then
      return ⟨_,.oid ok.1 ok.2.1 ok.2.2 rfl rfl⟩
    none

structure FunctionCertificate (r : Routine) (source : String) where
  scope : LocalValue.tablesOnly source = true
  header : baseHeader r = true
  block : PLProgram
  body : r.body = .plpgsql block
  result : FunctionResult
  execution : FunctionUse r block result

def function? (r : Routine) (source reason : String) : Option (FunctionCertificate r source) := do
  if ok : LocalValue.tablesOnly source = true ∧ baseHeader r = true then
    match body : r.body with
    | .plpgsql b =>
      let use ← call? r reason b
      return ⟨ok.1,ok.2,b,body,use.val,use.property⟩
    | _ => none
  else none

def FunctionResult.diagnostic : FunctionResult → Option Diagnostic
  | .uncaughtNull => some ⟨"postgresql.22004","NULL assigned to a NOT NULL integer with no matching handler"⟩
  | _ => none

def FunctionResult.conditions (outcome : FunctionResult) := SourceEntry.conditions ++
  match outcome with
  | .transactionId _ => ["The read-only SPI SELECT may acquire a transaction ID on a writable primary outside parallel mode. The volatility annotation does not certify semantic immutability."]
  | .routineOid => ["PG_ROUTINE_OID supplies the invoking function's OID, assigned by stock binary coercion from oid to regprocedure. No text lookup or display spelling is assumed."]
  | _ => []

def FunctionResult.fields (outcome : FunctionResult) (r : Routine) : List (String × Lean.Json) :=
  [("controlStage",Lean.toJson "function-invocation")] ++ match outcome with
  | .transactionId x => [("readOnlySpiFunctionOid",Lean.toJson 2943),("returnedBoolean",Lean.toJson x),
      ("functionVolatility",Lean.toJson (if r.properties == [RoutineProperty.volatility "stable"] then "stable" else "immutable")),
      ("strictOnNullInput",Lean.toJson false)]
  | .routineOid => [("resultSource","PG_ROUTINE_OID"),("resultTypeOid",Lean.toJson 2202)]
  | .recovered n => [("caughtSqlstate","22004"),("returnedInteger",Lean.toJson n)]
  | .uncaughtNull => [("firstFailure","required-local")]

/-! Event functions require a firing, not an ordinary SQL call. The
descriptor includes the internal pg_ddl_command output. A loop over that
descriptor may only format individual, supported fields. -/
inductive Event where
  | dropped | commands | rewrite
  deriving BEq, DecidableEq, Repr

def Event.name : Event → String
  | .dropped => "sql_drop" | .commands => "ddl_command_end" | .rewrite => "table_rewrite"

private abbrev Signature := InitialCatalog.FunctionInventory.Signature

private def commandSRF : Signature :=
  ⟨"pg_event_trigger_ddl_commands",4568,[],0,false,2249,true,
    [("classid",26),("objid",26),("objsubid",23),("command_tag",25),("object_type",25),
     ("schema_name",25),("object_identity",25),("in_extension",16),("command",32)]⟩

private def stock (oid : Nat) : Option Signature :=
  InitialCatalog.FunctionInventory.signatures.find? (·.oid == oid)

private def descriptor? : Event → Option (List Signature)
  | .dropped => do return [← stock 3566]
  | .commands => some [commandSRF]
  | .rewrite => do return [← stock 4566, ← stock 4567]

private def projection (f : Signature) : List OutputColumn :=
  f.outputs.filterMap fun (n,t) => do
    return {name := n,type := ⟨← InitialCatalog.FunctionInventory.scalar t,true⟩}

private def reads (n : Name) (q : Advanced.Query) : Bool :=
  [[n],["pg_catalog",n]].any fun path =>
    let src := Advanced.From.rangeFunction (.call path []) none [] false false
    q == ({body := .select {items := [.all none none],source := some src}} : Advanced.Query)

private def eventArgs (event : Event) (n : Name) (fields : List OutputColumn) (body : PLProgram) : Bool := Id.run do
  let notice := match body with
    | .branch _ _ _ tail => tail
    | _ => body
  if body != notice then
    let skipped := PLProgram.branch (.binary .and (.unary .not (.column (some n) "normal" none))
      (.unary .not (.column (some n) "original" none))) (.transfer true none none .done) .done notice
    unless event == .dropped && body == skipped do return false
  let .raiseMessage .notice _ args .done := notice | return false
  return args.all fun
    | .column (some recName) field none => recName == n && fields.any (·.name == field)
    | _ => false

private def rewriteBody (b : PLProgram) : Bool := Id.run do
  let .raiseMessage .notice msg [.cast (.call f []) ⟨.named none "regclass",[]⟩,.call g []] .done := b | return false
  let visible := fun n => [[n],["pg_catalog",n]]
  return formatSlots msg.toList == 2 && (visible "pg_event_trigger_table_rewrite_oid").contains f &&
    (visible "pg_event_trigger_table_rewrite_reason").contains g

private def eventHeader (r : Routine) : Bool :=
  baseHeader r && r.arguments.isEmpty && r.properties.isEmpty && RoutineContract.triggerKind? r == some .event &&
    (r.result matches .scalar _)

/-- Reuse the event SRF inventory and scope checks when a loop needs a
specialized interpretation of an internal field or of control transfer. -/
def eventStream? (r : Routine) : Option (Event × Signature × Name × PLProgram) := do
  guard (eventHeader r)
  let .plpgsql (.declared [.recordVar n] (.forQuery none [dest] q action .done) .done) := r.body | none
  guard (n == dest && ordinary n)
  for ev in [Event.dropped,.commands] do
    if let some [f] := descriptor? ev then
      if f.returnsSet && f.inputs.isEmpty && f.result == 2249 && reads f.name q then
        return (ev,f,n,action)
  none

/-- The row projection is built from the pinned OUT column list. A whole
record, a missing field or a reference to command (OID 32) cannot use it. -/
inductive EventUse (r : Routine) : PLProgram → Event → List Signature → Prop where
  | loop (inventory : descriptor? ev = some [f])
      (set : f.returnsSet = true ∧ f.inputs.isEmpty = true ∧ f.result = 2249)
      (shape : (b == PLProgram.declared [.recordVar n] (.forQuery none [n] q action .done) .done) = true)
      (name : ordinary n = true) (query : reads f.name q = true)
      (allowed : eventArgs ev n (projection f) action = true)
      (context : RoutineContract.plContext? r = some ctx)
      (typed : ValidProgram .basicV37 (ctx.withRecord n (projection f)) [none] ctx.entryLocals action) :
      EventUse r b ev [f]
  | rewrite (inventory : descriptor? .rewrite = some [a,c])
      (signature : (a.inputs.isEmpty && !a.returnsSet && a.result == 26 &&
        c.inputs.isEmpty && !c.returnsSet && c.result == 23) = true)
      (shape : rewriteBody b = true) : EventUse r b .rewrite [a,c]

structure EventCertificate (r : Routine) where
  header : eventHeader r = true
  block : PLProgram
  language : r.body = .plpgsql block
  event : Event
  functions : List Signature
  execution : EventUse r block event functions

private def eventLoop? (r : Routine) (ok : eventHeader r = true) (b : PLProgram)
    (lang : r.body = .plpgsql b) (ev : Event) : Option (EventCertificate r) := do
  let .declared [.recordVar n] (.forQuery none [_] q action .done) .done := b | none
  match inventory : descriptor? ev with
  | some [f] =>
    if checked : (f.returnsSet = true ∧ f.inputs.isEmpty = true ∧ f.result = 2249) ∧
        (b == PLProgram.declared [.recordVar n] (.forQuery none [n] q action .done) .done) = true ∧
        ordinary n = true ∧ reads f.name q = true ∧ eventArgs ev n (projection f) action = true then
      match context : RoutineContract.plContext? r with
      | none => none
      | some ctx =>
        let typed ← (checkProgram .basicV37 (ctx.withRecord n (projection f)) 256 [none] ctx.entryLocals action).toOption
        return ⟨ok,b,lang,ev,[f],.loop inventory checked.1 checked.2.1 checked.2.2.1
          checked.2.2.2.1 checked.2.2.2.2 context typed.down⟩
    else none
  | _ => none

def event? (r : Routine) (reason : String) : Option (EventCertificate r) := do
  if ok : eventHeader r = true then
    match lang : r.body with
    | .plpgsql b =>
      if reason == "table_function_descriptor" then
        return ← eventLoop? r ok b lang .dropped <|> eventLoop? r ok b lang .commands
      guard (reason == "function_signature")
      match inventory : descriptor? .rewrite with
      | some [a,c] =>
        if checked : (a.inputs.isEmpty && !a.returnsSet && a.result == 26 &&
            c.inputs.isEmpty && !c.returnsSet && c.result == 23) = true ∧ rewriteBody b = true then
          return ⟨ok,b,lang,.rewrite,[a,c],.rewrite inventory checked.1 checked.2⟩
        else none
      | _ => none
    | _ => none
  else none

private def binding (ev : String) (functions : List Signature) : Lean.Json :=
  Lean.Json.mkObj [("event",Lean.toJson ev),("topLevel",Lean.toJson true),
    ("visibleFunctionOids",Lean.toJson (functions.map (·.oid))),("executable",Lean.toJson true)]

def eventConditions := conditions ++ [
  "The installed event trigger is firing directly for a supported top-level DDL command. The visible zero-input pg_catalog functions have the pinned PostgreSQL 16.15 signatures and execute permissions.",
  "The descriptor proves field bindings for each record. Neither the number of records nor their displayed values is assumed."]

def EventCertificate.report {r} (p : EventCertificate r) : Lean.Json :=
  Lean.Json.mkObj [("kind","event-trigger"),("stage","trigger-firing"),("conditions",Lean.toJson eventConditions),
    ("obligations",Lean.toJson ["Supply eventTriggerInvocation for a real firing with matching event and visible, executable built-ins."]),
    ("eventTriggerInvocation",binding p.event.name p.functions),
    ("functions",Lean.toJson (p.functions.map fun f =>
      Lean.Json.mkObj [("name",Lean.toJson f.name),("oid",Lean.toJson f.oid),("returnsSet",Lean.toJson f.returnsSet),
        ("resultOid",Lean.toJson f.result),("outputs",Lean.toJson f.outputs)]))]

/-- At top level the drop and rewrite callbacks require their respective
event states. pg_event_trigger_ddl_commands can also see an active command
collection in some other contexts. A different event alone is insufficient
to refute that call. -/
inductive Firing (expected : Event) where
  | matching
  | wrong (event : Event) (special : expected ≠ .commands) (mismatch : event ≠ expected)

def EventCertificate.firing? {r} (p : EventCertificate r) (source : String) : Option (Firing p.event) := do
  let doc ← (Lean.Json.parse source).toOption
  let tables ← (doc.getObjVal? "tables").toOption
  guard tables.getArr?.isOk
  let ev ← [Event.dropped,.commands,.rewrite].find? fun ev =>
    doc == Lean.Json.mkObj [("tables",tables),("eventTriggerInvocation",binding ev.name p.functions)]
  if ok : ev = p.event then return .matching
  else if special : p.event ≠ .commands then return .wrong ev special ok
  none

/-- A first-row failure needs more than the descriptor. The caller must
supply both an observed stream prefix and a complete negative lookup.
An empty table snapshot or an event name does not imply either fact. -/
inductive Lookup where
  | routine (name : Name)
  | relation (name : Name)

private def locals (ds : List PLDeclaration) (recName dest : Name) : Bool := Id.run do
  let mut names : List Name := []
  let mut row := false
  let mut target := false
  for d in ds do
    let n ← match d with
      | .recordVar n =>
        row := row || n == recName
        pure n
      | .scalar ⟨n,⟨.text,[]⟩,false,false,none⟩ =>
        target := target || n == dest
        pure n
      | _ => return false
    unless ordinary n && !names.contains n do return false
    names := n :: names
  return row && target

private def firstRoutine (r : Routine) (b : PLProgram) (fn : Name) : Bool := Id.run do
  let .declared ds (.forQuery none [n] q action _) .done := b | return false
  let .assign dest (.call ["public",callee] [.column (some name) "command" none]) _ := action | return false
  return name == n && callee == fn && fn != r.name && ordinary fn && locals ds n dest &&
    reads commandSRF.name q && commandSRF.outputs.lookup "command" == some 32

private def firstRelation (b : PLProgram) (f : Signature) (target : Name) : Bool := Id.run do
  let .declared [.recordVar n] (.forQuery none [label] q action _) .done := b | return false
  let .branch (.binary .eq (.column (some source) "object_type" none) (.literal (.text "table"))) _
      .done (.mutation (.insert ins) none _) := action | return false
  return ordinary n && label == n && source == n && reads f.name q &&
    f.outputs.lookup "object_type" == some 25 && ins.table == target && ins.schema.isNone &&
    ordinary target && ins.headerAllowed && !InitialCatalog.relationNames.contains target

inductive FirstLookup (r : Routine) (b : PLProgram) : Lookup → Prop where
  | routine (shape : firstRoutine r b fn = true) : FirstLookup r b (.routine fn)
  | relation (descriptor : stock 3566 = some f) (shape : firstRelation b f t = true) :
      FirstLookup r b (.relation t)

structure LookupCertificate (r : Routine) where
  header : eventHeader r = true
  block : PLProgram
  language : r.body = .plpgsql block
  lookup : Lookup
  first : FirstLookup r block lookup

def lookup? (r : Routine) (reason : String) : Option (LookupCertificate r) := do
  guard (reason == "table_function_descriptor")
  if header : eventHeader r = true then
    match lang : r.body with
    | .plpgsql b =>
      let .declared _ (.forQuery _ _ _ action _) _ := b | none
      match action with
      | .assign _ (.call [_,fn] _) _ =>
        if shape : firstRoutine r b fn = true then return ⟨header,b,lang,_,.routine shape⟩
        none
      | .branch _ _ _ (.mutation (.insert i) _ _) =>
        match descriptor : stock 3566 with
        | none => none
        | some f =>
          if shape : firstRelation b f i.table = true then return ⟨header,b,lang,_,.relation descriptor shape⟩
          none
      | _ => none
    | _ => none
  else none

def Lookup.facts : Lookup → Lean.Json
  | .routine fn =>
    Lean.Json.mkObj [("event","ddl_command_end"),("topLevel",Lean.toJson true),
      ("visibleFunctionOids",Lean.toJson [4568]),("executable",Lean.toJson true),
      ("firstRow",Lean.Json.mkObj [("command_tag","CREATE TABLE"),("object_type","table"),("commandTypeOid",Lean.toJson 32)]),
      ("lookup",Lean.Json.mkObj [("schema","public"),("usage",Lean.toJson true),("name",Lean.toJson fn),
        ("procedures",Lean.Json.arr #[]),("types",Lean.Json.arr #[]),("complete",Lean.toJson true)])]
  | .relation target =>
    Lean.Json.mkObj [("event","sql_drop"),("topLevel",Lean.toJson true),
      ("visibleFunctionOids",Lean.toJson [3566]),("executable",Lean.toJson true),
      ("firstRow",Lean.Json.mkObj [("object_type","type")]),
      ("lookup",Lean.Json.mkObj [("name",Lean.toJson target),("visibleRelations",Lean.Json.arr #[]),
        ("complete",Lean.toJson true)])]

def Lookup.conditions (q : Lookup) := eventConditions ++
  match q with
  | .routine _ => ["CREATE TABLE supplies a first row. The accessible public schema contains no pg_proc or pg_type entry of the requested name. No handler in the suffix is reached."]
  | .relation _ => ["A first dropped object of type 'type' skips the table branch under deterministic text equality. No relation of the INSERT target name resolves on the effective path, including temporary relations."]

def Lookup.issue : Lookup → Diagnostic
  | .routine _ => ⟨"postgresql.42883","No matching public routine for the pg_ddl_command field"⟩
  | .relation _ => ⟨"postgresql.42P01","The INSERT target is missing on the first drop record"⟩

def Lookup.report (q : Lookup) : Lean.Json :=
  Lean.Json.mkObj [("kind","event-lookup"),("stage","trigger-firing"),("conditions",Lean.toJson q.conditions),
    ("obligations",Lean.toJson ["Supply the top-level firing, nonempty first-row projection and complete lookup facts for the selected site."]),
    ("eventTriggerInvocation",q.facts),("conditionalFailure",Lean.toJson q.issue.code)]

def Lookup.bound (q : Lookup) (source : String) : Bool :=
  (Lean.Json.parse source).toOption == some (Lean.Json.mkObj
    [("tables",Lean.Json.arr #[]),("eventTriggerInvocation",q.facts)])

end SQLean.PLpgSQL.SourceEntry
