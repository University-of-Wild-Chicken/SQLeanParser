import SQLean.SchemaJson
import SQLean.PLpgSQL.LocalValue
import SQLean.RoutineContract.Checker
import SQLean.RoutineContract.TriggerJson

/-! A data trigger takes no SQL arguments. Its zero-based TG_ARGV instead
comes from the triggering pg_trigger row, whose tgargs contains NUL-terminated
strings. Registration, static body checks and an actual assignment on entry
are separate judgments. -/
namespace SQLean.PLpgSQL.TriggerSite
open Advanced SelectContract
open Lean (Json toJson)
abbrev Site := RoutineContract.TriggerSite

/-- The event and timing bits describe one ordinary per-row firing.
Do not use a registration for another relation, handler or event. -/
private def typeBits (site : Site) : Nat :=
  1 + (if site.timing == "before" then 2 else 0) +
    (if site.operation == "insert" then 4 else if site.operation == "delete" then 8 else 16)

private def oid (n : Nat) := n > 0 && n < 4294967296

def packed (args : List String) : List Nat :=
  args.flatMap fun s => s.toUTF8.toList.map UInt8.toNat ++ [0]

structure Binding where
  triggerOid : Nat
  relationOid : Nat
  functionOid : Nat
  triggerName : Name
  arguments : List String

def Binding.record (r : Routine) (site : Site) (b : Binding) : Json :=
  Json.mkObj [("triggerOid",toJson b.triggerOid),("relationOid",toJson b.relationOid),
    ("functionOid",toJson b.functionOid),("triggerName",toJson b.triggerName),
    ("functionSchema",toJson (r.schema.getD "public")),("functionName",toJson r.name),
    ("schema",toJson site.schema),("table",toJson site.table),("kind","r"),
    ("typeBits",toJson (typeBits site)),("enabled","O"),("internal",toJson false),
    ("nargs",toJson b.arguments.length),("arguments",toJson b.arguments),
    ("bytes",toJson (packed b.arguments))]

def Binding.valid (b : Binding) : Bool :=
  oid b.triggerOid && oid b.relationOid && oid b.functionOid &&
    RoutineContract.exactIdentifier b.triggerName && b.arguments.length ≤ 32767 &&
    b.arguments.all (fun s => !s.toList.contains '\u0000')

def tableInput (catalog : Catalog) (j : Json) (site : Site) : Bool := Id.run do
  let .ok tables := j.getObjVal? "tables" | return false
  let .ok context := j.getObjVal? "triggerInvocation" | return false
  return tables.getArr?.isOk && j == Json.mkObj [("tables",tables),("triggerInvocation",context)] &&
    (RoutineContract.decodeTriggerSite j.compress).toOption == some (some site) &&
    (Advanced.decodeCatalogJson j.compress).toOption == some catalog

def binding? (r : Routine) (site : Site) (j : Json) : Option Binding := do
  let b : Binding := ⟨← (j.getObjValAs? Nat "triggerOid").toOption,
    ← (j.getObjValAs? Nat "relationOid").toOption, ← (j.getObjValAs? Nat "functionOid").toOption,
    ← (j.getObjValAs? String "triggerName").toOption, ← (j.getObjValAs? (List String) "arguments").toOption⟩
  guard (b.valid && j == b.record r site)
  return b

/-- All statements before the integer assignment are plain text reads
of the unshadowed trigger array. A slot outside its extent yields NULL.
The normalized body retains the whole remainder, including RETURNs. -/
private def argument? (e : Advanced.Expr) : Option Nat := do
  let .subscript (.column none "tg_argv" none) [.index (.literal (.int k))] := e | none
  guard (k ≤ 2147483647)
  return k

private def localScalar (d : PLLocalDecl) (t : DataType) : Bool :=
  d.type == t && !d.notNull && !d.constant && RoutineContract.exactIdentifier d.name &&
    !["tg_argv","new","old","found"].contains d.name

private def declarations? : List PLDeclaration → Option (Nat × List PLDeclaration)
  | [.scalar d] => do
    guard (localScalar d ⟨.int,[]⟩)
    let e ← d.initializer
    let k ← argument? e
    return (k,[.scalar {d with initializer := some (.cast e d.type)}])
  | .scalar d :: ds => do
    guard (localScalar d ⟨.text,[]⟩ && (d.initializer.bind argument?).isSome)
    let (k,rest) ← declarations? ds
    return (k,.scalar d :: rest)
  | _ => none

private def field (ctx : Context) (n : Name) : Bool :=
  (writableTarget ctx ctx.entryLocals "new" (some n)).toOption == some ⟨.int32,true⟩

structure Conversion where
  index : Nat
  destination : String
  normalized : PLProgram

/-- PG16 has no text-to-int4 assignment cast. Its PL/pgSQL I/O fallback
uses the same int4 input as an explicit cast from a typed text datum.
This is not the case for Boolean input, handled separately below. -/
def conversion? (ctx : Context) : PLProgram → Option Conversion
  | .declared ds body .done => do
    let (k,decls) ← declarations? ds
    return ⟨k,"declaration",.declared decls body .done⟩
  | .assignField "new" n e next => do
    guard (field ctx n)
    let k ← argument? e
    return ⟨k,"new." ++ n,.assignField "new" n (.cast e ⟨.int,[]⟩) next⟩
  | _ => none

private def eligible (r : Routine) (site : Site) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty &&
    (r.result matches .scalar _) && RoutineContract.triggerKind? r == some .data &&
    site.valid && site.rowLevel && ["insert","update"].contains site.operation &&
    site.oldTable.isNone && site.newTable.isNone

structure Review (catalog : Catalog) (r : Routine) (site : Site) where
  header : eligible r site = true
  body : PLProgram
  source : r.body = .plpgsql body
  context : Context
  entry : RoutineContract.triggerContext? r catalog site = some context
  conversion : Conversion
  assignment : conversion? context body = some conversion
  noAssignmentCast : RoutineContract.sqlResultAssignable .text .int32 = false
  typed : RoutineContract.TriggerCertificate .basicV37 catalog
    {r with body := .plpgsql conversion.normalized} site

private def review? (catalog : Catalog) (r : Routine) (site : Site) : Option (Review catalog r site) := do
  if h : eligible r site = true then
    match lang : r.body with
    | .plpgsql body =>
      match ctx : RoutineContract.triggerContext? r catalog site with
      | some context =>
        match assigned : conversion? context body with
        | some step =>
          let typed ← (RoutineContract.checkTrigger .basicV37 catalog
            {r with body := .plpgsql step.normalized} site).toOption
          return ⟨h,body,lang,context,ctx,step,assigned,by decide,typed⟩
        | _ => none
      | _ => none
    | _ => none
  else none

inductive Input (args : List String) (k : Nat) : Option String → Prop where
  | missing (absent : args[k]? = none) : Input args k none
  | accepted (read : args[k]? = some raw) (input : LiteralInput.classify .int32 raw = .accepted) :
      Input args k none
  | refused (read : args[k]? = some raw) (input : LiteralInput.classify .int32 raw = .refused code) :
      Input args k (some code)

private def input? (args : List String) (k : Nat) : Option {code // Input args k code} :=
  match read : args[k]? with
  | none => some ⟨none,.missing read⟩
  | some s =>
    match input : LiteralInput.classify .int32 s with
    | .accepted => some ⟨none,.accepted read input⟩
    | .refused code => some ⟨some code,.refused read input⟩
    | .outside => none

inductive Result where
  | conditional (step : Conversion)
  | bound (step : Conversion) (b : Binding) (code : Option String)
  | boolean (column : Name)

inductive Derivation (catalog : Catalog) (r : Routine) (site : Site) (j : Json) : Result → Prop where
  | pending (c : Review catalog r site) (tables : tableInput catalog j site = true) :
      Derivation catalog r site j (.conditional c.conversion)
  | supplied {b : Binding} (c : Review catalog r site) (tables : tableInput catalog base site = true)
      (valid : b.valid = true) (exact : (j == base.setObjVal! "triggerBinding" (b.record r site)) = true)
      (input : Input b.arguments c.conversion.index code) :
      Derivation catalog r site j (.bound c.conversion b code)
  | boolean (header : eligible r site = true) (tables : tableInput catalog j site = true)
      (source : r.body = .plpgsql (.assignField "new" n (.literal (.bool value)) next))
      (entry : RoutineContract.triggerContext? r catalog site = some ctx) (target : field ctx n = true)
      (input : LocalValue.BadIntegerInput value) :
      Derivation catalog r site j (.boolean n)

def check? (catalog : Catalog) (r : Routine) (site : Site) (j : Json) :
    Option {o // Derivation catalog r site j o} := do
  if valid : tableInput catalog j site = true then
    match src : r.body with
    | .plpgsql (.assignField "new" n (.literal (.bool b)) _) =>
      match ctx : RoutineContract.triggerContext? r catalog site with
      | some context =>
        if h : eligible r site = true ∧ field context n = true ∧
            LiteralInput.classify .int32 (if b then "t" else "f") = .refused "22P02" then
          return ⟨.boolean n,.boolean h.1 valid src ctx h.2.1 ⟨by decide,h.2.2⟩⟩
        none
      | _ => none
    | _ =>
      let c ← review? catalog r site
      return ⟨_,.pending c valid⟩
  else
    let c ← review? catalog r site
    let b ← binding? r site (← (j.getObjVal? "triggerBinding").toOption)
    let base := Json.mkObj [("tables",← (j.getObjVal? "tables").toOption),
      ("triggerInvocation",← (j.getObjVal? "triggerInvocation").toOption)]
    if valid : tableInput catalog base site = true ∧ b.valid = true ∧
        (j == base.setObjVal! "triggerBinding" (b.record r site)) = true then
      let code ← input? b.arguments c.conversion.index
      return ⟨_,.supplied c valid.1 valid.2.1 valid.2.2 code.property⟩
    none

def conditions := [
  "The installed function and ordinary relation match the supplied firing. Stock PostgreSQL 16.15 assignment casts and text output apply. The firing is reached without interfering hooks.",
  "For TG_ARGV the supplied pg_trigger row identifies this handler and relation in the UTF-8 database. The argument order, byte string and count describe the actual invocation. Row constraints, other triggers and later effects are external."]

def Result.issue : Result → Option Diagnostic
  | .boolean _ => some ⟨"postgresql.22P02","Boolean output is not valid int4 input for the NEW field"⟩
  | .bound _ _ (some code) => some ⟨"postgresql." ++ code,"Trigger argument failed int4 input on assignment"⟩
  | _ => none

def Result.fields : Result → List (String × Json)
  | .conditional step =>
    [("staticContract",Json.mkObj [("kind","trigger-argument"),("stage","trigger-firing"),
      ("index",toJson step.index),("destination",toJson step.destination),("type","integer"),
      ("conditions",toJson ["The firing descriptor and the body with explicit int4 input have been checked."]),
      ("obligations",toJson ["Supply triggerBinding for the installed handler. An absent argument is SQL NULL. A present argument must pass int4 input."])])]
  | .boolean name => [("controlStage","trigger-firing"),("controlRule","boolean-field-input"),
      ("destination",toJson ("new." ++ name))]
  | .bound step b _ =>
    [("controlStage","trigger-firing"),("controlRule","trigger-argument-input"),
      ("triggerOid",toJson b.triggerOid),("argumentIndex",toJson step.index),
      ("argumentMissing",toJson b.arguments[step.index]?.isNone),("destination",toJson step.destination)]

/- A firing determines TG_OP, TG_WHEN and TG_LEVEL. In a branch-only
body their values cannot have been shadowed or assigned. Requiring a
Compiled proof for all branches preserves ordinary body checking. -/
private def variable? (site : Site) : Name → Option String
  | "tg_op" => some site.operation.toUpper
  | "tg_when" => some site.timing.toUpper
  | "tg_level" => some (if site.rowLevel then "ROW" else "STATEMENT")
  | _ => none

private def predicate? (site : Site) : Advanced.Expr → Option Bool
  | .binary .eq (.column none n none) (.literal (.text value)) =>
    return (← variable? site n) == value
  | .binary .ne (.column none n none) (.literal (.text value)) =>
    return (← variable? site n) != value
  | .binary .and l r => return (← predicate? site l) && (← predicate? site r)
  | .binary .or l r => return (← predicate? site l) || (← predicate? site r)
  | .unary .not e => return !(← predicate? site e)
  | _ => none

private def imageReturn : Advanced.Expr → Bool
  | .column none "new" none | .column none "old" none | .null => true
  | _ => false

inductive Reaches (site : Site) : PLProgram → Bool → Prop where
  | endBlock : Reaches site .done false
  | skip (cont : Reaches site next x) : Reaches site (.skip next) x
  | returned (image : imageReturn e = true) : Reaches site (.returnValue e .done) true
  | selected (condition : predicate? site testExpr = some b)
      (taken : Reaches site (if b then yes else no) true) :
      Reaches site (.branch testExpr yes no next) true
  | resumeAfter (condition : predicate? site testExpr = some b)
      (taken : Reaches site (if b then yes else no) false) (cont : Reaches site next x) :
      Reaches site (.branch testExpr yes no next) x

private def reaches? (site : Site) : Nat → (p : PLProgram) → Option {x // Reaches site p x}
  | 0,_ => none
  | _+1,.done => some ⟨false,.endBlock⟩
  | n+1,.skip next => do
    let rest ← reaches? site n next
    return ⟨rest.val,.skip rest.property⟩
  | _+1,.returnValue e .done =>
    if ok : imageReturn e = true then some ⟨true,.returned ok⟩ else none
  | n+1,.branch testExpr yes no next => do
    match test : predicate? site testExpr with
    | none => none
    | some b =>
      let ⟨selected,inside⟩ ← reaches? site n (if b then yes else no)
      match h : selected with
      | true => return ⟨true,.selected test (by rw [h] at inside; exact inside)⟩
      | false =>
        let rest ← reaches? site n next
        return ⟨rest.val,.resumeAfter test (by rw [h] at inside; exact inside) rest.property⟩
  | _,_ => none

structure Path (catalog : Catalog) (r : Routine) (site : Site) (j : Json) where
  metadata : tableInput catalog j site = true
  arguments : r.arguments = []
  header : RoutineContract.headerSupported r = true
  plain : r.properties = []
  scalar : (r.result matches .scalar _) = true
  context : Context
  firing : RoutineContract.triggerContext? r catalog site = some context
  block : PLProgram
  source : r.body = .plpgsql block
  valid : WellFormedEnvironment catalog (RoutineContract.parameters r)
  collations : CollationEnvironment .basicV37 catalog
  supported : SupportedEnvironment catalog (RoutineContract.parameters r)
  typed : Compiled .basicV37 context context.entryLocals block
  returned : Bool
  execution : Reaches site block returned

def path? (catalog : Catalog) (r : Routine) (site : Site) (j : Json) : Option (Path catalog r site j) := do
  if h : tableInput catalog j site = true ∧ r.arguments.isEmpty = true ∧ RoutineContract.headerSupported r = true ∧
      r.properties.isEmpty = true ∧ (r.result matches .scalar _) = true then
    match source : r.body, firing : RoutineContract.triggerContext? r catalog site with
    | .plpgsql block, some ctx =>
      let env ← (checkEnvironment .basicV37 catalog (RoutineContract.parameters r)).toOption
      let compiled ← (checkCompiled .basicV37 ctx 1024 ctx.entryLocals block).toOption
      let result ← reaches? site 128 block
      return ⟨h.1,by simpa using h.2.1,h.2.2.1,by simpa using h.2.2.2.1,h.2.2.2.2,
        ctx,firing,block,source,env.down.wellFormed,env.down.collations,env.down.supported,
        compiled.down,result.val,result.property⟩
    | _,_ => none
  else none

def Path.fields {catalog r site j} (c : Path catalog r site j) : List (String × Json) :=
  [("controlStage","trigger-firing"),("controlRule","trigger-site-branch"),
   ("triggerOperation",toJson site.operation),("triggerLevel",toJson (if site.rowLevel then "row" else "statement")),
   ("reachedReturn",toJson c.returned)]

/- Without a site a trigger's NEW descriptor is unknown. The following
projection records a compatible typing of a NEW update or a
NULL-guarded default. It never asserts that a relation with those fields exists. -/
inductive Family where | integer | text
  deriving BEq, Inhabited

def Family.base : Family → ScalarType
  | .integer => .int32
  | .text => .text

structure Demand where
  target : Name
  family : Family
  reads : List Name

private def userField (n : Name) : Bool :=
  RoutineContract.exactIdentifier n && !["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n

private def terms? (kind : Family) : Advanced.Expr → Option (List Name)
  | .column (some "new") n none => do
    guard (userField n)
    return [n]
  | .column none "tg_op" none | .literal (.text _) | .cast (.literal (.text _)) ⟨.text,[]⟩ => do
    guard (kind == .text)
    return []
  | .literal (.int k) => do
    guard (kind == .integer && k ≤ 2147483647)
    return []
  | .binary op l r => do
    guard (kind == .integer && [BinOp.add,.sub,.mul].contains op)
    return (← terms? kind l) ++ (← terms? kind r)
  | .concat l r => do
    guard (kind == .text)
    return (← terms? kind l) ++ (← terms? kind r)
  | _ => none

private def demands? : PLProgram → Option (List Demand)
  | .returnValue (.column none "new" none) .done => some []
  | .declared [.recordVar localName] body .done => do
    guard (RoutineContract.exactIdentifier localName && !["new","old","tg_op"].contains localName)
    demands? body
  | .branch (.isNull (.column (some "new") read none) false)
      (.assignField "new" n expr .done) .done next => do
    guard (read == n && userField n)
    let d ← [Family.integer,.text].findSome? fun k => do
      pure (⟨n,k,read :: (← terms? k expr)⟩ : Demand)
    return d :: (← demands? next)
  | .assignField "new" n expr next => do
    guard (userField n)
    let d ← [Family.integer,.text].findSome? fun k => do
      pure (⟨n,k,← terms? k expr⟩ : Demand)
    return d :: (← demands? next)
  | _ => none

private def coherent (ds : List Demand) : Bool :=
  !ds.isEmpty && ds.all fun d => ds.all fun other =>
    d.family == other.family || !(d.target :: d.reads).any (other.target :: other.reads).contains

structure Projection (r : Routine) where
  header : RoutineContract.headerSupported r = true
  trigger : RoutineContract.triggerKind? r = some .data
  block : PLProgram
  source : r.body = .plpgsql block
  demands : List Demand
  shape : demands? block = some demands
  consistent : coherent demands = true

def projection? (r : Routine) : Option (Projection r) := do
  guard (r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty && (r.result matches .scalar _))
  if ok : RoutineContract.headerSupported r = true ∧ RoutineContract.triggerKind? r = some .data then
    match source : r.body with
    | .plpgsql block =>
      match typed : demands? block with
      | some ds =>
        if good : coherent ds = true then return ⟨ok.1,ok.2,block,source,ds,typed,good⟩
        none
      | none => none
    | _ => none
  else none

def realizes (ctx : Context) (d : Demand) : Bool :=
  (writableTarget ctx ctx.entryLocals "new" (some d.target)).toOption == some ⟨d.family.base,true⟩ &&
    d.reads.all fun n => (ctx.records.lookup "new").any fun fields =>
      fields.any fun col => col.name == n && col.type.base == d.family.base

/-- The supplied site has to type the original block itself. Satisfying
the list in isolation is not a substitute for a trigger certificate. -/
theorem Projection.replay {r p catalog site caller} (q : Projection r)
    (c : RoutineContract.TriggerCertificate p catalog r site caller)
    (fields : q.demands.all (realizes c.context) = true) :
    Compiled p c.context c.context.entryLocals q.block ∧
    ∀ d ∈ q.demands, realizes c.context d = true := by
  have equal : q.block = c.block := by
    have h := q.source.symm.trans c.language
    injection h
  rw [equal]
  exact ⟨c.statements,List.all_eq_true.mp fields⟩

def Projection.report {r} (q : Projection r) : Json :=
  Json.mkObj [("kind","trigger-fields"),("stage","trigger-descriptor"),
    ("assignments",toJson (q.demands.map fun d => Json.mkObj [
      ("field",toJson d.target),("type",toJson (if d.family == .text then "text" else "integer")),
      ("reads",toJson d.reads)])),
    ("conditions",toJson ["One compatible typing of the NEW assignments under stock integer and text operators. Actual values, overflow and row effects are external."]),
    ("obligations",toJson ["Supply the firing site and relation. Recheck the body and each writable target and source field against its descriptor."])]

def projectedFields {r p catalog site caller}
    (c : RoutineContract.TriggerCertificate p catalog r site caller) : List (String × Json) :=
  match projection? r with
  | none => []
  | some q =>
    if fields : q.demands.all (realizes c.context) = true then
      have _ := q.replay c fields
      [("checkedTriggerFields",q.report)]
    else []
end SQLean.PLpgSQL.TriggerSite
