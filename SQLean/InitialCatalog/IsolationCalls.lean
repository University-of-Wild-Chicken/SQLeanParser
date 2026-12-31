import SQLean.RoutineContract.InitialFamilyRegistration

/-!
PostgreSQL 16 call analysis for notifications, advisory locks and publication
membership. Keep the void result OID and the range function's OUT columns.
Describing a query does not acquire locks, send notices or open a publication.
Quoted SQL uses the same query judgment for every command in the stored text.
-/
namespace SQLean.InitialCatalog.IsolationCalls
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-isolation-calls-v0.1"

inductive TypeId where
  | int4 | int8 | bool | text | float8 | void | regclass | oid | int2vector | nodeTree
  deriving DecidableEq, Repr

def TypeId.oidValue : TypeId → Nat
  | .int4 => 23 | .int8 => 20 | .bool => 16 | .text => 25 | .float8 => 701 | .void => 2278
  | .regclass => 2205 | .oid => 26 | .int2vector => 22 | .nodeTree => 194

def TypeId.label : TypeId → String
  | .int4 => "int32" | .int8 => "bigint" | .bool => "bool" | .text => "text"
  | .float8 => "double precision" | .void => "void" | .regclass => "regclass"
  | .oid => "oid" | .int2vector => "int2vector" | .nodeTree => "pg_node_tree"

structure Field where
  name : Name
  type : TypeId
  nullable : Bool := true
  deriving DecidableEq, Repr

def Field.json (f : Field) : Json :=
  Json.mkObj [("name",toJson f.name),("type",toJson f.type.label),("nullable",toJson f.nullable)]

/-- Actual types before coercion. 705 is an undecorated string literal.
The native check verifies pg_proc identities and formal types independently. -/
structure Call where
  oid : Nat
  inputs : List Nat
  deriving DecidableEq, Repr, Lean.ToJson

structure Range where
  call : Call
  name : Name
  fields : List Field
  deriving DecidableEq, Repr

structure Plan where
  ranges : List Range
  calls : List Call
  output : List Field
  deriving DecidableEq, Repr

private def int4Literal : Advanced.Expr → Bool
  | .literal (.int n) | .unary .neg (.literal (.int n)) => n ≤ 2147483647
  | _ => false

private def stringLiteral : Advanced.Expr → Bool
  | .literal (.text t) => !t.toList.contains '\u0000'
  | _ => false

/-- Variadic text arguments are individually coerced before packaging.
The four OUT fields belong to the one record, not to four separate calls. -/
private def range? (src : Advanced.From) : Option Range := do
  let .rangeFunction (.call path args) alias names _ false := src | none
  let name ← builtinName path
  guard (alias.all TableNamespace.idOK && names.all TableNamespace.idOK)
  let rel := alias.getD name
  let (call,fields) ← match name with
    | "generate_series" => do
      guard (args.all int4Literal && (args.length == 2 || args.length == 3))
      let oid := if args.length == 2 then 1067 else 1066
      pure (Call.mk oid (List.replicate args.length 23),[Field.mk rel .int4 false])
    | "pg_get_publication_tables" => do
      guard (!args.isEmpty && args.length ≤ 100 && args.all stringLiteral)
      pure (Call.mk 6119 (List.replicate args.length 705),
        [Field.mk "pubid" .oid true,⟨"relid",.oid,true⟩,
         ⟨"attrs",.int2vector,true⟩,⟨"qual",.nodeTree,true⟩])
    | _ => none
  guard (names.length ≤ fields.length)
  return ⟨call,rel,fields.mapIdx fun i f => {f with name := names[i]?.getD f.name}⟩

private def sources? : Option Advanced.From → Option (List Range)
  | none => some []
  | some (.join .cross a b .none)
  | some (.join .cross a b .comma) => do
    let l ← range? a
    let r ← range? b
    guard (l.name != r.name)
    return [l,r]
  | some src => return [← range? src]

private def lookup? (rs : List Range) (e : Advanced.Expr) : Option Field := do
  let .column qualifier name none := e | none
  let rows := rs.filter fun r => qualifier.all (· == r.name)
  let [f] := (rows.flatMap (·.fields)).filter (·.name == name) | none
  return f

private def integer? (rs : List Range) (params : List Nat) (e : Advanced.Expr) : Option Field := do
  if int4Literal e then return ⟨"?column?",.int4,false⟩
  if let .parameter (.numbered i) := e then
    guard (0 < i && params[i-1]? == some 23)
    return ⟨"?column?",.int4,true⟩
  let f ← lookup? rs e
  guard (f.type == .int4)
  return f

private def regclassType (t : Advanced.DataType) : Bool :=
  match t with
  | ⟨.named ns "regclass",[]⟩ => ns.all (· == "pg_catalog")
  | _ => false

private def regclassKey (e : Advanced.Expr) : Bool := Id.run do
  let .cast (.cast (.literal (.text raw)) reg) target := e | return false
  unless regclassType reg do return false
  match target with
  | ⟨.named ns "int8",[]⟩ => unless ns.all (· == "pg_catalog") do return false
  | ⟨.bigInt,[]⟩ => pure ()
  | _ => return false
  -- Restrict regclassin to short unquoted, lower-case bootstrap names.
  let some rel := builtinName (raw.splitOn ".") | return false
  return TableNamespace.idOK rel && relationNames.contains rel &&
    rel.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_')

/-- The one-key overload widens int4 to int8, while the two-key overload
requires two int4s. A regclass key has its own explicit int8 conversion. -/
private def lock? (rs : List Range) (params : List Nat) (name : Name)
    (args : List Advanced.Expr) : Option Call := do
  let (one,two) ← match name with
    | "pg_advisory_lock" => some (2880,2886)
    | "pg_advisory_lock_shared" => some (2881,2887)
    | "pg_advisory_xact_lock" => some (3089,3093)
    | "pg_advisory_xact_lock_shared" => some (3090,3094)
    | _ => none
  match args with
  | [e] =>
    if regclassKey e then return ⟨one,[20]⟩
    let _ ← integer? rs params e
    return ⟨one,[23]⟩
  | [a,b] =>
    let _ ← integer? rs params a
    let _ ← integer? rs params b
    return ⟨two,[23,23]⟩
  | _ => none

private structure Target where
  column : Field
  calls : List Call
  aggregate : Bool := false

private def target? (rs : List Range) (params : List Nat) (e : Advanced.Expr) : Option Target := do
  match e with
  | .call path args =>
    let name ← builtinName path
    let call ← lock? rs params name args
    return ⟨⟨name,.void,true⟩,[call],false⟩
  | .binary .gt (.call path []) rhs =>
    guard (builtinName path == some "pg_notification_queue_usage")
    let _ ← integer? rs params rhs
    -- The comparison widens its right operand to float8.
    return ⟨⟨"?column?",.bool,true⟩,[⟨3296,[]⟩],false⟩
  | .aggregate .count (.call path [channel,.cast arg ⟨.text,[]⟩]) false =>
    guard (builtinName path == some "pg_notify" && stringLiteral channel)
    let _ ← integer? rs params arg
    return ⟨⟨"count",.int8,false⟩,[⟨3036,[705,25]⟩,⟨2147,[2278]⟩],true⟩
  | .cast (.call agg [.call fn [.cast arg ⟨.text,[]⟩]]) ⟨.text,[]⟩ =>
    guard (builtinName agg == some "array_agg" && builtinName fn == some "md5")
    let _ ← integer? rs params arg
    -- text selects md5(text) and array_agg(anynonarray) yields text[].
    return ⟨⟨"array_agg",.text,true⟩,[⟨2311,[25]⟩,⟨2335,[25]⟩],true⟩
  | .cast arg t =>
    guard (regclassType t)
    let f ← lookup? rs arg
    guard (f.type == .oid)
    return ⟨{f with type := .regclass},[],false⟩
  | _ => return ⟨← integer? rs params e,[],false⟩

def analyze? (params : List Nat) (q : Advanced.Query) : Option Plan := do
  let ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,sort,none,none,[],false⟩ := q | none
  guard (!items.isEmpty && items.length ≤ 1664)
  let rs ← sources? src
  let targets ← items.mapM fun item => do
    let .expression e alias := item | none
    guard (alias.all TableNamespace.idOK)
    let t ← target? rs params e
    return {t with column := {t.column with name := alias.getD t.column.name}}
  guard (items.length == 1 || !targets.any (·.aggregate))
  let output := targets.map (·.column)
  for key in sort do
    let ⟨.column none name none,.basic _,_⟩ := key | none
    let [f] := output.filter (·.name == name) | none
    guard (f.type != .void)
  return ⟨rs,targets.flatMap (·.calls),output⟩

/-- Plain integer projections are useful as the last SELECT in a function,
but do not supply a separate static contract by themselves. -/
def Plan.applies (p : Plan) : Bool :=
  !p.calls.isEmpty || p.ranges.any (·.call.oid == 6119)

/-- Parse every command of the exact AS literal and require the same sequence
of queries as the outer routine AST. Only the last projection supplies the
function result. Intermediate void calls still require complete typing. -/
def bodyPlans? (r : Routine) (params : List Nat) (result : Nat) (text : String) :
    Option (List Plan) := do
  let .quoted commands := r.body | none
  let parsed ← (PostgresScript.parse text).toOption
  let queries ← parsed.statements.mapM fun item => do
    let .query q := item.ast | none
    guard item.reduction.isNone
    return q
  guard (commands == queries.map Advanced.WithBody.query)
  let plans ← queries.mapM (analyze? params)
  guard (plans.any Plan.applies)
  let last ← plans.getLast?
  let [field] := last.output | none
  guard (field.type.oidValue == result)
  return plans

open LanguageRoutineContract in
structure Installation (r : Routine) where
  header : RoutineDeclaration
  inputs : List Nat
  result : Nat
  plans : List Plan
  registration : Registered (creation? header) header
    (fun stored => bodyPlans? r inputs result stored = some plans)
  inputAgreement : registration.certificate.row.args = inputs
  outputAgreement : registration.certificate.row.result = result
  validated : bodyPlans? r inputs result registration.certificate.row.source = some plans

/-- The parameter and return OIDs used to analyze the SQL commands come
from the very pg_proc row carrying their stored body. -/
theorem Installation.storedBody {r} (i : Installation r) :
    let row := i.registration.certificate.row
    bodyPlans? r row.args row.result row.source = some i.plans := by
  dsimp only
  rw [i.inputAgreement,i.outputAgreement]
  exact i.validated

open LanguageRoutineContract in
def install? (source : String) (r : Routine) : Option (Installation r) := do
  let d ← Advanced.quotedRoutineHeader? source
  guard (RoutineContract.InitialFamilyRegistration.agrees r d && r.name == d.name &&
    d.languages == ["sql"] && !d.isWindow)
  let s ← creation? d
  let .ok (inputs,result,false) := signature s d | none
  let text ← PostgresScript.quotedBody? source
  match checked : bodyPlans? r inputs result text with
  | none => none
  | some plans =>
    let reg ← (checkWithBody (creation? d) d [] 1024
      (fun stored => bodyPlans? r inputs result stored = some plans)
      (fun stored => if same : stored = text then some ⟨same.symm ▸ checked⟩ else none)).toOption
    let row := reg.certificate.row
    guard (row.schema == "public" && row.language == 14 && reg.certificate.lang.validator == 2248 &&
      reg.before.checkFunctionBodies && !row.setResult)
    if same : row.source = text then
      if ins : row.args = inputs then
        if out : row.result = result then
          return ⟨d,inputs,result,plans,reg,ins,out,by rw [same]; exact checked⟩
    none

inductive Decision where
  | projection (plan : Plan)
  | definition (row : LanguageRoutineContract.ProcRow) (plans : List Plan)
  | missing (callee : Name)

private def definition? (source : String) (r : Routine) : Option Decision := do
  guard (r.schema.all (· == "public") && r.defaults.isEmpty && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty && r.arguments.length ≤ 100 &&
    r.arguments.all (fun a => a.mode == .input && a.name.isNone && a.type == ⟨.int,[]⟩))
  match r.body with
  | .quoted _ =>
    guard ((r.result matches .scalar _) &&
      (r.properties.isEmpty || r.properties == [.parallelSafety "safe"]))
    let i ← install? source r
    return .definition i.registration.certificate.row i.plans
  | .directReturn (.binary .add (.call path []) operand) =>
    -- The left call has no arguments. Resolve it before inferring the
    -- operator or assigning the return value, after checking the header.
    guard (r.arguments.isEmpty && r.properties.isEmpty && r.result == .scalar ⟨.int,[]⟩ &&
      int4Literal operand && path.getLast? != some r.name)
    let d := PostgresScript.inlineHeader r
    let s ← creation? d
    let _ ← (LanguageRoutineContract.checkBuiltinAccess (some s) r).toOption
    let .ok ([],23,false) := LanguageRoutineContract.signature s d | none
    let some (.noRoutine n) := QueryLookup.callFailure path [] false | none
    return .missing n
  | _ => none

def evaluate (source : String) (stmt : Advanced.Statement) : Option Decision := do
  let result ← match stmt with
    | .query q => do
      let plan ← analyze? [] q
      guard plan.applies
      return Decision.projection plan
    | .routine r => definition? source r
    | _ => none
  let parsed ← (PostgresScript.parse source).toOption
  let [item] := parsed.statements | none
  guard (item.ast == stmt && item.reduction.isNone)
  let .ok none := item.rawCheck | none
  return result

structure Certificate (source : String) (stmt : Advanced.Statement) where
  decision : Decision
  checked : evaluate source stmt = some decision

def check? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) :=
  match h : evaluate source stmt with
  | some d => some ⟨d,h⟩
  | none => none

variable {source : String} {stmt : Advanced.Statement}

theorem Certificate.unique (a b : Certificate source stmt) : a.decision = b.decision :=
  Option.some.inj (a.checked.symm.trans b.checked)

theorem Certificate.missingNotInstalled (a b : Certificate source stmt) {name}
    (absent : a.decision = .missing name) (row plans) :
    b.decision ≠ .definition row plans := by
  rw [b.unique a,absent]
  intro h
  cases h

def Certificate.issue (c : Certificate source stmt) : Option Diagnostic :=
  match c.decision with
  | .missing name => some ⟨"postgresql.42883","No visible function " ++ name ++ "()"⟩
  | _ => none

def Certificate.unchanged (c : Certificate source stmt) : Bool :=
  c.decision matches .projection _

def Certificate.fields (c : Certificate source stmt) : List Field :=
  match c.decision with
  | .projection p => p.output
  | _ => []

def Certificate.columns (c : Certificate source stmt) := c.fields.map Field.json

def Certificate.collations (c : Certificate source stmt) : List (Option String) :=
  c.fields.map fun f => if f.type == .text then some "default" else none

def Certificate.conditions (c : Certificate source stmt) : List String :=
  (if c.unchanged then
    ["Standalone PostgreSQL 16.15 query with stock pg_catalog functions, types, operators and casts, empty public schema and default search path."]
   else creationConditions) ++
  ["Only analysis is certified. Invocation, publication existence and membership, lock acquisition, notification delivery and other runtime effects remain external."]

private def describe (f : Field) := f.json.setObjVal! "oid" (toJson f.type.oidValue)

def Plan.json (p : Plan) : Json :=
  Json.mkObj [
    ("ranges",toJson (p.ranges.map fun r => Json.mkObj [
      ("call",toJson r.call),("name",toJson r.name),("fields",toJson (r.fields.map describe))])),
    ("calls",toJson p.calls),("output",toJson (p.output.map describe))]

def Certificate.json (c : Certificate source stmt) : Json :=
  match c.decision with
  | .projection p => Json.mkObj [("stage","query-analysis"),("queries",toJson [p.json])]
  | .missing n => Json.mkObj [("stage","sql-creation"),("missingFunction",toJson n)]
  | .definition row plans => Json.mkObj [
      ("stage","sql-creation"),("queries",toJson (plans.map Plan.json)),
      ("registration",Json.mkObj [("schema",toJson row.schema),("name",toJson row.name),
        ("inputs",toJson row.args),("result",toJson row.result),("parallel",toJson row.parallelSafety),
        ("source",toJson row.source)])]

end SQLean.InitialCatalog.IsolationCalls
