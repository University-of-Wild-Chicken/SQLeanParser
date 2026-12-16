import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.CommandArguments
import SQLean.ExplainContract
import SQLean.SessionGucContract.Checker

/-! Entry at a dynamic query with a concrete command. The caller supplies
the evaluated arguments, never a plan, row count or function result. SPI
sees a fresh SQL namespace. A dropped anonymous row, a null column in a
returned row and an empty cursor all have different consequences. -/
namespace SQLean.PLpgSQL.CursorEntry
open Advanced SelectContract
open Lean (Json toJson)

private def identifier (n : Name) :=
  localNameValid n && !n.startsWith "$" && !["sqlstate","sqlerrm","found"].contains n

private def scalar (n : Name) (t : Advanced.TypeName) : PLDeclaration :=
  .scalar {name := n, type := ⟨t,[]⟩}

private def ref (n : Name) := Advanced.Expr.column none n none

private def scan (setting : String) := GucCommand.set .implicit "enable_seqscan" (some setting)
private def bitmap (setting : String) := GucCommand.assign .implicit ["enable_bitmapscan"] (.values [.text setting])

/-- Combine the two stock projections into the same active-transaction
image. Each SET consumes the preceding certificate's successor. -/
private def plannerState? : Option SessionGucContract.State := do
  let first ← InitialCatalog.settings (scan "on")
  let second ← InitialCatalog.settings (bitmap "on")
  let entry ← second.entries.find? (·.name == "enable_bitmapscan")
  return {first with phase := "active", entries := entry :: first.entries}

structure Settings (a b : String) where
  state : SessionGucContract.State
  projected : plannerState? = some state
  first : SessionGucContract.Certificate state (scan a)
  second : SessionGucContract.Certificate first.output.state (bitmap b)

private def settings? (a b : String) : Option (Settings a b) := do
  guard (["on","off"].contains a && ["on","off"].contains b)
  match h : plannerState? with
  | none => none
  | some s =>
    let first ← (SessionGucContract.check s (scan a)).toOption
    let second ← (SessionGucContract.check first.output.state (bitmap b)).toOption
    return ⟨s,h,first,second⟩

inductive Site where
  | discard
  | cursor (decls : List PLDeclaration) (line : Name) (body after : PLProgram)
  | jsonPlan
  | projected (seq bitmap : String) (checked : Settings seq bitmap)
  | drop (name : Name) (skip answer : Bool)

structure Plan where
  program : PLProgram
  site : Site
  command : Option String
  flag : Option (Name × Option Bool)

private def normalized (a : RoutineArgument) : RoutineArgument :=
  if a.type == ⟨.named none "bool",[]⟩ then {a with type := ⟨.bool,[]⟩} else a

private def safeDecl (d : PLDeclaration) : Bool :=
  match d with
  | .scalar v =>
    identifier v.name && !v.constant && !v.notNull && v.type.modifiers.isEmpty &&
      match v.type.name,v.initializer with
      | .text, none | .json, none | .jsonb, none | .array .text, none => true
      | .text, some (.literal (.text "")) | .named none "bool",some (.literal (.bool true)) => true
      | .jsonb, some (.cast (.literal (.text "[]")) ⟨.jsonb,[]⟩) => true
      | _,_ => false
  | _ => false

private def input? (schema : String) (r : Routine) (program : PLProgram) :
    Option (Site × Advanced.Expr × Option (Name × Option Bool)) := do
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]))
  let a :: rest := r.arguments | none
  guard (a.type == ⟨.text,[]⟩ && a.mode == .input)
  let raw := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  let flag ← match rest,raw with
    | [],[_] => some none
    | [⟨some n,t,.input⟩],[_,v] => do
      guard (t == ⟨.named none "bool",[]⟩ || t == ⟨.bool,[]⟩)
      let .flag f ← InvocationFlow.decodeValue ⟨.bool,[]⟩ v | none
      pure (some (n,f))
    | _,_ => none
  let names := (r.arguments.filterMap (·.name)) ++ (match r.result with
    | .table cols => cols.map Prod.fst | _ => [])
  guard (names.all identifier && names.Nodup)
  if let .sqlStatement (.setting cmd)
      (.sqlStatement (.setting other) (.executeSQL (.runtime e) [] .returnRows .done)) := program then
    guard (flag.isNone && r.properties.isEmpty &&
      obj.get? "plpgsqlPlannerSettings" == some (Json.mkObj [("phase","active"),
        ("enable_seqscan","on"),("enable_bitmapscan","on"),("stock",toJson true)]))
    let .set .implicit "enable_seqscan" (some x) := cmd | none
    let .assign .implicit ["enable_bitmapscan"] (.values [.text y]) := other | none
    return (.projected x y (← settings? x y), e, none)
  guard ((obj.get? "plpgsqlPlannerSettings").isNone)
  match program with
  | .executeSQL (.runtime e) [] .discard .done =>
    guard (r.result == .voidFunction && flag.isNone &&
      (r.properties.isEmpty || r.properties == [.volatility "volatile"]))
    return (.discard,e,none)
  | .declared ds (.forExecute none [line] (.runtime e) [] loop after) .done =>
    let locals := ds.filterMap fun d => match d with | .scalar v => some v.name | _ => none
    guard (r.properties.isEmpty && ds.all safeDecl && (locals ++ names).Nodup &&
      ds.any (fun d => d == scalar line .text || d == scalar line .json))
    return (.cursor ds line loop after,e,flag)
  | .declared _ (.executeSQL (.runtime e) ..) .done =>
    let _ ← Initial.planTraversal? r program
    return (.jsonPlan,e,none)
  | _ => none

/-- Every accepted command expression uses the first input directly or
one concatenation or %s with a literal prefix. There are no PL variables
in the query namespace. -/
private def launch? (schema : String) (r : Routine) (program : PLProgram) : Option Plan := do
  let (site,expr,flag) ← input? schema r program
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  let env ← CommandArguments.arguments (r.arguments.map normalized)
    (Json.obj (obj.erase "plpgsqlPlannerSettings")).compress
  let a :: _ := r.arguments | none
  let arg ← match expr with
    | .concat (.literal (.text _)) arg => some arg
    | .call ["format"] [.literal (.text fmt),arg] => do
      let [lead,""] := fmt.splitOn "%s" | none
      guard (!lead.contains '%')
      pure arg
    | arg => some arg
  guard (arg == .parameter (.numbered 1) || a.name.any (fun n => arg == ref n))
  return ⟨program,site,← CommandArguments.evaluate env expr,flag⟩

private def single? (text : String) : Option Advanced.Statement := do
  guard (text.utf8ByteSize ≤ 4096 && !text.contains ';' && !text.contains '\u0000')
  let parsed ← (PostgresGrammar.parse text).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  (Advanced.parse text).toOption

/-- An absent index is a closed name fact, independent of the table
list. This narrow rule never deletes a catalog entry. -/
private def absentIndex? (schema : String) (r : Routine) (program : PLProgram) : Option Plan := do
  guard (r.arguments.isEmpty && r.properties.isEmpty &&
    (r.result == .scalar ⟨.bool,[]⟩ || r.result == .scalar ⟨.named none "bool",[]⟩))
  let .executeSQL (.runtime (.literal (.text sql))) [] .discard
      (.returnValue (.literal (.bool value)) .done) := program | none
  let .objectRemoval ⟨.relations .index false [[n]],skip,false⟩ ← single? sql | none
  let lookup := Json.mkObj [("name",toJson n),("searchPath",toJson ["pg_catalog","public"]),
    ("visible",toJson false),("temporary",toJson false),("eventTriggers",toJson false)]
  guard (TableNamespace.idOK n && !InitialCatalog.relationNames.contains n &&
    (Json.parse schema).toOption == some (Json.mkObj [("tables",.arr #[]),
      ("routineInvocationArguments",.arr #[]),("plpgsqlIndexLookup",lookup)]))
  return ⟨program,.drop n skip value, some sql,none⟩

private def resultAllowed : RoutineResult → Bool
  | .voidFunction | .scalar ⟨.jsonb,[]⟩ | .scalar ⟨.bool,[]⟩ | .scalar ⟨.named none "bool",[]⟩
  | .setOf ⟨.text,[]⟩ => true
  | .table outputs => !outputs.isEmpty && outputs.all fun (_,t) =>
      t == ⟨.int,[]⟩ || t == ⟨.json,[]⟩ || t == ⟨.text,[]⟩
  | _ => false

def plan? (schema : String) (r : Routine) : Option Plan := do
  let .plpgsql program := r.body | none
  guard (r.schema.all (· == "public") && r.defaults.isEmpty && RoutineContract.headerSupported r &&
    resultAllowed r.result && !["format","regexp_replace","regexp_match","jsonb_array_length"].contains r.name)
  launch? schema r program <|> absentIndex? schema r program

/-! A relation-free SQL scalar has either one output row or no output
under WHERE false. The two cases are distinct even for SQL NULL. -/
inductive Column where
  | int (value : Option Int)
  | bool (value : Bool)
  | text (value : String)

def Column.display : Column → Option String
  | .int n => n.map toString
  | .bool b => some (if b then "true" else "false")
  | .text s => some s

inductive Calculation where
  | value (v : Column)
  | division
  | overflow

private def within (i : Int) : Calculation :=
  if -2147483648 ≤ i && i ≤ 2147483647 then .value (.int (some i)) else .overflow

theorem arithmeticOverflow (n : Int) :
    within n = .overflow ↔ n < -2147483648 ∨ 2147483647 < n := by
  unfold within
  split <;> simp_all <;> omega

private def evaluate? : Advanced.Expr → Option Calculation
  | .literal (.int n) => do guard (n ≤ 2147483647); return within n
  | .unary .neg (.literal (.int n)) => do guard (n ≤ 2147483647); return within (-(Int.ofNat n))
  | .cast .null ⟨.int,[]⟩ => some (.value (.int none))
  | .literal (.bool b) => some (.value (.bool b))
  | .cast (.literal (.text s)) ⟨.text,[]⟩ => some (.value (.text s))
  | .binary op (.literal (.int a)) (.literal (.int b)) => do
    guard (a ≤ 2147483647 && b ≤ 2147483647)
    let x := Int.ofNat a
    let y := Int.ofNat b
    match op with
    | .add => return within (x+y)
    | .sub => return within (x-y)
    | .mul => return within (x*y)
    | .div => return if b == 0 then .division else within (x/y)
    | _ => none
  | _ => none

theorem divideZero {n : Nat} (h : n ≤ 2147483647) :
    evaluate? (.binary .div (.literal (.int n)) (.literal (.int 0))) = some .division := by
  simp [evaluate?,h,guard]

structure Scalar (q : Advanced.Query) where
  contract : Descriptor.Certificate .basicV37 [] [] q
  item : Advanced.Expr
  label : Option Name
  predicate : Option Advanced.Expr
  shape : (q == {body := .select {items := [.expression item label],whereClause := predicate}}) = true
  value : Calculation
  computed : evaluate? item = some value
  condition : (predicate.isNone || predicate == some (.literal (.bool false))) = true

/-- A checked relation-free projection shared by dynamic SQL and closed
PL/pgSQL queries. The predicate distinguishes no rows from a null row. -/
def scalar? (q : Advanced.Query) : Option (Scalar q) := do
  let .select s := q.body | none
  let [.expression item label] := s.items | none
  guard (label.all TableNamespace.idOK)
  if shape : (q == {body := .select {items := [.expression item label],whereClause := s.whereClause}}) = true then
    if h : (s.whereClause.isNone || s.whereClause == some (.literal (.bool false))) = true then
      match evaluated : evaluate? item with
      | none => none
      | some value =>
        let typed ← (Descriptor.check .basicV37 [] [] q 512).toOption
        return ⟨typed,item,label,s.whereClause,shape,value,evaluated,h⟩
  none

private def analyze := ExplainOption.setting "analyze" .omitted
private def costs := ExplainOption.setting "costs" (.text "off")
private def summary := ExplainOption.setting "summary" (.text "off")
private def timing := ExplainOption.setting "timing" (.text "off")

inductive Layout where
  | text | json | counts
  deriving BEq, DecidableEq

private def layout? (opts : List ExplainOption) : Option Layout := do
  if opts == [analyze] then return .counts
  if opts == [analyze,.format .json] || opts == [analyze,costs,summary,timing,.format .json] then
    return .json
  guard (opts == [analyze,costs,summary,timing] || opts == [analyze,timing,summary,costs])
  return .text

private def syntaxError (text : String) : Bool :=
  let sql := text.toLower.trimAscii.toString
  ["select (","explain analyze","explain (analyze, costs off, summary off, timing off)",
    "explain (analyze, costs off, summary off, timing off, format 'json')",
    "explain (analyze, format json)"].contains sql && (PostgresGrammar.parse text).toOption.isNone

/-- A command bound to a real parsed statement must carry its descriptor.
EXPLAIN also needs the option judgment on that same child. -/
inductive Command : Option String → Type where
  | null : Command none
  | empty : Command (some "")
  | syntaxError (bad : syntaxError text = true) : Command (some text)
  | select (parsed : single? text = some (.query q)) (scalar : Scalar q) : Command (some text)
  | explain (parsed : single? text = some (.explain opts q))
      (verified : ExplainContract.Certificate .basicV37 [] [] (.explain opts q))
      (layout : Layout) (options : layout? opts = some layout)
      (scalar : Scalar q) : Command (some text)
  | drop (parsed : single? text = some (.objectRemoval ⟨.relations .index false [[n]],skip,false⟩)) :
      Command (some text)

def command? : (sql : Option String) → Option (Command sql)
  | none => some .null
  | some text => do
    if h : text = "" then return h.symm ▸ Command.empty
    if h : syntaxError text then return .syntaxError h
    match parsed : single? text with
    | some (.query q) => return .select parsed (← scalar? q)
    | some (.explain opts q) =>
      match options : layout? opts with
      | none => none
      | some layout =>
        let verified ← (ExplainContract.check .basicV37 [] [] opts q 512).toOption
        return .explain parsed verified layout options (← scalar? q)
    | some (.objectRemoval ⟨.relations .index false [[_]],_,false⟩) => return .drop parsed
    | _ => none

/-! Only the listed regular expressions and replacement strings are
applied. Their matches are decided on one constant int4, Boolean, or
Result plan line. No regular expression engine is invoked. -/
private def resultLine (n : Nat) := s!"Result (actual rows={n} loops=1)"
private def planLines (empty : Bool) : List (Option String) :=
  if empty then [some (resultLine 0),some "  One-Time Filter: false"] else [some (resultLine 1)]

private def signed (s : String) : Bool := s.toInt?.any (fun n => toString n == s)

private def rewrite? (pattern replacement : String) (global : Bool) (value : Option String) :
    Option (Option String) := do
  let some s := value | return none
  match pattern,replacement,global with
  | "Foreign File: .*/([a-z.]+)$","Foreign File: .../\\1",false =>
    guard (!(s.contains "Foreign File:"))
  | "-?\\m\\d+\\M","N",true =>
    if signed s then return some "N"
    guard (!s.toList.any Char.isDigit)
  | "\\m\\d+\\M","0",true =>
    if signed s then return some (if s.startsWith "-" then "-0" else "0")
    guard (!s.toList.any Char.isDigit)
  | "\\m\\d+kB","NkB",true | "\\d+kB","NNkB",true => guard (!s.contains "kB")
  | "(Memory( Usage)?|Buckets|Batches): \\S*","\\1: xxx",true =>
    guard (!["Memory","Buckets","Batches"].any (fun n => s.contains n))
  | "loops=\\d+","loops=N",false =>
    if s == resultLine 1 || s == resultLine 0 then return some (s.replace "loops=1" "loops=N")
    guard (!s.contains "loops=")
  | "actual rows=\\d+ loops=\\d+","actual rows=N loops=N",false =>
    if s == resultLine 1 || s == resultLine 0 then return some "Result (actual rows=N loops=N)"
    guard (!s.contains "actual rows=")
  | p,_,false =>
    guard (["Hits: 0","Hits: \\d+","Misses: 0","Misses: \\d+","Evictions: 0","Evictions: \\d+",
      "Memory Usage: \\d+","Heap Fetches: \\d+","Workers Launched: \\d+",
      "Rows Removed by Filter: \\d+"].contains p)
    let [token,_] := p.splitOn ":" | none
    guard (!s.contains token)
  | _,_,_ => none
  return some s

private def changed? (line : Name) (s : Option String) (e : Advanced.Expr) :
    Option (Option String) := do
  let .call ["regexp_replace"] (src :: .literal (.text pat) :: .literal (.text replacement) :: args) := e | none
  guard (src == ref line && (args.isEmpty || args == [.literal (.text "g")]))
  rewrite? pat replacement (!args.isEmpty) s

private def runAssignments? (line : Name) : Nat → PLProgram → Option String → Option (Option String)
  | _,.done,s => some s
  | fuel+1,.assign dest expr next,s => do
    guard (dest == line)
    runAssignments? line fuel next (← changed? line s expr)
  | _,_,_ => none

private def returnLine? (line : Name) (flag : Option (Name × Option Bool)) :
    Nat → PLProgram → Option String → Option (Option String)
  | 0,_,_ => none
  | _+1,.returnNext (.column none src none) .done,s => do guard (src == line); return s
  | fuel+1,.assign dest expr next,s => do
    guard (dest == line)
    returnLine? line flag fuel next (← changed? line s expr)
  | fuel+1,.branch (.binary .eq e (.literal (.bool b))) yes no next,s => do
    let some (n,value) := flag | none
    guard (e == ref n)
    let changed ← runAssignments? line fuel (if value == some b then yes else no) s
    returnLine? line flag fuel next changed
  | fuel+1,.transfer true none (some (.regex e (.literal (.text " +Buffers: .*")) false false)) next,s => do
    guard (e == ref line && !s.any (·.contains "Buffers:"))
    returnLine? line flag fuel next s
  | fuel+1,.transfer true none (some (.binary .eq e (.literal (.text target)))) next,s => do
    guard (e == ref line && s != some target)
    returnLine? line flag fuel next s
  | _,_,_ => none

inductive Outcome where
  | failure (state : String)
  | rows (rows : List (List (Option String)))
  | plan
  | void
  | absent (name : Name) (answer : Bool)

private def lines (xs : List (Option String)) := Outcome.rows (xs.map (fun x => [x]))

private def jsonAccumulator? (ds : List PLDeclaration) (line : Name) (loop after : PLProgram)
    (xs : List (Option String)) : Option Outcome := do
  let .returnValue (.cast (.column none data none) ⟨.jsonb,[]⟩) .done := after | none
  guard (ds == [.scalar {name := data,type := ⟨.text,[]⟩,initializer := some (.literal (.text ""))},
    scalar line .text])
  let .assign dest replace (.assign acc (.concat a b) .done) := loop | none
  guard (dest == line && acc == data && a == ref data && b == ref line)
  if xs.isEmpty then return .failure "22P02"
  let [x] := xs | none
  match ← changed? line x replace with
  | none => return lines [none]
  | some "true" => return lines [some "true"]
  | some "false" => return lines [some "false"]
  | some "0" | some "-0" => return lines [some "0"]
  | _ => none

private def filters? (r : Routine) (p : Plan) (xs : List (Option String)) : Option Outcome := do
  let .cursor ds line loop after := p.site | none
  if r.result == .scalar ⟨.jsonb,[]⟩ then return ← jsonAccumulator? ds line loop after xs
  guard (ds == [scalar line .text] && after == .done)
  if let .table [(out,⟨.text,[]⟩)] := r.result then
    let .assign dest e (.returnNextOutputs .done) := loop | none
    guard (dest == out)
    return lines (← xs.mapM fun x => changed? line x e)
  guard (r.result == .setOf ⟨.text,[]⟩)
  return lines (← xs.mapM (returnLine? line p.flag 32 loop))

private def produce? (r : Routine) (p : Plan) (layout : Option Layout) (empty : Bool) (v : Column) :
    Option Outcome := do
  match p.site with
  | .discard => return .void
  | .projected .. =>
    if layout == some .json then
      let .table [(_,⟨.json,[]⟩)] := r.result | none
      return .plan
    guard (layout.isNone && r.result == .setOf ⟨.text,[]⟩)
    let .text t := v | return .failure "42804"
    return lines (if empty then [] else [some t])
  | .jsonPlan =>
    guard (layout == some .json)
    -- The only plan is a leaf Result, hence no Incremental Sort.
    return lines [some "[]"]
  | .cursor .. =>
    match layout with
    | none =>
      guard (!(v matches .text _))
      filters? r p (if empty then [] else [v.display])
    | some .text => filters? r p (planLines empty)
    | some .counts =>
      let _ ← Initial.estimateProjection? r p.program
      return .rows [[some "1",some (if empty then "0" else "1")]]
    | some .json => none
  | _ => none

private def complete? {q} (r : Routine) (p : Plan) (layout : Option Layout) (s : Scalar q) :
    Option Outcome := do
  match s.value with
  | .value v => produce? r p layout s.predicate.isSome v
  | .division => guard s.predicate.isNone; return .failure "22012"
  | .overflow => guard s.predicate.isNone; return .failure "22003"

private def finish? (r : Routine) (p : Plan) {sql : Option String} : Command sql → Option Outcome
  | .null => some (.failure "22004")
  | .syntaxError _ => some (.failure "42601")
  | .empty => match p.site with
    | .discard => some .void
    | .cursor .. => some (.failure "42P11")
    | _ => none
  | .drop _ => do
    let .drop n skip answer := p.site | none
    return if skip then .absent n answer else .failure "42704"
  | .select _ s => complete? r p none s
  | .explain _ _ layout _ s => complete? r p (some layout) s

structure Entry (schema : String) (r : Routine) where
  plan : Plan
  input : plan? schema r = some plan
  command : Command plan.command
  result : Outcome
  done : finish? r plan command = some result

def check? (schema : String) (r : Routine) : Option (Entry schema r) := do
  match h : plan? schema r with
  | none => none
  | some p =>
    let cmd ← command? p.command
    match done : finish? r p cmd with
    | none => none
    | some v => return ⟨p,h,cmd,v,done⟩

def Entry.issue {schema r} (e : Entry schema r) : Option Diagnostic :=
  match e.result with
  | .failure state => some ⟨"postgresql." ++ state, "The dynamic command or its selected consumer fails at this invocation"⟩
  | _ => none

def Entry.report {schema r} (e : Entry schema r) : Json :=
  let target := match e.plan.site with
    | .discard => "discard"
    | .cursor .. => "cursor"
    | .jsonPlan => "strict-json"
    | .projected .. => "return-query"
    | .drop .. => "drop-index"
  let fields := match e.result with
    | .rows rows => [("rows",toJson rows)]
    | .plan => [("planNode",toJson "Result")]
    | .absent n value => [("absent",toJson n),("value",toJson value)]
    | .void => [("void",toJson true)]
    | .failure c => [("sqlstate",toJson c)]
  let effects := match e.plan.site,e.result with
    | .projected _ _ _,.failure _ => []
    | .projected seq bitmap _,_ => [("enable_seqscan",toJson seq),("enable_bitmapscan",toJson bitmap)]
    | _,_ => []
  Json.mkObj ([("stage",toJson "function-invocation"),("consumer",toJson target)] ++ fields ++ effects)

def Entry.conditions {schema r} (e : Entry schema r) : List String :=
  ["After installation the supplied values are the complete evaluated input vector. PostgreSQL 16.15 uses stock settings, types and builtins, pg_catalog before public, a UTF8 database and C collation. No shadowing overloads, resource errors, hooks or cancellations interfere."] ++
  match e.plan.site with
  | .drop .. => ["The supplied name is absent in every visible namespace, including temporary objects. No event trigger is installed and the transaction permits utility statements."]
  | .projected .. => ["Both stock planner settings are initially on in an active transaction. The caller may SET them. Only successful calls report their new values."]
  | _ => ["The relation-free plan has a single Result node with no parallel worker or JIT. A text cursor reports the selected result lines in server order."]

end SQLean.PLpgSQL.CursorEntry
