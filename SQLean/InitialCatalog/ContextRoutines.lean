import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.FunctionInventory
import SQLean.HandlerContract.Bootstrap
import SQLean.LanguageRoutineContract.Json
import SQLean.RoutineDropContract.Spec
import SQLean.PostgresScript

/-! Independent PostgreSQL 16.15 routine judgments. Registration, analysis
of an input-independent SQL return expression and deletion checks have
different premises. In particular, a valid expression cannot supply a
missing parameter type, and dependency protection follows address lookup. -/
namespace SQLean.InitialCatalog.ContextRoutines
open Advanced LanguageRoutineContract
open Lean (Json toJson)

private def obligation : Advanced.Statement → Option String
  | .routineProperties _ => some "routine_property.state"
  | .routineDeclaration _ => some "language_routine.catalog"
  | .routine _ => some "routine_signature"
  | .dropRoutine _ => some "call_environment"
  | .routineRemoval _ => some "routine_drop.catalog"
  | _ => none

def relevant (stmt : Advanced.Statement) := (obligation stmt).isSome

structure Outcome where
  rule : String
  state : Option String
  facts : List (String × Json)
  stage : Option String := none
  row : Option ProcRow := none
  skipped : Bool := false

private def failure (rule code : String) (facts : List (String × Json))
    (stage : Option String := none) : Outcome :=
  {rule, state := some code, facts, stage}

/-- Use only a stock table access method's internal function. Its special
result type is admissible at this site alone. Do not turn table_am_handler
into an ordinary type or give its alias permission to run. -/
private def tableHandler (f : ConversionContract.Proc) : Bool :=
  f.schema == "pg_catalog" && f.kind == "f" && f.result == 269 && f.args == [2281] &&
    HandlerContract.Bootstrap.methods.any (fun m => m.table && m.handler == f.oid)

private def handlerCatalog (d : RoutineDeclaration) : Option State := do
  guard (d.languages == ["internal"] && !d.replace && d.schema.all (· == "public") &&
    TableNamespace.idOK d.name && !routineNames.contains d.name && !d.hasInlineBody &&
    d.defaults.isEmpty && d.typeColumns.isEmpty && d.writtenTypes.isEmpty &&
    d.clauses.length == 2 && d.sources.length == 1)
  let [⟨none,_,.input⟩] := d.arguments | none
  let s ← initialRoutineState [d.name]
  let handlers := HandlerContract.Bootstrap.functions.filter tableHandler
  return {s with
    languages := ⟨"internal",12,false,true,2246,0⟩ :: s.languages
    internalSymbols := handlers.map (·.name)}

private def observe {α : Type} (step : Except Error α) : Option {x // step = .ok x} :=
  match step with
  | .ok x => some ⟨x,rfl⟩
  | .error _ => none

structure TableRegistration (d : RoutineDeclaration) where
  catalog : State
  stock : handlerCatalog d = some catalog
  valid : legal catalog = true
  row : ProcRow
  target : creationNamespace catalog d.schema = .ok row.schema
  writable : row.schema ∈ catalog.createSchemas
  options : declarationOptions d = .ok ()
  language : Language
  found : findLanguage catalog "internal" = .ok language
  properties : attributes catalog d language = .ok row.toAttributes
  args : (parameters catalog d).map (·.inputs) = .ok row.args
  result : DataType
  scalar : d.result = .scalar result
  resolved : typeOid catalog result [269] = .ok row.result
  source : bodyStrings language d.name d.source = .ok (row.source,row.binary)
  linked : BodyBound catalog language row.source row.binary
  fresh : catalog.existing.contains row.toIdentity = false
  implementation : ConversionContract.Proc
  method : implementation ∈ HandlerContract.Bootstrap.functions ∧ tableHandler implementation = true
  exact : (implementation.name,implementation.args,implementation.result) = (row.source,row.args,row.result)

def tableRegistration? (d : RoutineDeclaration) : Option (TableRegistration d) := do
  let ⟨s,stock⟩ ← (handlerCatalog d).attach
  if wf : legal s then
    let ⟨ns,target⟩ ← observe (creationNamespace s d.schema)
    let ⟨_,opts⟩ ← observe (declarationOptions d)
    let ⟨lang,found⟩ ← observe (findLanguage s "internal")
    let ⟨attr,props⟩ ← observe (attributes s d lang)
    let ⟨inputs,args⟩ ← observe ((parameters s d).map (·.inputs))
    match scalar : d.result with
    | .scalar ty =>
      let ⟨ret,resolved⟩ ← observe (typeOid s ty [269])
      let ⟨(symbol,file),source⟩ ← observe (bodyStrings lang d.name d.source)
      let row : ProcRow := {
        toIdentity := ⟨ns,d.name,inputs⟩, toAttributes := attr, language := lang.oid,
        kind := "f", owner := s.actor, result := ret, setResult := false, source := symbol, binary := file }
      let ⟨p,h⟩ ← (HandlerContract.Bootstrap.functions.find? fun (p : ConversionContract.Proc) =>
        tableHandler p && p.name == symbol && p.args == inputs && p.result == ret).attach
      have matchKey : ((tableHandler p = true ∧ p.name = symbol) ∧ p.args = inputs) ∧ p.result = ret := by
        simpa only [Bool.and_eq_true,beq_iff_eq] using (List.find?_some h)
      if ok : ns ∈ s.createSchemas ∧ s.existing.contains row.toIdentity = false then
        if link : lang.oid = 12 ∧ lang.validator = 2246 ∧ symbol ∈ s.internalSymbols ∧ file = none then
          return ⟨s,stock,wf,row,target,ok.1,by simpa using opts,lang,found,props,args,ty,scalar,
            resolved,source,.internal link.1 link.2.1 link.2.2.1 link.2.2.2,ok.2,p,
            ⟨List.mem_of_find?_eq_some h,matchKey.1.1.1⟩,
            by simp [row,matchKey.1.1.2,matchKey.1.2,matchKey.2]⟩
      none
    | _ => none
  else none

private def declaration (d : RoutineDeclaration) : Option Outcome := do
  if let some c := tableRegistration? d then
    return {rule := "internal-handler", state := none, row := some c.row, stage := some "language-creation"
            facts := [("validator",toJson c.language.validator),("symbol",toJson c.row.source),
              ("argumentOids",toJson c.row.args),("resultOid",toJson c.row.result),
              ("handlerOid",toJson c.implementation.oid)]}
  let [lang] := d.languages | none
  let [⟨source,none⟩] := d.sources | none
  guard (d.clauses.length == 2 && d.defaults.isEmpty && d.typeColumns.isEmpty && !d.replace &&
    d.writtenTypes.isEmpty && !d.hasInlineBody && d.schema.all (· == "public"))
  if lang == "sql" then
    guard (d.arguments.isEmpty && d.result == .voidFunction)
    let s ← creation? d
    let code ← PostgresGrammar.routineBodyError? source
    let .error (.invalid problem) := check (some s) d [] 1024 | none
    guard (s.checkFunctionBodies && problem.code == "postgresql." ++ code)
    return failure "sql-utility" code [("validator",toJson 2248)] (some "sql-creation")
  let s ← externalCreation? d
  let .error (.sql "42704") := findLanguage s lang | none
  let .error (.invalid problem) := check (some s) d [] 1024 | none
  guard (problem.code == "postgresql.42704")
  return failure "language-lookup" "42704" [("language",toJson lang)] (some "language-creation")

/-- Literal RETURN does not read the unresolved argument. Derive the
expression and its assignment independently, without registering a routine
or supplying an OID for that argument. -/
private def independentReturn (r : Routine) (e : Advanced.Expr) :
    Option (PLift (RoutineContract.ReturnValid .basicV37 [] r e)) := do
  let slots := RoutineContract.parameters r
  let child := SelectContract.checkExpressionSubquery 1024 .basicV37 [] slots
  let v ← (SelectContract.checkCompleteExprCore _ [] child 1024 .basicV37 slots
    (RoutineContract.namedScope r) e).toOption
  guard (v.uses.isEmpty && v.type == some ⟨.int32,false⟩)
  if uses : RoutineContract.nativeUses v.uses then
    if fits : RoutineContract.bodyExprFits r v.type then
      return ⟨.expression v.valid v.collationValid uses fits⟩
  none

private def input (r : Routine) : Option Outcome := do
  let .directReturn e := r.body | none
  let .literal (.int value) := e | none
  let ⟨none,first,.input⟩ :: _ := r.arguments | none
  let .named none n := first.name | none
  guard (r.schema.all (· == "public") && !r.replace && r.properties.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && first.modifiers.isEmpty &&
    r.result == .scalar ⟨.int,[]⟩ && r.arguments.length ≤ 100 &&
    r.defaults.all (fun x => x.1 > 0 && (x.2 matches .literal (.int _))))
  let d := {PostgresScript.inlineHeader r with defaults := r.defaults}
  let s ← creation? d
  guard (legal s && d.hasInlineBody && (creationNamespace s r.schema).toOption == some "public" &&
    s.createSchemas.contains "public" && (declarationOptions d).isOk)
  let .ok lang := findLanguage s "sql" | none
  guard (lang.oid == 14 && lang.validator == 2248 && (attributes s d lang).isOk)
  let .error (.sql "42704") := typeOid s first | none
  let .error (.sql "42704") := parameters s d | none
  let _ ← independentReturn r e
  return failure "input-type" "42704" [("inputPosition",toJson 1),("inputType",toJson n),
    ("defaults",toJson r.defaults.length),("variadic",toJson (r.arguments.any (·.mode == .variadic))),
    ("returnOid",toJson 23),("literal",toJson value),("bodyChecked",toJson true)] (some "sql-creation")

private def projection (rows : List ObjectOwnerContract.Object) (extra : String × Name) :
    RoutineDropContract.State :=
  let path := ["pg_catalog","public"]
  let actor := "sqlean_test"
  let keys := extra :: rows.map fun o => (o.catalog,o.name)
  let owners : ObjectOwnerContract.State :=
    ⟨"postgres",actor,actor,[⟨actor,true,true,true,true,path,[]⟩],path,path,rows,some keys⟩
  ⟨⟨owners,[],[],[]⟩,[],none,[],[],[],[]⟩

/-- The first and second targets are looked up in order. Project a
unique ordinary function only after the stock name-only checker excludes
overloaded, aggregate, window and extension names. No deletion is tried. -/
private def dropPlan (cmd : RoutineRemoval) : Option (RoutineDropContract.State × Outcome) := do
  guard (cmd.kind == .function && !cmd.cascade && !cmd.ifExists)
  match cmd.first,cmd.rest with
  | ⟨[f],none,[]⟩,[other] =>
    let [g] := other.path | none
    guard (other.arguments.isNone && other.indirection.isEmpty && RoutineLookup.failure other == some "42883")
    let .rejected "2BP01" .. ← analyze (.routineRemoval {cmd with rest := []}) | none
    let [p] := FunctionInventory.signatures.filter (·.name == f) | none
    guard (p.oid < 12000)
    let item : ObjectOwnerContract.Object :=
      ⟨"pg_proc",p.oid,some "pg_catalog",p.name,"sqlean_test","f",p.inputs,none,none,none,false,false,none,false,false⟩
    return (projection [item] ("pg_proc",g),failure "target-order" "42883"
      [("firstOid",toJson p.oid),("failedTarget",toJson 2)])
  | ⟨[f],some [⟨none,.unspecified,.columnType false [rel,col]⟩],[]⟩,[] =>
    guard ([f,rel,col].all TableNamespace.idOK && !relationNames.contains rel)
    return (projection [] ("pg_class",rel),failure "column-type" "42P01"
      [("relation",toJson rel),("column",toJson col)])
  | _,_ => none

structure FailedDrop (cmd : RoutineRemoval) where
  state : RoutineDropContract.State
  outcome : Outcome
  selected : dropPlan cmd = some (state,outcome)
  valid : RoutineDropContract.legal state = true
  code : String
  reported : outcome.state = some code
  step : RoutineDropContract.transition state cmd = .error (.sql code)
  impossible : ¬ Nonempty (RoutineDropContract.Certificate state cmd)

def rejectDrop? (cmd : RoutineRemoval) : Option (FailedDrop cmd) := do
  match h : dropPlan cmd with
  | some (s,o) =>
    if wf : RoutineDropContract.legal s then
      match step : RoutineDropContract.transition s cmd with
      | .error (.sql code) =>
        if aligned : o.state = some code then
          return ⟨s,o,h,wf,code,aligned,step,RoutineDropContract.noCertificate step⟩
        none
      | _ => none
    else none
  | none => none

private def derive : Advanced.Statement → Option Outcome
  | .routineDeclaration d => declaration d
  | .routine r => input r
  | .routineProperties cmd => do
    guard (cmd.kind == .procedure && cmd.identity.arguments.isSome && (cmd.properties matches [.security _]))
    let .reject "42883" _ ← Definitions.decide? (Administration.evaluate (.routineProperties cmd)) | none
    return failure "procedure-lookup" "42883" [("procedure",toJson cmd.identity.name)]
  | .dropRoutine cmd => do
    guard (cmd.kind == .function && cmd.ifExists && !cmd.cascade && cmd.types.length == 1)
    let code ← RoutineLookup.failure cmd.asRemoval.first
    guard (["3F000","42704"].contains code)
    let .unchanged _ ← analyze (.dropRoutine cmd) | none
    return {rule := "guarded-function",state := none,skipped := true,facts := [("absence",toJson code)]}
  | .routineRemoval cmd => do return (← rejectDrop? cmd).outcome
  | _ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  prior : obligation stmt = some reason
  outcome : Outcome
  selected : derive stmt = some outcome

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) := do
  if prior : obligation stmt = some reason then
    let ⟨outcome,h⟩ ← (derive stmt).attach
    return ⟨prior,outcome,h⟩
  none

theorem Certificate.unique (a b : Certificate reason stmt) : a.outcome = b.outcome :=
  Option.some.inj (a.selected.symm.trans b.selected)

def Certificate.profile (_ : Certificate reason stmt) := "sqlean-pg16-context-routines-v0.1"

def Certificate.issue (c : Certificate reason stmt) : Option SelectContract.Diagnostic :=
  c.outcome.state.map fun code =>
    ⟨"postgresql." ++ code,"Routine identity, signature or declaration failed under the stated stock catalog assumptions"⟩

def Certificate.conditions (c : Certificate reason stmt) : List String :=
  if c.outcome.stage.isSome then creationConditions ++ match c.outcome.rule with
  | "internal-handler" => ["The stock table access method's pg_proc row and internal link name are installed. Its special result type is authorized for this declaration. No handler is invoked."]
  | "input-type" => ["The constant RETURN expression is independently typed as integer without reading arguments. The missing first input prevents registration, default evaluation and invocation."]
  | "sql-utility" => ["The SQL validator applies PostgreSQL 16.15 grammar actions to the stored source before any utility execution."]
  | _ => ["Only the four stock languages are installed. Language lookup precedes body validation."]
  else Definitions.conditions ++ [
    "The visible routine names, ordinary signatures, relation and type names match stock pg_catalog. The bootstrap owner can alter and drop eligible routines. All target addresses must resolve before checking dependency pins."]

def Certificate.unchanged (c : Certificate reason stmt) := c.outcome.skipped

def Certificate.fields (c : Certificate reason stmt) : List (String × Json) :=
  [("contextRoutine",Json.mkObj ([("rule",toJson c.outcome.rule),("sqlstate",toJson c.outcome.state)] ++
    c.outcome.facts))] ++ c.outcome.stage.toList.map (fun stage => ("stage",toJson stage)) ++
    c.outcome.row.toList.map (fun row => ("outputRoutine",row.reportJson)) ++
    (if c.outcome.skipped then [("skipped",toJson true)] else [])

end SQLean.InitialCatalog.ContextRoutines
