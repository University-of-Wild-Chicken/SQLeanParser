import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript.PLDefinition
import SQLean.PLpgSQL.CommandBinding
import SQLean.PLpgSQL.SessionCommand

/-!
A PL/pgSQL routine can have a checked frame even when no caller has supplied
the command text. The frame proofs below never instantiate the command with a
sample. Their conclusions concern the ordinary invocation judgments, conditional
on supplying the missing command and discharging its typing obligations.
Registration, planner decisions and execution are separate.
-/

namespace SQLean.PLpgSQL.DynamicObligation
open Advanced SelectContract

private def ref (n : Name) := Advanced.Expr.column none n none

/-- One text input, a protected EXECUTE and an arbitrary checked continuation.
The surrounding code is checked with the command removed. No arbitrary query
has to be known, parsed or assumed valid to check the frame. -/
structure Hole where
  name : Name
  schema : Option Name
  input : Name
  tail : PLProgram
  handlers : PLHandlers

def Hole.wrap (h : Hole) (b : PLProgram) : PLProgram :=
  .handled [] b h.handlers .done

def Hole.program (h : Hole) (cmd : PLCommand) : PLProgram :=
  h.wrap (.executeSQL cmd [] .discard h.tail)

def Hole.routine (h : Hole) (cmd : PLCommand) : Routine :=
  ⟨h.name,h.schema,[⟨some h.input,⟨.text,[]⟩,.input⟩],.scalar ⟨.text,[]⟩,
    .plpgsql (h.program cmd),false,[],[],[],[]⟩

def Hole.source (h : Hole) := h.routine (.runtime (ref h.input))

def Hole.inner (h : Hole) (ctx : Context) : Context :=
  (ctx.entryContext (h.wrap h.tail)).protectedBody h.handlers

structure Direct (r : Routine) where
  hole : Hole
  exactSource : r = hole.source
  argument : CommandBinding.parameter hole.source (ref hole.input) = true
  environment : EnvironmentEvidence .basicV37 [] (RoutineContract.scalarParameters hole.source)
  signature : RoutineContract.headerSupportedAt [] {} hole.source = true
  context : Context
  bound : RoutineContract.plContext? hole.source = some context
  compiled : Compiled .basicV37 context context.entryLocals (hole.wrap hole.tail)
  returns : alwaysReturns (hole.wrap hole.tail) = true

private def direct? (r : Routine) : Option (Direct r) := do
  match exactSource : r with
  | ⟨n,ns,[⟨some arg,⟨.text,[]⟩,.input⟩],.scalar ⟨.text,[]⟩,
     .plpgsql (.handled [] (.executeSQL (.runtime (.column none src none)) [] .discard tail) hs .done),
     false,[],[],[],[]⟩ =>
    guard (RuntimeSQL.simpleIdentifier arg && !["found","sqlstate","sqlerrm"].contains arg)
    let h : Hole := ⟨n,ns,arg,tail,hs⟩
    if same : src = arg then
      if argument : CommandBinding.parameter h.source (ref arg) = true then
        if signature : RoutineContract.headerSupportedAt [] {} h.source = true then
          let ⟨env⟩ ← (checkEnvironment .basicV37 [] (RoutineContract.scalarParameters h.source)).toOption
          match bound : RoutineContract.plContext? h.source with
          | some ctx =>
            let frame := h.wrap h.tail
            let ⟨typed⟩ ← (checkCompiled .basicV37 ctx 1024 ctx.entryLocals frame).toOption
            if returns : alwaysReturns frame = true then
              return ⟨h,by rw [exactSource,same]; rfl,argument,env,signature,ctx,bound,typed,returns⟩
            none
          | none => none
    none
  | _ => none

/-- Discard does not bind a row or modify locals. Reinsert a dynamically
typed command in the protected scope. Exception locals are unchanged. -/
theorem Direct.fill {r : Routine} (d : Direct r) {cmd : PLCommand}
    (typed : DynamicValid .basicV37 (d.hole.inner d.context) d.context.entryLocals cmd [] rows out) :
    Compiled .basicV37 d.context d.context.entryLocals (d.hole.program cmd) := by
  have checked := d.compiled
  change ValidProgram _ _ _ _ (.handled [] _ _ _) at checked
  cases checked with
  | handled declared inside conditions arms rest =>
    cases declared
    exact .handled .nil (.executeSQL typed .discard inside) conditions arms rest

theorem Direct.noFall {r : Routine} (d : Direct r) (cmd : PLCommand) :
    ¬ FallsThrough (d.hole.program cmd) := by
  intro path
  have fall : FallsThrough (d.hole.wrap d.hole.tail) := by
    cases path with
    | guarded body rest =>
      cases body with
      | executeSQL remaining => exact .guarded remaining rest
    | caught state selected arm rest => exact .caught state selected arm rest
  exact Bool.noConfusion (fall.noReturn.symm.trans d.returns)

/-- Only the supplied invocation text and DynamicValid judgment remain.
This constructs the actual prior command-binding certificate. Neither
typing the specialized routine nor a checker success is a premise. -/
def Direct.instantiate {r : Routine} (d : Direct r) {schema text : String} {initial : Bool}
    {cmd : PLCommand} (supplied : CommandBinding.decode schema = some ⟨some text,initial⟩)
    (parsed : CommandBinding.template text = some cmd)
    (typed : DynamicValid .basicV37 (d.hole.inner d.context) d.context.entryLocals cmd [] rows out) :
    CommandBinding.Certificate .basicV37 [] {} r schema := by
  have sub : CommandBinding.specialize r (some text) = some (d.hole.routine cmd) := by
    refine (congrArg (fun src => CommandBinding.specialize src (some text)) d.exactSource).trans ?_
    exact CommandBinding.specializeHandled (tail := d.hole.tail) (hs := d.hole.handlers)
      rfl rfl d.argument parsed
  refine ⟨_,supplied,.bound sub (.atInvocation (concrete := d.hole.routine cmd) rfl ?_)⟩
  exact ⟨d.environment.wellFormed,d.environment.collations,d.environment.supported,d.signature,
    rfl,.nil,.plpgsql d.bound (d.fill typed) (fun _ => d.noFall cmd)⟩

/-- The capture frame fixes the JSONB accumulator, assignment, loop target,
and both returns. Only the read-only query and its row descriptor vary. -/
def instantiateCapture {r : Routine} (frame : CommandBinding.captureFrame r = some ())
    {schema text : String} {initial : Bool} {q : Advanced.Query}
    (supplied : CommandBinding.decode schema = some ⟨some text,initial⟩)
    (parsed : CommandBinding.template text = some (.template (.query q)))
    (query : WithContract.BodyValid .basicV37 [] [] [] (.query q) out [])
    (columns : CommandBinding.serializable out = true) :
    CommandBinding.Certificate .basicV37 [] {} r schema := by
  have capture : CommandBinding.capture r text = some q := by
    simp only [CommandBinding.capture, frame, parsed]
    rfl
  exact ⟨_,supplied,.rows capture query columns⟩

def instantiateStock {r : Routine} {kind : String}
    (frame : CommandBinding.stockFrame r = some kind) {schema text : String}
    (supplied : CommandBinding.decode schema = some ⟨some text,true⟩)
    (safe : CommandBinding.stockInput text = some ()) :
    CommandBinding.Certificate .basicV37 [] {} r schema := by
  have concrete : CommandBinding.stockProbe r text = some kind := by
    simp [CommandBinding.stockProbe, safe, frame]
  exact ⟨_,supplied,.stock rfl concrete⟩

/-- No declaration or query is manufactured in the symbolic pass. Only
one unquoted identifier per slot is accepted. At invocation the entire
concatenation and the separate command are parsed again. -/
private def identifier (s : String) : Bool :=
  SessionCommand.plain s && (PostgresGrammar.Generated.keyword s).isNone

inductive Extra where
  | none
  | flag (name : Name)
  | declarations (name : Name)

private def prepareName (arg : Name) (extra : Extra) (e : Advanced.Expr) : Option Name := do
  let .concat head src := e | none
  guard (src == ref arg)
  let n ← match head,extra with
    | .literal (.text s),.none | .literal (.text s),.flag _ => do
      let ["PREPARE",n,"AS",""] := s.splitOn " " | none
      pure n
    | .concat (.concat (.literal (.text s)) types) (.literal (.text " AS ")),.declarations field => do
      guard (types == ref field)
      let ["PREPARE",n] := s.splitOn " " | none
      pure n
    | _,_ => none
  guard (identifier n)
  return n

structure Prepared where
  name : Name
  extra : Extra
  executes : Bool
  explains : Bool

private def prepared? (r : Routine) : Option Prepared := do
  guard (!r.replace && r.defaults.isEmpty && r.properties.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  let ⟨some arg,⟨.text,[]⟩,.input⟩ :: more := r.arguments | none
  guard (SessionCommand.plain arg)
  let .plpgsql b := r.body | none
  if r.result == .scalar ⟨.jsonb,[]⟩ then
    guard more.isEmpty
    let n ← SessionCommand.phaseFrame (prepareName arg .none) id arg b
    return ⟨n,.none,true,true⟩
  guard (r.result == .scalar ⟨.text,[]⟩)
  let (extra,second) ← match more with
    | [] => pure (Extra.none,none)
    | [⟨some n,⟨.text,[]⟩,.input⟩] => pure (.declarations n,some n)
    | [⟨some n,⟨.bool,[]⟩,.input⟩] => pure (.flag n,some n)
    | _ => none
  guard (second.all fun n => SessionCommand.plain n && n != arg)
  let (n,executes) ← SessionCommand.guardedFrame (prepareName arg extra) id
    (extra matches .flag _) arg second b
  return ⟨n,extra,executes,false⟩

structure ViewHead where
  name : Name
  aliases : List Name

private def viewHead (arg : Name) (e : Advanced.Expr) : Option ViewHead := do
  let .concat (.literal (.text head)) src := e | none
  guard (src == ref arg)
  let ["CREATE","TEMP","VIEW",target,"AS",""] := head.splitOn " " | none
  match target.splitOn "(" with
  | [n] =>
    guard (identifier n)
    return ⟨n,[]⟩
  | [n,last] =>
    let [a,""] := last.splitOn ")" | none
    guard (identifier n && identifier a)
    return ⟨n,[a]⟩
  | _ => none

abbrev Inspection := SessionCommand.Inspection Name

private def view? (r : Routine) : Option (ViewHead × Inspection) := do
  guard (!r.replace && r.defaults.isEmpty && r.properties.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.result == .scalar ⟨.text,[]⟩)
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql (.handled ds b (.last [.others] failure) .done) := r.body | none
  SessionCommand.inspectFrame (prepareName arg .none) id (viewHead arg) ViewHead.name
    arg ds b failure

/-- Resolving concrete text must yield the *same* deallocation, execution
and EXPLAIN obligations as the frame. The executable checker additionally
reparses the supplied text and concatenated utility statements. -/
structure PreparedCall (r : Routine) (frame : Prepared) (schema : String) where
  input : SessionCommand.Inputs
  supplied : SessionCommand.inputs? schema = some input
  definition : PreparedQuery
  sameName : definition.name = frame.name
  resolved : SessionCommand.extract r input = some ⟨definition,frame.executes,frame.explains⟩
  query : Advanced.Query
  body : definition.body = .query query
  output : List OutputColumn
  valid : PreparedContract.DefinitionValid .basicV37 [] definition output
  arity : frame.executes = true → definition.types = []
  explained : frame.explains = true →
    Nonempty (ExplainContract.Certificate .basicV37 [] [] (.explain [] query))

def PreparedCall.instantiate {r : Routine} {plan : Prepared} {schema : String}
    (c : PreparedCall r plan schema) :
    SessionCommand.Certificate .basicV37 r schema :=
  ⟨c.input,c.supplied,_,c.resolved,c.query,c.body,c.output,
    SessionCommand.cycle c.valid c.body c.arity,c.explained⟩

private def symbolicSite : SessionCommand.Inspection → Inspection
  | .prepared d => .prepared d.name
  | .typeName => .typeName
  | .firstRow => .firstRow
  | .orderedValues => .orderedValues
  | .records n => .records n

/-- The exposed columns include any alias in the symbolic header. The
prepared variant requires a separate definition for the execution path. -/
structure ViewCall (r : Routine) (head : ViewHead) (mode : Inspection) (schema : String) where
  view : ViewDefinition
  site : SessionCommand.Inspection
  sameHead : head = ⟨view.name,view.aliases⟩
  sameMode : mode = symbolicSite site
  resolved : SessionCommand.view? r schema = some (view,site)
  created : ViewDefinitionContract.Certificate .basicV37 []
    (ViewDefinitionContract.defaultNamespace [] [] "pg_temp") {} view
  address : created.id = ("pg_temp",view.name)
  fresh : created.replaced = false
  readable : SessionCommand.readable site (ViewContract.viewColumns view.aliases created.output) = true
  prepared : ∀ d, site = .prepared d → ∃ out q, PreparedContract.DefinitionValid .basicV37 [] d out ∧
    d.body = .query q ∧ d.types = []

def ViewCall.instantiate {r : Routine} {head : ViewHead} {mode : Inspection} {schema : String}
    (c : ViewCall r head mode schema) :
    SessionCommand.ViewUse .basicV37 r schema := by
  refine ⟨c.view,c.site,c.resolved,c.created,c.address,c.fresh,c.readable,?_⟩
  intro d active
  obtain ⟨out,q,h,body,arity⟩ := c.prepared d active
  exact ⟨out,SessionCommand.cycle h body (fun _ => arity)⟩

inductive Frame (r : Routine) where
  | direct (checked : Direct r)
  | capture (checked : CommandBinding.captureFrame r = some ())
  | stock (kind : String) (checked : CommandBinding.stockFrame r = some kind)
  | prepare (plan : Prepared) (checked : prepared? r = some plan)
  | view (head : ViewHead) (site : Inspection) (checked : view? r = some (head,site))

/-- Residuals use exactly the slots of the checked frame. No constructor
assumes the validity of a specialized enclosing routine or session cycle. -/
def Frame.Residual {r : Routine} (schema : String) : Frame r → Prop
  | .direct d => ∃ text initial cmd rows out,
      CommandBinding.decode schema = some ⟨some text,initial⟩ ∧
      CommandBinding.template text = some cmd ∧
      DynamicValid .basicV37 (d.hole.inner d.context) d.context.entryLocals cmd [] rows out
  | .capture _ => ∃ text initial q out,
      CommandBinding.decode schema = some ⟨some text,initial⟩ ∧
      CommandBinding.template text = some (.template (.query q)) ∧
      WithContract.BodyValid .basicV37 [] [] [] (.query q) out [] ∧
      CommandBinding.serializable out = true
  | .stock _ _ => ∃ text, CommandBinding.decode schema = some ⟨some text,true⟩ ∧
      CommandBinding.stockInput text = some ()
  | .prepare plan _ => Nonempty (PreparedCall r plan schema)
  | .view head mode _ => Nonempty (ViewCall r head mode schema)

def Frame.Target {r : Routine} (schema : String) : Frame r → Type
  | .prepare .. => SessionCommand.Certificate .basicV37 r schema
  | .view .. => SessionCommand.ViewUse .basicV37 r schema
  | _ => CommandBinding.Certificate .basicV37 [] {} r schema

/-- One substitution theorem for all invocation profiles. Supplying values
alone is insufficient. A caller must discharge the command, descriptor and
session premises associated with the selected frame. -/
theorem Frame.instantiate {r : Routine} (frame : Frame r) {schema : String}
    (ready : frame.Residual schema) : Nonempty (frame.Target schema) := by
  cases frame with
  | direct d =>
    obtain ⟨_,_,_,_,_,supplied,parsed,typed⟩ := ready
    exact ⟨d.instantiate supplied parsed typed⟩
  | capture checked =>
    obtain ⟨_,_,_,_,supplied,parsed,typed,columns⟩ := ready
    exact ⟨instantiateCapture checked supplied parsed typed columns⟩
  | stock _ checked =>
    obtain ⟨_,supplied,safe⟩ := ready
    exact ⟨instantiateStock checked supplied safe⟩
  | prepare _ _ =>
    obtain ⟨call⟩ := ready
    exact ⟨call.instantiate⟩
  | view _ _ _ =>
    obtain ⟨call⟩ := ready
    exact ⟨call.instantiate⟩

def frame? (r : Routine) : Option (Frame r) := do
  match capture : CommandBinding.captureFrame r with
  | some () => return .capture capture
  | none => pure ()
  match stock : CommandBinding.stockFrame r with
  | some kind => return .stock kind stock
  | none => pure ()
  match prepared : prepared? r with
  | some plan => return .prepare plan prepared
  | none => pure ()
  match view : view? r with
  | some (head,site) => return .view head site view
  | none => pure ()
  return .direct (← direct? r)

open PostgresScript.PLDefinition in
structure Certificate (source : String) (stmt : Advanced.Statement) where
  routine : Routine
  linked : (stmt == .routine routine) = true
  declaration : RoutineDeclaration
  state : LanguageRoutineContract.State
  stock : InitialCatalog.initialRoutineState [] = some state
  literal : String
  compiled : StoredPLDefinition source routine declaration (some state) literal
  frame : Frame routine

open PostgresScript.PLDefinition in
/-- The stock state supplies the type OIDs and validator scope only. This
does not assume that a missing destination schema has been created. -/
def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  match parsed : Advanced.parse source, header : Advanced.quotedRoutineHeader? source,
      stock : InitialCatalog.initialRoutineState [], stored : PostgresGrammar.quotedRoutineLiteral? source with
  | .ok (.routine r), some d, some state, some literal =>
    if same : stmt == .routine r then
      if lang : d.languages = ["plpgsql"] then
        if distinct : (argumentAliases d).Nodup then
          match shape : r.body, bound : compileContext (some state) d with
          | .plpgsql block,some ctx =>
            let compiled ← (checkBlock literal block ctx).toOption
            let frame ← frame? r
            return ⟨r,same,d,state,stock,literal,
              ⟨parsed,header,lang,stored,block,shape,distinct,ctx,bound,compiled⟩,frame⟩
          | _,_ => none
    none
  | _,_,_,_ => none

open Lean (Json toJson)

private def viewDetails : Inspection → String × List String × List (String × Json)
  | .typeName => ("first-type",["first-column"],[])
  | .firstRow => ("first-row",["one-column"],[])
  | .orderedValues => ("ordered-values",["columns-id-val"],[])
  | .records alias => ("json-records",["no-column-shadowing-row-alias"],[("rowAlias",toJson alias)])
  | .prepared n => ("prepared-read",["one-column","prepared-query","execute-without-arguments"],
      [("preparedName",toJson n)])

private def details {r : Routine} : Frame r → String × String × List String × Json
  | .direct _ => ("discard","argument",["typed-command-without-using"],
      Json.mkObj [("destination","discard"),("continuation","compiled"),("fallthrough",.bool false)])
  | .capture _ => ("jsonb-capture","argument",["query-without-parameters","serializable-row"],
      Json.mkObj [("destination","record"),("accumulator","jsonb"),
        ("columnTypes",toJson ["bool","int32","int64","text","jsonb"])])
  | .stock kind _ => ("stock-probe","argument",["fresh-stock-catalog","single-int4-literal-query"],
      Json.mkObj [("continuation",toJson kind)])
  | .prepare plan _ =>
    let extra := match plan.extra with
      | .none => []
      | .flag _ => ["boolean-flag"]
      | .declarations _ => ["parameter-type-declarations"]
    let needs := extra ++ ["fresh-session","prepared-query"] ++
      (if plan.executes then ["execute-without-arguments"] else []) ++
      (if plan.explains then ["explain-same-query"] else [])
    ("prepare","prepared-statement",needs,Json.mkObj [("preparedName",toJson plan.name),
      ("checksExecute",toJson plan.executes),("checksExplain",toJson plan.explains),
      ("cleanup","deallocate")])
  | .view head site _ =>
    let (mode,additional,fields) := viewDetails site
    ("view","temporary-view",["fresh-session","view-query","readable-view-columns"] ++ additional,
      Json.mkObj ([("temporaryViewName",toJson head.name),("aliases",toJson head.aliases),
        ("inspection",toJson mode),("columnTypes",toJson ["bool","int32","int64","text"]),
        ("cleanup","drop-view")] ++ fields))

def Frame.rule (f : Frame r) : String := (details f).1

def Certificate.report (proof : Certificate source stmt) : Json :=
  let r := proof.routine
  let (rule,binding,needs,detail) := details proof.frame
  let inputs := r.arguments.zipIdx.map fun (arg,i) =>
    Json.mkObj [("position",toJson (i+1)),("name",toJson arg.name),
      ("type",if arg.type.name == TypeName.bool then "boolean" else "text"),
      ("field",if i == 0 then "plpgsqlCommandText" else "plpgsqlCommandSecondArgument")]
  let result := if r.result == .scalar ⟨.text,[]⟩ then "text" else "jsonb"
  let initial := binding != "argument" || rule == "stock-probe"
  let conditions := [
    "A caller enters this installed declaration with the exact non-null inputs in declaration order. Registration is checked separately.",
    "PostgreSQL 16.15 stock PL/pgSQL, default search path and collations, unshadowed built-ins, empty user catalog and no hooks or concurrent changes.",
    "Reparse the entire supplied command and any concatenated utility statements. Privileges, data, planning, side effects and runtime exceptions remain external."] ++
    (if initial then ["Set plpgsqlInitialCatalog to true. The temporary namespace, prepared registry, foreign tables and event triggers start empty. Cleanup describes normal completion."] else [])
  let obligations := ["registered-declaration","non-null-inputs","command-resolution"] ++ needs
  Json.mkObj [
    ("kind","dynamic"),("stage","conditional-plpgsql-body"),("rule",toJson rule),
    ("conditions",toJson conditions),("obligations",toJson obligations),
    ("inputs",toJson inputs),("routineKind","function"),("resultTypes",toJson [result]),
    ("derivation",detail),("specialization",Json.mkObj [
      ("schema",toJson r.schema),("routine",toJson r.name),("binding",toJson binding),
      ("initialCatalog",toJson initial),("callerSupplied",false)])]

def report? (source : String) (stmt : Advanced.Statement) : Option Json := do
  return (← certify? source stmt).report

end SQLean.PLpgSQL.DynamicObligation
