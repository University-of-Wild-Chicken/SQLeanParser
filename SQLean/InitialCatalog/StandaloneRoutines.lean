import SQLean.InitialCatalog.ExternalRegistration
import SQLean.InitialCatalog.ExtensionRoutine
import SQLean.PLpgSQL.InitialUtilities
import SQLean.PLpgSQL.InitialValidator

/-! Registration in an independent fresh cluster. These rules never infer
a caller's role, installation or schema grants from an empty table list.
Only an anonymous block proceeds beyond registration to first use. -/
namespace SQLean.InitialCatalog.StandaloneRoutines
open Advanced LanguageRoutineContract
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .routineDeclaration _ | .quotedRoutine .. | .routine _ | .doBlock _ => true
  | _ => false

structure Outcome where
  rule : String
  stage : String
  conditions : List String
  issue : Option SelectContract.Diagnostic
  output : Option Json := none
  facts : List (String × Json) := []
  extra : List (String × Json) := []
  unchanged : Bool := false

private def stage (d : RoutineDeclaration) :=
  if d.languages == ["sql"] then "sql-creation"
  else if d.languages == ["plpgsql"] then "plpgsql-creation" else "language-creation"

private def decision? (d : RoutineDeclaration) (rule : String) (conditions : List String)
    (res : Except SelectContract.Failure ProcRow) : Option Outcome := do
  let base : Outcome := {
    rule, stage := stage d, conditions := creationConditions ++ conditions,
    issue := none, facts := [("routine",toJson d.name),("languages",toJson d.languages)]}
  match res with
  | .ok row =>
    guard (row.name == d.name && row.result != 0)
    return {base with output := some row.reportJson}
  | .error (.invalid err) =>
    guard (err.code.startsWith "postgresql.")
    return {base with issue := some err}
  | _ => none

private def shell (schema name : String) := Json.mkObj [
  ("schema",toJson schema), ("name",toJson name), ("defined",false), ("allocation","fresh-shell")]

/-- The pinned binary allocates the absent base type as a shell even
when the spelling names an array. Its identity has no array companion.
Keep this observed release behavior distinct from the grammar pin. -/
private def arrayShell? (d : RoutineDeclaration) : Option Outcome := do
  guard (d.languages == ["internal"])
  let .scalar t := d.result | none
  guard t.name.isArray
  let s ← externalCreation? d
  let name ← shellResult? s d
  let reg ← (check (some s) d [] 1024).toOption
  let row := reg.certificate.row
  guard (row.result == 0)
  let diff := Json.mkObj [("release","REL_16_15"),("grammarSourceCommit","f0595c3d839debdb140903621c1b44a4f4d86256"),
    ("sourceSqlstate","42704")]
  return {rule := "array-shell", stage := stage d, issue := none
          conditions := creationConditions ++ ExternalRegistration.conditions d ++
            ["Use the PostgreSQL 16.15 binary's shell allocation for a missing array base name. The result is the undefined base type."]
          output := some (row.reportJson.setObjVal! "result" (shell "public" name))
          facts := [("routine",toJson d.name),("shell",shell "public" name)]
          extra := [("arrayShellResolution",diff)]}

/-- A symbolic type identity used only in the result slot of the validator.
The output replaces this private identifier with the allocated name. -/
private def allocated (s : State) (name : Name) : State :=
  {s with types := ⟨17000,"pg_catalog",name,true,true,none,some false⟩ :: s.types
          freshShellTypes := false}

structure ShellRegistration (d : RoutineDeclaration) where
  context : ExtensionRoutine.Context
  inventory : ExtensionRoutine.context? d = some context
  name : Name
  target : d.result = .scalar ⟨.named (some "pg_catalog") name,[]⟩
  absent : typeOid context.state ⟨.named (some "pg_catalog") name,[]⟩ = .error (.sql "42704")
  rights : context.state.superuser = true ∧ context.state.createSchemas.contains "pg_catalog" = true
  inputs : Parameters
  resolved : parameters context.state d = .ok inputs
  registered : Registered (some (allocated context.state name)) d
  accepted : check (some (allocated context.state name)) d [] 1024 = .ok registered
  result : registered.certificate.row.result = 17000
  preserved : registered.certificate.row.args = inputs.inputs

private def shellRegistration? (d : RoutineDeclaration) : Option (ShellRegistration d) := do
  guard (d.schema.all (· == "public") && d.defaults.isEmpty && d.arguments.all (·.mode == .input))
  let ⟨ctx,h⟩ ← (ExtensionRoutine.context? d).attach
  match shape : d.result with
  | .scalar ⟨.named (some "pg_catalog") n,[]⟩ =>
    guard (ConversionContract.nameOk n && !n.startsWith "_pg_")
    if rights : ctx.state.superuser = true ∧ ctx.state.createSchemas.contains "pg_catalog" = true then
      match missing : typeOid ctx.state ⟨.named (some "pg_catalog") n,[]⟩ with
      | .error (.sql "42704") =>
        match args : parameters ctx.state d with
        | .ok inputs =>
          match accepted : check (some (allocated ctx.state n)) d [] 1024 with
          | .ok reg =>
            if result : reg.certificate.row.result = 17000 ∧ reg.certificate.row.args = inputs.inputs then
              return ⟨ctx,h,n,shape,missing,rights,inputs,args,reg,accepted,result.1,result.2⟩
            none
          | _ => none
        | _ => none
      | _ => none
    else none
  | _ => none

private def catalogShell? (d : RoutineDeclaration) : Option Outcome := do
  let cert ← shellRegistration? d
  let typ := shell "pg_catalog" cert.name
  return {rule := "catalog-shell", stage := stage d, issue := none
          conditions := ExtensionRoutine.conditions ++
            ["The bootstrap superuser can allocate a new undefined shell in pg_catalog. Its fresh OID is symbolic, with no array or element type. No code is invoked."]
          output := some (cert.registered.certificate.row.reportJson.setObjVal! "result" typ)
          facts := [("routine",toJson d.name),("shell",typ),("symbol",toJson cert.context.symbol),
            ("library",toJson cert.context.library)]}

/-- Positive allowlists are not exhaustive. Missing objects have separate
negative observations. Signature lookup precedes the loader in check. -/
private def linkFailure? (d : RoutineDeclaration) : Option Outcome := do
  guard (ConversionContract.nameOk d.name && !routineNames.contains d.name && !d.name.startsWith "_pg_" &&
    d.schema.all (· == "public") && d.result == .scalar ⟨.text,[]⟩ && d.sources.length == 1 &&
    d.defaults.isEmpty && d.writtenTypes.isEmpty && d.typeColumns.isEmpty && !d.hasInlineBody &&
    d.clauses.all fun | .language _ | .source _ => true | _ => false)
  let [⟨_,t,.input⟩] := d.arguments | none
  let s ← initialRoutineState [d.name]
  let lang ← match d.languages with
    | ["internal"] => some (Language.mk "internal" 12 false true 2246 0)
    | ["c"] => some (Language.mk "c" 13 false true 2247 0)
    | _ => none
  let (symbol,path) ← (bodyStrings lang d.name d.source).toOption
  let base := {s with languages := lang :: s.languages}
  let (state,rule,expected,condition) ← match typeOid s t,lang.oid,path with
    | .error (.sql "42704"),_,_ =>
      guard (t.name matches .named none _)
      pure (base,"missing-input","42704","The unqualified input type is absent from both visible schemas. No loader observation is needed.")
    | .ok 25,13,some "$libdir/unlisted_module" =>
      pure ({base with absentLibraries := ["$libdir/unlisted_module"]},"missing-library","58P01",
        "Neither $libdir/unlisted_module nor its platform-suffixed object exists. No preload or alias supplies it.")
    | .ok 25,13,some "$libdir/fuzzystrmatch" =>
      guard (symbol == "unlisted_symbol")
      pure ({base with libraries := [⟨"$libdir/fuzzystrmatch",["dmetaphone"],[symbol]⟩]},"missing-export","42883",
        "The pinned fuzzystrmatch module loads successfully. Neither the module nor its dependency scope exports unlisted_symbol.")
    | .ok 25,12,none =>
      guard (symbol == "unlisted_symbol")
      pure ({base with absentInternal := [symbol]},"missing-internal","42883",
        "The pinned server's internal function table has no entry named unlisted_symbol.")
    | _,_,_ => none
  let answer ← decision? d rule [condition] ((check (some state) d [] 1024).map (·.certificate.row))
  guard (answer.issue.any (·.code == "postgresql." ++ expected))
  return {answer with facts := answer.facts ++ [("symbol",toJson symbol),("library",toJson path),
    ("loaderReached",toJson (rule == "missing-library" || rule == "missing-export"))]}

private def inline? (source reason : String) (b : PLProgram) : Option Outcome := do
  guard (["plpgsql_constraint","index_environment","call_environment","extension.catalog",
    "plpgsql_nested_function"].contains reason)
  let stored ← inlinePLSource? source
  let state ← initialRoutineState []
  let _ ← (checkPLAccess (some state)).toOption
  let _ ← (PostgresScript.PLDefinition.checkBlock stored b
    (PostgresScript.PLDefinition.inlineContext (some state))).toOption
  let cert ← PLpgSQL.InitialUtilities.check? b reason
  let (issue,detail) := match cert.outcome with
    | .error d => (some d,[])
    | .ok note => (none,[note])
  return {rule := "first-utility", stage := "plpgsql-first-use", issue
          unchanged := issue.isNone && reason != "plpgsql_nested_function"
          extra := if reason == "plpgsql_nested_function" then [("catalogUnchanged",false)] else []
          facts := [("compiled",true),("operation",toJson reason)]
          conditions := ["A fresh PostgreSQL 16.15 cluster with default settings, bootstrap privileges, stock pg_catalog, an empty public schema and only plpgsql installed. No hooks or prior changes. The anonymous block compiles first."] ++ detail}

private def derive? (source reason : String) (stmt : Advanced.Statement) : Option Outcome := do
  match stmt with
  | .routine r =>
    guard (reason == "plpgsql.creation_catalog" && (r.body matches .plpgsql _))
    let d ← quotedRoutineHeader? source
    let state ← creation? d
    let res ← PLpgSQL.InitialValidator.row? source state
    decision? d "pl-validator" [] res
  | .doBlock b => inline? source reason b
  | .routineDeclaration d | .quotedRoutine d _ =>
    guard (reason == "language_routine.catalog")
    if let some result := ExternalRegistration.check? source then
      if let some outcome := decision? d "registration" (ExternalRegistration.conditions d) result then
        return outcome
    arrayShell? d <|> catalogShell? d <|> linkFailure? d
  | _ => none

structure Certificate (source reason : String) (stmt : Advanced.Statement) where
  parsed : Advanced.Statement
  outer : Advanced.parse source = .ok parsed
  same : (parsed == stmt) = true
  outcome : Outcome
  verified : derive? source reason stmt = some outcome

def check? (source reason : String) (stmt : Advanced.Statement) : Option (Certificate source reason stmt) := do
  guard (relevant stmt)
  match outer : Advanced.parse source with
  | .ok parsed =>
    if same : parsed == stmt then
      let ⟨answer,h⟩ ← (derive? source reason stmt).attach
      return ⟨parsed,outer,same,answer,h⟩
    none
  | _ => none

variable {source reason : String} {stmt : Advanced.Statement}
def Certificate.report (c : Certificate source reason stmt) :=
  Json.mkObj (("rule",toJson c.outcome.rule) :: c.outcome.facts)
def Certificate.fields (c : Certificate source reason stmt) :=
  [("stage",toJson c.outcome.stage)] ++ c.outcome.output.toList.map (fun row => ("outputRoutine",row)) ++ c.outcome.extra
def Certificate.issue (c : Certificate source reason stmt) := c.outcome.issue
def Certificate.conditions (c : Certificate source reason stmt) := c.outcome.conditions
def Certificate.unchanged (c : Certificate source reason stmt) := c.outcome.unchanged
def Certificate.profile (_ : Certificate source reason stmt) :=
  if stmt matches .doBlock _ then PLpgSQL.profileName else LanguageRoutineContract.profileName

end SQLean.InitialCatalog.StandaloneRoutines
