import SQLean.RoutineContract.InitialExecution

/-! A supplied list of table descriptors says nothing about role membership,
language validators, GUC hooks, procedure overloads or publication ownership.
Recover the precise prerequisite from the declaration or command tree and
check the same registration independently under the bootstrap snapshot. -/
namespace SQLean.RoutineContract.SQLInstallation
open Advanced LanguageRoutineContract
open Lean (Json toJson)

inductive Need where
  | conflictingBodies | sourcePair | window (procedure : Bool)
  | transform (types : List DataType)
  | setting (key value : String)
  | show (settings : List (List Name))
  | searchPath (name : Name)
  | grant (role member : Name) (definer : Bool)
  | subscription (target publication : Name)
  | analyze (ns : Option Name) (relation : Name)

def Need.detail : Need → String × List String × Json
  | .conflictingBodies => ("as-and-inline",["single-source"],Json.null)
  | .sourcePair => ("two-as-strings",["one-sql-body"],Json.null)
  | .window procedure => ("window",["window-function-kind","sql-validator"],
      Json.mkObj [("procedure",toJson procedure)])
  | .transform ts => ("transform",["type-oids","language-transforms"],toJson (ts.map DataType.toSql))
  | .setting k v => ("setting",["configuration-hook","installation-privilege"],
      Json.mkObj [("name",toJson k),("value",toJson v)])
  | .show settings => ("show",["installed-session-settings"],toJson settings)
  | .searchPath n => ("set-search-path",["active-session","setting-privilege"],toJson n)
  | .grant role member definer => ("grant",["membership-inventory","effective-grantor"],
      Json.mkObj [("role",toJson role),("member",toJson member),("securityDefiner",toJson definer)])
  | .subscription name pub => ("subscription",["subscription-owner","publication-refresh-context"],
      Json.mkObj [("subscription",toJson name),("publication",toJson pub)])
  | .analyze ns rel => ("analyze",["relation-visibility","maintenance-privilege"],
      Json.mkObj [("schema",toJson ns),("name",toJson rel)])

private def declaration? (d : RoutineDeclaration) : Option Need := do
  guard (d.languages == ["sql"] && d.sources.length == 1)
  if d.hasInlineBody then return .conflictingBodies
  if d.source.any (·.second.isSome) then return .sourcePair
  if d.isWindow then return .window (d.result == .procedure)
  let [ts] := d.clauses.filterMap (fun | .transforms ts => some ts | _ => none) | none
  guard (!ts.isEmpty)
  return .transform ts

private def body? (r : Routine) : Option Need := do
  match r.properties with
  | [.config (.set k (some v))] | [.parallelSafety "safe",.config (.set k (some v))] =>
    guard (["default_text_search_config","role","transaction_read_only"].contains k)
    return .setting k v
  | _ => pure ()
  let .quotedCommands commands := r.body | none
  match commands with
  | [.guc (.assign .implicit ["search_path"] (.values [.text n])),.ordinary (.query _)] =>
    guard (InitialExecution.searchPathTail? r).isSome
    return .searchPath n
  | [.role ⟨.role,.membership ⟨role,.named member,none,.grant []⟩⟩] =>
    return .grant role member (← (functionBehavior r).toOption).securityDefiner
  | [.replication (.subscriptionMembers n .set [pub] [⟨"refresh",some "true",false⟩])] =>
    return .subscription n pub
  | [.maintenance ⟨false,[],[⟨⟨n,ns,none⟩,[]⟩]⟩] => return .analyze ns n
  | _ =>
    guard (!commands.isEmpty)
    let keys ← commands.mapM fun | .guc (.readPath true path) => some path | _ => none
    return .show keys

def plan? (source : String) : Advanced.Statement → Option (RoutineDeclaration × Need)
  | .routineDeclaration d => return (d,← declaration? d)
  | .routine r => do
    let d ← Advanced.quotedRoutineHeader? source
    guard (d.languages == ["sql"] && d.name == r.name && d.schema == r.schema &&
      d.properties == r.properties && d.arguments == r.arguments && d.result == r.result)
    return (d,← body? r)
  | _ => none

/-- Registration includes the original source text. A utility command
can be registered before its execution-time environment is available. -/
def register (s : State) (source : String) (d : RoutineDeclaration) :
    Except SelectContract.Failure ProcRow :=
  let ctx : StatementContract.Context := {profile := .basicV37, catalog := [], languageRoutines := some s}
  (PostgresScript.registeredRow? source ctx 1024).getD
    ((LanguageRoutineContract.check (some s) d [] 1024).map (·.certificate.row))

inductive Verdict where
  | valid (row : ProcRow)
  | refused (problem : SelectContract.Diagnostic)

def Verdict.toResult : Verdict → Except SelectContract.Failure ProcRow
  | .valid row => .ok row
  | .refused issue => .error (.invalid issue)

structure Request (source : String) (stmt : Advanced.Statement) where
  actual : Advanced.Statement
  parsed : Advanced.parse source = .ok actual
  same : (actual == stmt) = true
  declaration : RoutineDeclaration
  need : Need
  linked : plan? source actual = some (declaration,need)
  stock : State
  fresh : InitialCatalog.creation? declaration = some stock
  answer : Verdict
  installed : register stock source declaration = answer.toResult

theorem Request.unique {source stmt} (req : Request source stmt)
    {a b : ProcRow} (lhs : register req.stock source req.declaration = .ok a)
    (rhs : register req.stock source req.declaration = .ok b) : a = b :=
  Except.ok.inj (lhs.symm.trans rhs)

def request? (source : String) (stmt : Advanced.Statement) : Option (Request source stmt) := do
  match parsed : Advanced.parse source with
  | .ok actual =>
    if same : actual == stmt then
      match linked : plan? source actual with
      | some (d,n) =>
        match fresh : InitialCatalog.creation? d with
        | some s =>
          match installed : register s source d with
          | .ok row => return ⟨actual,parsed,same,d,n,linked,s,fresh,.valid row,installed⟩
          | .error (.invalid issue) => return ⟨actual,parsed,same,d,n,linked,s,fresh,.refused issue,installed⟩
          | _ => none
        | none => none
      | none => none
    else none
  | _ => none

def Request.report {source stmt} (req : Request source stmt) : Json :=
  let (rule,needs,detail) := req.need.detail
  let fresh := match req.answer with
    | .valid row => Json.mkObj [("status","valid"),("languageOid",toJson row.language),
        ("argumentOids",toJson row.args),("resultOid",toJson row.result)]
    | .refused issue => Json.mkObj [("status","invalid"),("diagnostic",toJson issue.code)]
  Json.mkObj [("kind","sql-installation"),("stage","conditional-sql-creation"),
    ("routine",toJson req.declaration.name),("rule",toJson rule),("detail",detail),
    ("freshRegistration",fresh),("obligations",toJson ("languageRoutineState" :: needs)),
    ("conditions",toJson (InitialCatalog.creationConditions ++ [
      "Only the fresh registration field uses these bootstrap assumptions. Use the actual language, namespace, type and overload inventory for a supplied registration. Each installed utility also needs its own invocation context."]))]

/-- A named window over a stock generate_series range and a positional
frame bound uses neither user relation lookup nor installation state. -/
structure Window (r : Routine) where
  projection : Routine
  checked : InitialExecution.windowProjection? r = some projection
  body : DeclaredCertificate .basicV37 [] projection

def window? (r : Routine) : Option (Window r) := do
  match checked : InitialExecution.windowProjection? r with
  | some p => return ⟨p,checked,← (checkDeclared .basicV37 [] p).toOption⟩
  | none => none

end SQLean.RoutineContract.SQLInstallation
