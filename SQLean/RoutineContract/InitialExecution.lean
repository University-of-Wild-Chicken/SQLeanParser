import SQLean.PostgresScript
import SQLean.PgCatalogContract.Inventory
import SQLean.InitialCatalog.Query
import SQLean.InitialCatalog.Creation
import SQLean.InitialCatalog.Roles
import SQLean.ReplicationContract.Checker
import SQLean.RoleContract.Checker
import SQLean.SessionGucContract.Checker

/-! Static invocation checks for quoted SQL bodies in the initial cluster.
For utility programs we first validate the original stored text. Its CREATE
derivation does not establish that a utility may execute. The initial lookup
or transition is checked separately at the point the utility runs. -/
namespace SQLean.RoutineContract.InitialExecution
open Advanced SelectContract

private def context? (source : String) : Option StatementContract.Context := do
  let d ← Advanced.quotedRoutineHeader? source
  let s ← SQLean.InitialCatalog.creation? d
  return {profile := .basicV37, catalog := [], languageRoutines := some s}

def Registered (source : String) (r : Routine) : Prop :=
  ∃ ctx, context? source = some ctx ∧ Nonempty (PostgresScript.RegisteredSQL source r ctx)

def registration? (source : String) (r : Routine)
    (parsed : Advanced.parse source = .ok (.routine r)) : Option (PLift (Registered source r)) := do
  match hc : context? source with
  | none => none
  | some ctx =>
    let .ok cert := PostgresScript.registerSQL source r ctx 1024 parsed | none
    return ⟨⟨ctx,hc,⟨cert⟩⟩⟩

/-- Project the initial owner, columns and expanded relation ACL of the
selected ANALYZE target. System table names are resolved before execution. -/
def analyzeCaller : PLpgSQL.Caller :=
  let actor := "sqlean_test"
  let id := fun n => PrivilegeContract.ObjectId.mk .table n (some "pg_catalog")
  let acl := fun n => (PrivilegeContract.mask .table).map fun p =>
    (⟨id n, none, p, some actor, actor, false⟩ : PrivilegeContract.Entry)
  let cls := PgCatalogContract.relations.find? (·.name == "pg_class")
  let fields := (cls.toList.flatMap (·.fields)).map (·.name)
  let grants := fun n => acl n ++ [⟨id n,none,"select",none,actor,false⟩]
  { privileges := some {
      database := "postgres", currentUser := actor, sessionUser := actor
      roles := SQLean.InitialCatalog.roleNames, namespaces := SQLean.InitialCatalog.schemas
      searchPath := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"]
      objects := [⟨id "pg_am",actor,["oid","amname","amhandler","amtype"]⟩,⟨id "pg_class",actor,fields⟩]
      acl := grants "pg_am" ++ grants "pg_class" } }

private def analyzeShape (r : Routine) : Bool :=
  match r.body with
  | .quotedCommands [.maintenance ⟨false,[],[⟨⟨n,ns,none⟩,[]⟩]⟩] =>
    ["pg_am","pg_class"].contains n && ns.all (· == "pg_catalog") && r.result == .voidFunction
  | _ => false

/-- An SQL function executes inside an active transaction. Only the projected
SHOW lookup and a non-local search_path assignment use this environment. -/
def activeSettings? (cmd : GucCommand) : Option SessionGucContract.State := do
  let s ← SQLean.InitialCatalog.settings cmd
  return {s with phase := "active", snapshotTaken := true}

/-- The selected Boolean results are independent of the new search path.
The assignment is still observable after the call. No other continuation
can be checked in the old environment by this rule. -/
def searchPathTail? (r : Routine) : Option (GucCommand × Routine) := do
  let .quotedCommands [.guc cmd, .ordinary (.query q)] := r.body | none
  let .assign .implicit ["search_path"] (.values [.text name]) := cmd | none
  guard (exactIdentifier name && name.toList.all fun c => c.isLower || c == '_')
  let ⟨.select ⟨[.expression result _],none,none,[],none,false,[]⟩,
           [],false,[],none,none,[],false⟩ := q | none
  guard (result matches .literal (.bool _) | .isNull (.contextValue .currentUser) _)
  let .scalar t := r.result | none
  guard (routineType t == some .bool)
  return (cmd, {r with body := .quoted [.query q]})

/-- Both queries in the projection use the original input scope. The
row_number probe checks the complete window and frame. ARRAY checks the
argument of array_agg(int4) and gives the same int4[] result type. This
does not evaluate the offset or represent the aggregate's runtime value. -/
def windowProjection? (r : Routine) : Option Routine := do
  guard (headerSupported r && bodyAccessSupported r && r.defaults.isEmpty &&
    r.schema.all (fun ns => ns == "public" || ns == "pg_temp") &&
    r.properties.all (fun p => !(p matches .config _ | .leakproof _)))
  let [⟨some _,t,.input⟩] := r.arguments | none
  guard (routineType t == some .int64)
  SQLDefinition.arrayWindowProjection r

def utilityHeader (r : Routine) : Bool :=
  r.arguments.isEmpty && r.defaults.isEmpty && headerSupported r &&
    r.properties.all (fun p => !(p matches .config _ | .leakproof _)) &&
    (functionBehavior r).toOption.any (fun b => b.volatility == .volatile &&
      !b.securityDefiner && b.parallelSafety == "unsafe")

/-- Standalone SQL signature and return analysis. The quoted self-call sees
the routine being installed. Its type says nothing about termination.
Resolving an existing regclass checks the input OID but does not establish
that the relation is a sequence. -/
private def scalarResult (r : Routine) : Option (Option Diagnostic) := do
  guard (r.schema.all (· == "public") && !r.replace && r.defaults.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && signatureNamesValid r &&
    exactIdentifier r.name && r.arguments.all (·.mode == .input) &&
    headerSupported {r with properties := []})
  if !r.properties.isEmpty then
    let [.config (.set key (some value))] := r.properties | none
    guard ((key.toLower == "role" && value == "sqlean_test") ||
      (key.toLower == "default_text_search_config" && value == "english"))
    guard (r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩)
    let .quoted [.query ⟨.select ⟨[.expression (.literal (.int n)) _],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩] := r.body | none
    guard (n ≤ 2147483647)
    return none
  if let .atomicCommands [.procedureCall c] none := r.body then
    guard (r.result == .procedure && c.schema.isNone && c.name != r.name && !c.variadic &&
      c.namedArguments.isEmpty && c.modifier == .ordinary && c.orderBy.isEmpty)
    let [.column none n none] := c.arguments | none
    guard (r.arguments.any (·.name == some n))
    let err ← SQLean.InitialCatalog.QueryLookup.callFailure [c.name] c.arguments false
    return some ⟨"postgresql." ++ err.code,err.detail⟩
  guard (r.result == .scalar ⟨.int,[]⟩)
  match r.body with
  | .directReturn (.call [ns,_] [.column none n none]) =>
    guard (SQLean.InitialCatalog.unknownSchema ns && exactIdentifier ns &&
      r.arguments.any (·.name == some n))
    return some ⟨"postgresql.3F000",s!"No schema named '{ns}'"⟩
  | .directReturn .null =>
    return some ⟨"postgresql.42P13","An untyped NULL result resolves to text before return assignment"⟩
  | .directReturn (.call ["nextval"] [.literal (.text name)]) =>
    guard (name == "pg_class" && r.arguments.isEmpty)
    return none
  | .quoted [.query ⟨.select ⟨[.expression (.call [name] args) _],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩] =>
    guard r.arguments.isEmpty
    if name == r.name && args.isEmpty then
      guard (!SQLean.InitialCatalog.routineNames.contains name && !SQLean.InitialCatalog.catalogNames.contains name)
      return none
    let [.literal (.text raw)] := args | none
    guard (name == "int4" && LiteralInput.classify .int32 raw == .accepted)
    return none
  | _ => none

inductive Valid (source : String) (r : Routine) : Prop where
  | window (projection : windowProjection? r = some p)
      (body : DeclaredCertificate .basicV37 [] p) : Valid source r
  | analyze (created : Registered source r) (header : utilityHeader r = true)
      (target : analyzeShape r = true)
      (body : DeclaredCertificate .basicV37 [] r analyzeCaller) : Valid source r
  | searchPath (created : Registered source r) (header : utilityHeader r = true)
      (tail : searchPathTail? r = some (cmd,q)) (settings : activeSettings? cmd = some s)
      (transition : SessionGucContract.Certificate s cmd)
      (body : DeclaredCertificate .basicV37 [] q) : Valid source r

private def utilityConditions : List String :=
  ["The bootstrap superuser sqlean_test uses the stock SQL validator and catalog OIDs in postgres, with check_function_bodies enabled.",
   "Invocation follows creation with no intervening catalog or session changes, no parallel worker and no surrounding security restriction."]

private def failedLookup {α : Type} (checked : Except Failure α) (message : String) :
    Option Diagnostic := do
  let .error (.invalid d) := checked | none
  guard (d.code == "postgresql.42704")
  return ⟨d.code, message⟩

/-- The absence of a local subscription is checked before a change to
its publication set can access a publisher or perform a refresh. -/
private def replication : ReplicationContract.State :=
  { actor := "sqlean_test", superuser := true, ownedRoles := ["sqlean_test"]
    database := "postgres", databaseCreate := true, mayCreateSubscription := true
    schemas := SQLean.InitialCatalog.schemas, usableSchemas := ["pg_catalog","public"]
    searchPath := ["pg_catalog","public"], currentSchema := some "public"
    relations := [], publications := [], subscriptions := [] }

private def firstUtilityFailure? (r : Routine) : Option Diagnostic := do
  guard (r.arguments.isEmpty && r.defaults.isEmpty && headerSupported r &&
    (r.result == .voidFunction || r.result == .procedure) &&
    r.properties.all (fun p => !(p matches .config _ | .leakproof _)))
  let b ← (functionBehavior r).toOption
  guard (b.volatility == .volatile && b.parallelSafety == "unsafe")
  let .quotedCommands (first :: tail) := r.body | none
  match first with
  | .guc cmd =>
    -- A successful SHOW cannot install a custom setting for a later SHOW.
    let (probe,rest) ← match cmd,tail with
      | .show _, .guc next :: rest => do
        let initial ← activeSettings? cmd
        guard (SessionGucContract.check initial cmd).isOk
        pure (next,rest)
      | _,_ => pure (cmd,tail)
    let .readPath true [ns,key] := probe | none
    guard (!b.securityDefiner && ns.toLower != "plpgsql" && exactIdentifier ns && exactIdentifier key &&
      rest.all (fun c => c matches .guc (.readPath true _)))
    let s ← activeSettings? probe
    failedLookup (SessionGucContract.check s probe)
      "The setting requested by SHOW is absent at invocation"
  | .role cmd =>
    -- GRANT resolves the named member even when the granted role is
    -- itself absent. Do not generalize to PUBLIC, aliases or grantors.
    let ⟨.role,.membership ⟨role,.named member,none,.grant []⟩⟩ := cmd | none
    guard (tail.isEmpty && role != "public" && member != "public" && exactIdentifier role && exactIdentifier member &&
      (!SQLean.InitialCatalog.roleNames.contains member || !SQLean.InitialCatalog.roleNames.contains role))
    let s := SQLean.InitialCatalog.roleState
    failedLookup (RoleContract.check (some s.schema) (some s.roles) cmd)
      "A required role in the grant is absent at invocation"
  | .replication cmd =>
    let .subscriptionMembers name .set [pub] [⟨"refresh",some "true",false⟩] := cmd | none
    guard (tail.isEmpty && !b.securityDefiner && exactIdentifier name && exactIdentifier pub)
    failedLookup (ReplicationContract.check (some replication) cmd 1024)
      "The subscription is absent at invocation"
  | _ => none

/-- Even an invocation refusal requires successful registration of the
same source and an observed failure in the initial utility lookup. -/
inductive Judgment (source : String) (r : Routine) : Option Diagnostic → Prop where
  | scalar (decision : scalarResult r = some d) : Judgment source r d
  | accepted (witness : Valid source r) : Judgment source r none
  | rejected (created : Registered source r) (first : firstUtilityFailure? r = some d) :
      Judgment source r (some d)

structure Result (source : String) where
  failure : Option Diagnostic
  conditions : List String
  checked : ∃ r, Advanced.parse source = .ok (.routine r) ∧ Judgment source r failure

private def accepted {source : String} {r : Routine} (parsed : Advanced.parse source = .ok (.routine r))
    (witness : Valid source r) (conditions : List String) : Result source :=
  ⟨none, conditions, ⟨r,parsed,.accepted witness⟩⟩

private def decideBody (source : String) (r : Routine) (reason : String)
    (parsed : Advanced.parse source = .ok (.routine r)) : Option (Result source) := do
  match decision : scalarResult r with
  | some d => return ⟨d, ["Stock SQL validator and bootstrap identity, fresh function name and no competing overloads. Only body analysis is checked. Recursive termination, relation kind at sequence access and execution remain external."],
      ⟨r,parsed,.scalar decision⟩⟩
  | none => pure ()
  if reason == "window.declarations" then
    match shape : windowProjection? r with
    | none => none
    | some p =>
      let body ← (checkDeclared .basicV37 [] p).toOption
      return accepted parsed (.window shape body)
        ["The declared schema and signature are available. The result type does not guarantee that runtime frame offsets are non-null and nonnegative."]
  let created ← registration? source r parsed
  if reason == "maintenance.catalog" then
    if header : utilityHeader r then
      if target : analyzeShape r then
        let body ← (checkDeclared .basicV37 [] r 1024 analyzeCaller).toOption
        return accepted parsed (.analyze created.down header target body) utilityConditions
    none
  match failure : firstUtilityFailure? r with
  | some d => return ⟨some d,utilityConditions,⟨r,parsed,.rejected created.down failure⟩⟩
  | none => pure ()
  if header : utilityHeader r then
    match tail : searchPathTail? r with
    | none => none
    | some (cmd,q) =>
      match settings : activeSettings? cmd with
      | none => none
      | some s =>
        let transition ← (SessionGucContract.check s cmd).toOption
        let body ← (checkDeclared .basicV37 [] q).toOption
        return accepted parsed (.searchPath created.down header tail settings transition body)
          (utilityConditions ++ ["SET search_path changes the session setting. The following Boolean result uses no schema lookup."])
  else none

def check? (source : String) (r : Routine) (reason : String) : Option (Result source) := do
  guard (["window.declarations","maintenance.catalog","routine_utility_execution","routine_property",
    "function_signature","routine_return","call_environment"].contains reason)
  match parsed : Advanced.parse source with
  | .ok (.routine actual) =>
    guard (actual == r)
    decideBody source actual reason parsed
  | _ => none

end SQLean.RoutineContract.InitialExecution
