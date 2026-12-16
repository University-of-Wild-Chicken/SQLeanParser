import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.ObjectAlterations
import SQLean.RoutineContract.Spec
import SQLean.SelectContract.Checker
import SQLean.SchemaJson
import SQLean.SequenceContract.Spec

/-!
PostgreSQL 16.15 option checks with an explicit table catalog. A relation
list says nothing about the contents of pg_type, pg_proc or pg_settings.
Only inspect a command up to the first step which needs an unknown object.
A quoted SQL utility is checked at invocation, after checking that its
definition can omit an SQL result. This never proves registration.
-/
namespace SQLean.SuppliedUtility
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-utility-options-v0.1"

inductive Problem where
  | maintenance | encoding | interval | intervalOverflow | template | configuration
  | duplicate | sequenceBounds | overflow | sequenceType | foreignLike | aggregate | missingResult
  deriving DecidableEq

def Problem.state : Problem → String
  | .maintenance | .configuration | .duplicate => "42601"
  | .encoding | .sequenceBounds | .sequenceType => "22023"
  | .overflow => "22003"
  | .interval => "22007"
  | .intervalOverflow => "22015"
  | .template => "42P17"
  | .foreignLike => "0A000"
  | .aggregate | .missingResult => "42P13"

def Problem.message : Problem → String
  | .maintenance => "Invalid CLUSTER or REINDEX option"
  | .encoding => "Unrecognized client encoding"
  | .interval => "Invalid time zone interval"
  | .intervalOverflow => "Time zone interval field is out of range"
  | .template => "A text search dictionary requires a template"
  | .configuration => "Unknown text search configuration parameter"
  | .duplicate => "Conflicting or redundant sequence options"
  | .sequenceType => "The sequence requires smallint, integer or bigint"
  | .sequenceBounds => "Invalid sequence parameter combination"
  | .overflow => "The sequence option lies outside the bigint range"
  | .foreignLike => "LIKE is not supported when creating foreign tables"
  | .aggregate => "An aggregate requires a transition state type"
  | .missingResult => "A utility statement cannot supply a scalar SQL function result"

inductive Outcome where
  | show (columns : List OutputColumn)
  | reject (problem : Problem)

private abbrev idOK := TableNamespace.idOK

/-- DefElem values in the CLUSTER and REINDEX option lists are processed
before target lookup. A prior TABLESPACE or indeterminate Boolean prevents
relying on a failure later in the list. -/
private def flagError : IndexMaintenance → Bool
  | .cluster opts _ => (MaintenanceContract.Indexes.flags true opts matches .error .syntax)
  | .reindex opts _ => (MaintenanceContract.Indexes.flags false opts matches .error .syntax)

private def badEncoding : GucCommand → Bool
  | .special _ (.names (some v)) =>
    idOK v && v.toList.all (fun c => c.toNat < 128) && (PostgresEncoding.resolve v).isNone
  | _ => false

private def interval? : GucCommand → Option Problem
  | .special _ (.timeZone (.interval v leading fields none)) => do
    return if ← InitialCatalog.EarlyUtility.intervalOverflow? v leading fields then .intervalOverflow else .interval
  | _ => none

private def ordinaryName : List Name → Bool
  | [n] | ["public", n] => idOK n
  | _ => false

private def noTemplate (d : SearchDefinition) :=
  d.kind == .dictionary && ordinaryName d.name && !d.options.isEmpty &&
    d.options.all (fun o => idOK o.name && o.name.toLower != "template")

private def badConfiguration (d : SearchDefinition) :=
  d.kind == .configuration && ordinaryName d.name &&
    d.options.head?.any (fun o => idOK o.name && !["parser","copy"].contains o.name.toLower)

/-- Without IF NOT EXISTS, init_params runs before relation creation
and before resolving an explicit target namespace. Restrict numeric
overflow to a singleton, so mixed errors do not require a precedence rule.
OWNED BY and user type lookups stay with the full sequence contract. -/
private def sequence? (c : SequenceDDL) : Option Problem := do
  guard (c.create && !c.conditional && c.target.schema.all idOK && idOK c.target.name &&
    c.persistence == .permanent)
  let opts := c.options
  if opts matches [.asNamed ["text"]] | [.asNamed ["pg_catalog","text"]] then
    return .sequenceType
  guard (opts.all (fun o => SequenceContract.regularOption o && !(o matches .owned _)))
  unless opts.all SequenceContract.numberInRange do
    guard (opts.length == 1)
    return .overflow
  unless (opts.map SequenceContract.optionKey).Nodup do return .duplicate
  guard (!(SequenceContract.parameters none opts).legal)
  return .sequenceBounds

private def forbiddenLike (t : ForeignTableDefinition) : Bool :=
  !t.guarded && ordinaryName t.target.path && t.target.indirection.isEmpty &&
    t.origin == .ordinary [] && idOK t.server &&
    t.elements.head?.any (fun el => el matches .table (.like _ _))

/-- CREATE AGGREGATE warns on unknown attributes, then requires
STYPE. Neither an implicit value nor the explicit NONE token causes
type or function lookup for an ignored attribute. The known key set
includes the legacy aliases STYPE1, SFUNC1 and INITCOND1. -/
private def noStateType (path : List Name) (args : AggregateDeclaration)
    (opts : List DefinitionOption) :=
  ordinaryName path && (args matches .legacy | .arguments [] none) &&
    !opts.isEmpty && opts.all (fun o =>
      (o.value.isNone || o.value == some .noneKeyword) &&
      InitialCatalog.ObjectAlterations.ignoredAttribute ⟨o.name.toLower,none⟩)

inductive Command : Advanced.Statement → Outcome → Prop where
  | showAll (descriptor : InitialCatalog.EarlyUtility.Registry .showAll "SHOW" columns) :
      Command (.guc .showAll) (.show columns)
  | named (registered : InitialCatalog.registryColumn g = some name) :
      Command (.guc g) (.show [⟨name,⟨.text,false⟩,some .databaseDefault⟩])
  | encoding (bad : badEncoding g = true) : Command (.guc g) (.reject .encoding)
  | interval (bad : interval? g = some problem) : Command (.guc g) (.reject problem)
  | index (bad : flagError cmd = true) : Command (.indexMaintenance cmd) (.reject .maintenance)
  | template (bad : noTemplate d = true) : Command (.searchDefinition d) (.reject .template)
  | configuration (bad : badConfiguration d = true) :
      Command (.searchDefinition d) (.reject .configuration)
  | sequence (bad : sequence? c = some problem) : Command (.sequenceDDL c) (.reject problem)
  | foreignLike (bad : forbiddenLike t = true) :
      Command (.foreignTable (.define t)) (.reject .foreignLike)
  | aggregate (bad : noStateType path args opts = true) :
      Command (.callableDefinition (.aggregate false path args opts)) (.reject .aggregate)

private def command? : (s : Advanced.Statement) → Option {out // Command s out}
  | .guc .showAll => some ⟨.show [⟨"name",⟨.text,false⟩,some .databaseDefault⟩,
      ⟨"setting",⟨.text,true⟩,some .databaseDefault⟩,
      ⟨"description",⟨.text,true⟩,some .databaseDefault⟩],.showAll .show⟩
  | .guc g =>
    if bad : badEncoding g then some ⟨_,.encoding bad⟩
    else match bad : interval? g with
      | some _ => some ⟨_,.interval bad⟩
      | none => match InitialCatalog.registryColumn? g with
        | some c => some ⟨_,.named c.property⟩
        | none => none
  | .indexMaintenance cmd => if h : flagError cmd then some ⟨_,.index h⟩ else none
  | .searchDefinition d =>
    if bad : noTemplate d then some ⟨_,.template bad⟩
    else if bad : badConfiguration d then some ⟨_,.configuration bad⟩
    else none
  | .sequenceDDL c =>
    match h : sequence? c with
    | some _ => some ⟨_,.sequence h⟩
    | none => none
  | .foreignTable (.define t) => if h : forbiddenLike t then some ⟨_,.foreignLike h⟩ else none
  | .callableDefinition (.aggregate false path args opts) =>
    if h : noStateType path args opts then some ⟨_,.aggregate h⟩ else none
  | _ => none

inductive Site where
  | standalone | body | pendingRegistration
  deriving DecidableEq, BEq

/-- All commands before the last are SHOW ALL and have no catalog or
session effects. No result rows escape a procedure or a void routine. -/
structure Plan where
  site : Site
  index : Nat
  last : Advanced.Statement
  needsResult : Bool

private def body? (site : Site) (r : Routine) (cs : List Advanced.Statement) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.defaults.isEmpty && r.properties.isEmpty &&
    r.arguments.all (fun a => a.mode == .input && RoutineContract.signatureType a.type) &&
    (r.result matches .voidFunction | .procedure | .scalar _))
  let last :: rest := cs.reverse | none
  guard (rest.all (fun cmd => cmd matches .guc .showAll))
  return ⟨site,cs.length,last,!RoutineContract.bodyOutputFits r none⟩

private def plan? : Advanced.Statement → Option Plan
  | .routine r => do
    let .quotedCommands cs := r.body | none
    let commands ← cs.mapM fun
      | .guc cmd => some (Advanced.Statement.guc cmd)
      | _ => none
    body? .body r commands
  | .quotedRoutine d cs => do
    guard (d.parsedBody.isNone && d.languages == ["sql"] && d.clauses.length == 2 &&
      d.source.any (fun s => s.second.isNone))
    body? .pendingRegistration {
      name := d.name, schema := d.schema, replace := d.replace,
      arguments := d.arguments, result := d.result, defaults := d.defaults,
      typeColumns := d.typeColumns, writtenTypes := d.writtenTypes, body := .quoted [] } cs
  | s => some ⟨.standalone,1,s,false⟩

private def tablesOnly (schema : String) : Bool :=
  match Json.parse schema >>= Json.getObj? with
  | .ok fields => fields.size == 1 && (fields.get? "tables").isSome
  | _ => false

structure Certificate (schema : String) (s : Advanced.Statement) where
  catalog : Catalog
  decoded : Advanced.decodeCatalogJson schema = .ok catalog
  supplied : tablesOnly schema = true
  environment : EnvironmentEvidence .basicV37 catalog []
  plan : Plan
  projection : plan? s = some plan
  final : Outcome
  command : Command plan.last final

/-- check_sql_fn_retval precedes utility execution. Even a SHOW with a
visible RowDescription is not a SQL function return query. -/
def Certificate.outcome (cert : Certificate schema s) : Outcome :=
  if cert.plan.needsResult then .reject .missingResult else cert.final

theorem validation_first (cert : Certificate schema s) (missing : cert.plan.needsResult = true) :
    cert.outcome = .reject .missingResult := by
  simp [Certificate.outcome,missing]

theorem invocation_last (cert : Certificate schema s) (ready : cert.plan.needsResult = false) :
    Command cert.plan.last cert.outcome := by
  simpa [Certificate.outcome,ready] using cert.command

def relevant : Advanced.Statement → Bool
  | .guc _ | .indexMaintenance _ | .searchDefinition _ | .sequenceDDL _
  | .foreignTable (.define _) | .callableDefinition (.aggregate ..)
  | .quotedRoutine .. => true
  | .routine r => (r.body matches .quotedCommands _)
  | _ => false

def check? (schema : String) (s : Advanced.Statement) : Option (Certificate schema s) := do
  match projection : plan? s with
  | none => none
  | some p =>
    let c ← command? p.last
    if supplied : tablesOnly schema then
      match decoded : Advanced.decodeCatalogJson schema with
      | .ok cat =>
        let .ok env := checkEnvironment .basicV37 cat [] | none
        return ⟨cat,decoded,supplied,env.down,p,projection,c.val,c.property⟩
      | _ => none
    none

def conditions (site : Site) :=
  ["PostgreSQL 16.15 with stock UTF8 encodings, interval input and option handling, and no intervening hooks or event triggers. The session is in a usable read-write transaction and has the required privileges and a writable public creation namespace. Stock pg_catalog precedes public in the search path.",
   "The table snapshot does not imply that other objects are absent. SHOW describes result columns under PostgreSQL 16.15 stock names and visibility privileges. Setting values and the complete registry remain external."] ++
  if site == .standalone then [] else
    ["SQL body analysis assumes a valid creation context, the built-in SQL validator enabled, and ordinary execution of the body after successful registration. The body judgment does not establish registration."]

def Certificate.fields (c : Certificate schema s) : List (String × Json) :=
  if c.plan.site == .standalone then [] else
  [("stage",toJson "sql-body"),("utilityStatement",toJson c.plan.index)] ++
    match c.outcome with
    | .show _ => []
    | .reject _ => [("failurePhase",toJson (if c.plan.needsResult then "validation" else "invocation"))]

/-- Quoted definitions carried by a generic language declaration still
need the language and registration catalog. Attach the conditional body
fact without changing the outer status or publishing a registry row. -/
def Certificate.contract (c : Certificate schema s) : Json :=
  let conditions := conditions c.plan.site
  let details := match c.outcome with
    | .reject reason => [("status",toJson "invalid"),("diagnostic",Json.mkObj [
        ("code",toJson ("postgresql." ++ reason.state)),("message",toJson reason.message)])]
    | .show _ => [("status",toJson "valid"),("outputColumns",Json.arr #[])]
  Json.mkObj ([("kind",toJson "utility"),("profile",toJson profileName),
    ("conditions",toJson conditions),("obligations",toJson
      ["Resolve the creation namespace, language, signature, privileges and prior registration before declaring the routine."])] ++
    c.fields ++ details)

end SQLean.SuppliedUtility
