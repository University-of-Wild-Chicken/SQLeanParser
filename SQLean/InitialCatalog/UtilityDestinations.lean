import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.Transfer

/-! Conditional checks at an empty application catalog. A query descriptor
and permission to request a COPY channel say nothing about opening a file,
starting a process, delivery of rows, or the success of external work. -/
namespace SQLean.InitialCatalog.UtilityDestinations
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .copyCommand _ | .view _ | .explainCommand _ (.materialization _) => true
  | _ => false

/-- Simple program names and absolute Unix pathnames only. No filesystem
lookup or interpretation of command-line or shell syntax takes place. -/
private def component (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && s.toList.all (fun c => c.isAlphanum || "._-".contains c)

private def external : CopyEndpoint → Bool
  | .program name => component name && !name.startsWith "-"
  | .file path => match path.splitOn "/" with
    | "" :: pieces => !pieces.isEmpty && pieces.all component
    | _ => false
  | _ => false

structure Export (cmd : CopyCommand) where
  query : Advanced.Query
  source : cmd.subject = .statement (.query query)
  output : cmd.fromInput = false
  externalChannel : external cmd.endpoint = true
  noOptions : cmd.options = []
  noPredicate : cmd.predicate = none
  projection : Transfer.ZeroColumns.Certificate query
  checked : CopyContract.Certificate .basicV37 [] (some Transfer.copyState) cmd
  empty : checked.columns = []

/-- The STDOUT sibling has exactly the same query, validated column list
and format. The endpoint permission proof is the sole change to the
COPY derivation. No equivalence of external execution is asserted. -/
def Export.protocol {cmd} (c : Export cmd) :
    CopyContract.Certificate .basicV37 [] (some Transfer.copyState) {cmd with endpoint := .stdout} :=
  {c.checked with channel := rfl, preparation := c.checked.preparation}

theorem Export.protocol_columns {cmd} (c : Export cmd) : c.protocol.columns = [] := c.empty

private def export? (cmd : CopyCommand) : Option (Export cmd) := do
  match h : cmd.subject with
  | .statement (.query q) =>
    if ok : cmd.fromInput = false ∧ external cmd.endpoint = true ∧ cmd.options = [] ∧ cmd.predicate = none then
      let projection ← Transfer.ZeroColumns.check? q
      let checked ← (CopyContract.check .basicV37 [] (some Transfer.copyState) cmd 1024).toOption
      if empty : checked.columns = [] then
        return ⟨q,h,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,projection,checked,empty⟩
    none
  | _ => none

/-- Qualify the operator explicitly. In the fresh session pg_temp has
no namespace yet. The latter check applies to unguarded DROP only. -/
private def missingNamespace? : ViewStatement → Option Name
  | .create schema name [] q => do
    guard (schema.all TableNamespace.idOK && TableNamespace.idOK name)
    let .select s := q.body | none
    let [.expression (.pgScalar (.operatorCall ⟨[ns],symbol,true⟩ false)
      [.literal (.int a),.literal (.int b)]) alias] := s.items | none
    guard (alias.all TableNamespace.idOK && TableNamespace.idOK symbol &&
      a ≤ 2147483647 && b ≤ 2147483647 && unknownSchema ns)
    return ns
  | .drop (some "pg_temp") _ false _ => some "pg_temp"
  | _ => none

inductive Rule : Advanced.Statement → Type where
  | copy (cmd : CopyCommand) (proof : Export cmd) : Rule (.copyCommand cmd)
  | plan (opts : List ExplainOption) (child : ExplainChild)
      (checked : (Transfer.catalogPlan? opts child).isSome = true)
      (noExecution : explainFlag opts .analyze = false) : Rule (.explainCommand opts child)
  | view (cmd : ViewStatement) (schema : Name) (missing : missingNamespace? cmd = some schema)
      (failure : (EarlyUtility.refute? (.view cmd)).map Subtype.val = some "3F000") : Rule (.view cmd)

private def rule? (prior : String) (stmt : Advanced.Statement) : Option (Rule stmt) :=
  match stmt with
  | .copyCommand cmd => do
    guard (prior == "copy.catalog")
    return .copy cmd (← export? cmd)
  | .explainCommand opts child => do
    guard (prior == "explain.creation_namespace")
    if h : (Transfer.catalogPlan? opts child).isSome = true ∧ explainFlag opts .analyze = false then
      return .plan opts child h.1 h.2
    none
  | .view cmd => do
    guard (prior == (if cmd matches .drop .. then "view_namespace" else "pg_scalar_operands"))
    let ⟨ns,h⟩ ← (missingNamespace? cmd).attach
    if absent : (EarlyUtility.refute? (.view cmd)).map Subtype.val = some "3F000" then
      return .view cmd ns h absent
    none
  | _ => none

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  rule : Rule stmt

def check? (schema prior : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  if h : StandaloneUtility.accepts schema then
    return ⟨h,← rule? prior stmt⟩
  none

def Certificate.profile {schema stmt} (c : Certificate schema stmt) : String :=
  match c.rule with
  | .copy .. => Transfer.profileName
  | .plan .. => ExplainContract.profileName
  | .view .. => InitialCatalog.profileName

def Certificate.issue {schema stmt} (c : Certificate schema stmt) : Option SelectContract.Diagnostic :=
  match c.rule with
  | .view _ ns .. => some ⟨"postgresql.3F000",s!"Schema '{ns}' does not exist"⟩
  | _ => none

def Certificate.unchanged {schema stmt} (c : Certificate schema stmt) : Bool := c.issue.isNone

def Certificate.conditions {schema stmt} (c : Certificate schema stmt) : List String :=
  ["Standalone PostgreSQL 16.15 command as bootstrap superuser in postgres, UTF8, stock catalog and default search path, empty public schema, no temporary objects or prior temporary namespace."] ++
  match c.rule with
  | .copy .. => [
      "The superuser can request this COPY channel. Only options and the source descriptor are checked. No file or program availability, external I/O or execution outcome is asserted."]
  | .plan .. => ["Planning only. No destination is created and no child query is executed."]
  | .view cmd .. => EarlyUtility.conditions (.view cmd)

def Certificate.columns {schema stmt} (c : Certificate schema stmt) : List Json :=
  match c.rule with
  | .plan opts .. => [Json.mkObj [("name","QUERY PLAN"),("type",toJson (ExplainContract.resultType opts).name),
      ("nullable",toJson false)]]
  | _ => []

def Certificate.collations {schema stmt} (c : Certificate schema stmt) : List (Option String) :=
  match c.rule with
  | .plan opts .. => [(ExplainContract.resultType opts).collation.map CollationId.label]
  | _ => []

def Certificate.fields {schema stmt} (c : Certificate schema stmt) : List (String × Json) :=
  let detail := fun fields => ("utilityDestination",Json.mkObj fields)
  match c.rule with
  | .copy cmd proof =>
    let channel := if cmd.endpoint matches .program _ then "program" else "file"
    [detail [("action","copy-to"),("channel",toJson channel),("descriptorOnly",toJson true),
        ("execution","external"),("protocolSibling","stdout")],
      ("copyColumns",Json.arr #[]),("copyOptions",toJson proof.checked.format)]
  | .plan .. => [detail [("action","explain-create-table"),("sourceOid",toJson 1259),
      ("created",toJson false)]]
  | .view cmd ns .. =>
    let action := if cmd matches .drop .. then "drop-view" else "create-view"
    [detail [("action",toJson action),("missingSchema",toJson ns),("sqlstate","3F000")],
      ("refutation","initial-utility")]

end SQLean.InitialCatalog.UtilityDestinations
