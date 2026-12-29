import SQLean.InitialCatalog.SourceLookup
import SQLean.InitialCatalog.QueryChild
import SQLean.InitialCatalog.Spec
import SQLean.DDLContract.TableStorage
import SQLean.PreparedContract.Report
import SQLean.ExplainContract.Spec
import SQLean.ViewContract.Spec

/-! Resolve outstanding utility obligations under the explicitly stated
initial session assumptions. The caller retains the original prerequisite
and excludes supplied catalogs. Query and session certificates determine
the first error before command execution or destination allocation. -/
namespace SQLean.InitialCatalog.ContextCommands
open Advanced
open Lean (Json toJson)

private def pending? : Advanced.Statement → Option String
  | .copyCommand ⟨.statement _,false,.stdout,[],none⟩ => some "copy.catalog"
  | .createTable _ => some "environment_type"
  | .view (.create ..) => some "having"
  | .explainCommand _ (.executeInto _) => some "execute_into.coverage"
  | .prepared (.prepare _) => some "prepare_inference"
  | _ => none

def relevant (stmt : Advanced.Statement) := (pending? stmt).isSome

private def initialStorage : DDLContract.TableStorage.State :=
  {storage false with lz4 := some true, builtinOpclasses := some true}

private abbrev Registration (c : Advanced.CreateTable) :=
  DDLContract.TableStorage.Certificate .basicV37 [] [] (tableNamespace false) initialStorage c

/-- The destination is public even if the same spelling occurs in
pg_catalog. Require a real table and an owned sequence in the successor.
A successful IF NOT EXISTS skip cannot establish these facts. -/
private def serial (cmd : Advanced.CreateTable) : Bool := Id.run do
  let [col] := cmd.columns | return false
  let ⟨.named none ty,[]⟩ := col.type | return false
  return cmd.schema.isNone && cmd.constraints.isEmpty && cmd.options == {} &&
    TableNamespace.idOK cmd.name && TableNamespace.idOK col.name &&
    ["serial","serial2","serial4","serial8","smallserial","bigserial"].contains ty &&
    col == {name := col.name, type := col.type : Column}

private def created (cmd : Advanced.CreateTable) (step : Registration cmd) : Bool := Id.run do
  let [table] := step.result.tables | return false
  let [row] := step.result.storage.stored | return false
  let [col] := table.columns | return false
  let [seq] := row.properties.sequences | return false
  return table.schema == some "public" && table.name == cmd.name && row.id == ("public",cmd.name) &&
    col.nullable == some false && col.defaultValue.isSome && seq.column == col.name && seq.dependency == "a" &&
    step.result.namespaceState.relations.contains ("public",seq.name)

/-- Neither EXPLAIN mode can invoke an unregistered plan. In particular
no argument expression needs to be evaluated to prove this failure. -/
theorem empty_registry {p catalog name args out after} :
    ¬ PreparedContract.Transition p catalog [] (.execute name args) out after := by
  intro step
  cases step with
  | execute found _ _ => cases found

private abbrev compact := "{\"tables\":[]}"

inductive Evidence (stmt : Advanced.Statement) where
  | copy (proof : SourceLookup.Certificate compact "copy.catalog" stmt)
  | table (cmd : Advanced.CreateTable) (shape : stmt = .createTable cmd)
      (eligible : serial cmd = true) (step : Registration cmd) (installed : created cmd step = true)
  | view (proof : QueryChild.Rejection stmt) (missing : proof.error.code = "42883")
  | execute (cmd : ExecuteInto) (detail : String)
      (failed : decideStatement stmt = some (.rejected "26000" detail))
      (noStep : ∀ out after, ¬ PreparedContract.Transition .basicV37 [] []
        (.execute cmd.prepared cmd.args) out after)
  | gap (d : PreparedQuery) (shape : stmt = .prepared (.prepare d)) (proof : PreparedContract.Gap d)
  | inferred (d : PreparedQuery) (shape : stmt = .prepared (.prepare d))
      (proof : PreparedContract.Inferred .basicV37 [] d)

private def decide? (stmt : Advanced.Statement) : Option (Evidence stmt) := do
  match shape : stmt with
  | .copyCommand _ => return .copy (← SourceLookup.check? compact "copy.catalog" stmt)
  | .createTable c =>
    if eligible : serial c then
      let .ok (.certified step) := DDLContract.TableStorage.analyze .basicV37 [] []
        (tableNamespace false) initialStorage c false | none
      if installed : created c step then return .table c shape eligible step installed
    none
  | .view (.create ns n [] q) =>
    guard (ns.all (· == "public") && TableNamespace.idOK n)
    let .select s := q.body | none
    guard (s.having matches some .setToDefault)
    let proof ← QueryChild.refute? stmt
    if missing : proof.error.code = "42883" then return .view proof missing
    none
  | .explainCommand _ (.executeInto cmd) =>
    guard (cmd.persistence == .permanent && cmd.target.schema.isNone &&
      cmd.accessMethod.isNone && cmd.tablespace.isNone && cmd.storage.isEmpty &&
      cmd.onCommit.isNone && !cmd.guarded && !cmd.withoutOids && cmd.aliases.isEmpty &&
      cmd.args.all (fun e => e matches .literal _ | .binary _ (.literal _) (.literal _)))
    match failed : decideStatement stmt with
    | some (.rejected "26000" detail) => return .execute cmd detail failed (fun _ _ => empty_registry)
    | _ => none
  | .prepared (.prepare d) =>
    guard (d.types.isEmpty)
    if let some proof := PreparedContract.gap? d then return .gap d shape proof
    return .inferred d shape (← PreparedContract.infer? .basicV37 [] d 1024)
  | _ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  pending : pending? stmt = some reason
  proof : Evidence stmt
  selected : decide? stmt = some proof

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) := do
  if pending : pending? stmt = some reason then
    let ⟨e,h⟩ ← (decide? stmt).attach
    return ⟨pending,e,h⟩
  none

variable {reason : String} {stmt : Advanced.Statement}

def Certificate.profile (c : Certificate reason stmt) : String :=
  match c.proof with
  | .copy .. => CopyContract.profileName
  | .table .. => DDLContract.TableStorage.profileName
  | .view .. => ViewContract.profileName
  | .execute .. => ExplainContract.profileName
  | .gap .. | .inferred .. => PreparedContract.profileName

def Certificate.issue (c : Certificate reason stmt) : Option SelectContract.Diagnostic :=
  match c.proof with
  | .copy p => some ⟨"postgresql." ++ p.error.code,p.error.detail⟩
  | .view p _ => some ⟨"postgresql." ++ p.error.code,p.error.detail⟩
  | .execute _ detail .. => some ⟨"postgresql.26000",detail⟩
  | .gap .. => some ⟨"postgresql.42P18","No type was determined for parameter $1"⟩
  | _ => none

def Certificate.unchanged (c : Certificate reason stmt) : Bool :=
  c.proof matches .inferred ..

def Certificate.conditions (c : Certificate reason stmt) : List String :=
  ["PostgreSQL 16.15 with the stock catalogs, default search path, an initially empty public schema, no temporary objects or prepared statements, no hooks or concurrent DDL."] ++
    match c.proof with
    | .copy p => p.conditions
    | .table .. => ["The caller can create tables and sequences in public. Default heap storage and tablespace are available. The successor describes registration before transaction end."]
    | .view .. => ["The stock routine and type inventories are complete. The view query is analyzed before its destination is created."]
    | .execute .. => ["The destination is writable. EXECUTE looks up the prepared statement before evaluating arguments."]
    | _ => ["The prepared registry is initially empty. Explicit casts determine the inferred type. Parameter values and query execution are external."]

def Certificate.fields (c : Certificate reason stmt) : List (String × Json) :=
  let state := c.issue.map fun d => (d.code.dropPrefix "postgresql.").toString
  let (rule,facts) := match c.proof with
    | .copy _ => ("copy-analysis",[])
    | .view .. => ("view-source",[])
    | .execute cmd .. => ("execute-lookup",[("prepared",toJson cmd.prepared)])
    | .gap _ _ proof => ("parameter-gap",[("position",toJson 1),("used",toJson proof.used)])
    | .inferred d _ proof => ("infer-parameter",[("position",toJson (d.types.length + 1)),
        ("parameterType",toJson proof.type.toSql)])
    | .table cmd _ _ step _ =>
      let columns := step.result.tables.flatMap fun (t : Advanced.CatalogTable) => t.columns.map Advanced.Column.name
      let sequences := step.result.storage.stored.flatMap fun (s : DDLContract.TableStorage.Stored) =>
        s.properties.sequences.map DDLContract.TableStorage.OwnedSequence.name
      ("serial",[("table",toJson cmd.name),("namespace",toJson "public"),
        ("columns",toJson columns),("sequences",toJson sequences)])
  [("contextCommand",Json.mkObj ([("rule",toJson rule),("sqlstate",toJson state)] ++ facts))]

/-- A PREPARE transition from the empty registry always leaves a single
definition. Its source name is unchanged by parameter elaboration. -/
theorem registration_shape {p catalog d out after}
    (step : PreparedContract.Transition p catalog [] (.prepare d) out after) :
    ∃ cols, after = [⟨d,cols⟩] := by
  cases step
  exact ⟨_,rfl⟩

private def saved (d : PreparedQuery) (proof : PreparedContract.Inferred .basicV37 [] d)
    (source : String) (column : SelectContract.OutputColumn → Json) : Json :=
  match h : PreparedContract.encode proof.checked.after [(d.name,source)] column with
  | .ok result => result
  | .error _ => False.elim (by
      obtain ⟨cols,after⟩ := registration_shape proof.checked.transition
      rw [after] at h
      simp [PreparedContract.encode,PreparedContract.extend,List.mapM,List.mapM.loop,Except.bind,Bind.bind,
        pure,Except.pure] at h)

def Certificate.fieldsFor (c : Certificate reason stmt) (source : String)
    (column : SelectContract.OutputColumn → Json) (catalog : Advanced.Catalog → String → Json) :
    List (String × Json) :=
  c.fields ++ match c.proof with
  | .table _ _ _ step _ =>
    let out := ((catalog step.result.tables "{}").setObjVal! "tableNamespace"
      (toJson step.result.namespaceState)).setObjVal! "tableStorage" (toJson step.result.storage)
    [("catalogUnchanged",toJson false),("outputCatalog",out)]
  | .inferred d _ proof =>
    [("inferredPosition",toJson (d.types.length + 1)),("outputPreparedState",saved d proof source column)]
  | _ => []

end SQLean.InitialCatalog.ContextCommands
