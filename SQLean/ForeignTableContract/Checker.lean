import SQLean.ForeignTableContract.Spec
import SQLean.SelectContract.ExpressionChecker

namespace SQLean.ForeignTableContract
open Advanced SelectContract

private def missing := invalid "foreign_table.name" "The required server, namespace or relation is absent or conflicts"
private def denied := invalid "foreign_table.privilege" "CREATE on the target schema and USAGE on the server are required"
private def snapshot := unsupported "foreign_table.catalog" "Supply registered foreign objects, local type and namespace inventory, and the effective remote catalog"
private def outside := unsupported "foreign_table.options" "This foreign validator, import option, type, default or generated expression requires additional rules"
private def invalidColumns := invalid "foreign_table.columns" "Duplicate, reserved or excessive foreign-table column names"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def addImported (actor dest : Name) (r : RemoteSchema) (flags : Flags) (s : State) :
    (ts : List RemoteTable) → Except Failure {out // Imported actor dest r flags s ts out}
  | [] => .ok ⟨s,.nil⟩
  | t :: ts => do
    if s.names.relations.contains (dest,t.name) then throw missing
    let ⟨room⟩ ← need (fresh s dest t.name = true) snapshot
    match hp : t.columns.mapM (importColumn s flags) with
    | none => throw outside
    | some cs =>
      let ⟨valid⟩ ← need (columnsOK cs = true) invalidColumns
      let tab := Table.mk dest t.name actor r.server cs [("schema_name",r.schema),("table_name",t.name)]
      let ⟨out,rest⟩ ← addImported actor dest r flags (installed s tab) ts
      return ⟨out,.cons room hp valid rest⟩

private def checkWritten (f : ForeignContract.State) (s : State) (w : ForeignTableDefinition)
    (source : writtenDefinition cmd = some w) : Except Failure {out // Transition f s cmd out} :=
  match checked : define f s w with
  | .ok finish => pure ⟨finish,.definition source checked⟩
  | .error .outside => throw outside
  | .error (.sql state) => throw (invalid ("postgresql." ++ state) "The foreign table definition conflicts with the supplied catalog")

def refuteDefinition? (f : ForeignContract.State) (s : State) (cmd : Cmd) (code : String) :
    Option (PLift (DefinitionRefuted f s cmd code)) := do
  match hw : writtenDefinition cmd with
  | none => none
  | some w =>
    match err : define f s w with
    | .error (.sql n) =>
      if h : n = code then return ⟨⟨w,hw,h ▸ err⟩⟩ else none
    | _ => none

private def step (f : ForeignContract.State) (s : State) :
    (cmd : Cmd) → Except Failure {out // Transition f s cmd out}
  | .create .. => checkWritten f s _ rfl
  | .define w => checkWritten f s w rfl
  | .importSchema schema filter srv dest opts => do
    match found : serverFor f srv with
    | none => throw missing
    | some server =>
      let ⟨usage⟩ ← need (serverUsage f server = true) denied
      unless s.names.namespaces.contains dest do throw missing
      let ⟨can⟩ ← need (s.names.createSchemas.contains dest = true) denied
      match handler : wrapperFor f server with
      | none => throw snapshot
      | some w =>
        if w.handler.isNone then throw (invalid "foreign_table.handler" "The wrapper has no import handler")
        let ⟨stock⟩ ← need ((stockHandler s w && stockValidator s w) = true) outside
        match options : importFlags opts with
        | none =>
          if let (name,_) :: _ := opts then
            unless ["import_collate","import_default","import_generated","import_not_null"].contains name do
              throw (invalid "postgresql.HV00D" "Unknown postgres_fdw schema import option")
          throw outside
        | some flags =>
          match mapping : mapped f srv with
          | none => throw (invalid "foreign_table.mapping" "No effective user mapping exists")
          | some m =>
            match remote : s.remotes.find? (fun x => x.schema == schema && x.server == srv && x.mappingRole == m.role) with
            | none => throw snapshot
            | some r =>
              let ⟨present⟩ ← need (r.present = true) (invalid "foreign_table.remote_schema" "The remote schema does not exist")
              let ⟨out,h⟩ ← addImported f.actor dest r flags s (r.tables.filter (selected filter))
              return ⟨out,.importSchema found usage can handler stock options mapping remote present h⟩

def check (foreignState : Option ForeignContract.State) (input : Option State) (cmd : Cmd) (fuel : Nat := 1024) :
    Except Failure (Certificate foreignState input cmd) := do
  if fuel == 0 then throw exhausted
  let ⟨raw⟩ ← (show Except Failure (PLift (actionError cmd = none)) from
    match actionError cmd with
    | none => .ok ⟨rfl⟩
    | some code => .error (invalid ("postgresql." ++ code) "PostgreSQL rejects this definition during parsing"))
  match hf : foreignState, hi : input with
  | some f,some s =>
    let ⟨fdw⟩ ← need (ForeignContract.wellFormed f = true) snapshot
    let ⟨before⟩ ← need (legal f s = true) snapshot
    let ⟨r,h⟩ ← step f s cmd
    let ⟨after⟩ ← need (legal f r = true) snapshot
    return ⟨f,s,raw,hf,hi,fdw,before,r,h,after⟩
  | _,_ => throw snapshot
end SQLean.ForeignTableContract
