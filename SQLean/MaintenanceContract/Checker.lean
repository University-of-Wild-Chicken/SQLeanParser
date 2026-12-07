import SQLean.MaintenanceContract.Spec
import SQLean.SelectContract.Checker
import SQLean.TransactionContract

namespace SQLean.MaintenanceContract
open Advanced SelectContract

def phase : TransactionContract.State → Phase
  | .idle => .idle | .active _ => .active | .failed _ => .failed

private def error : OptionError → Failure
  | .syntax => invalid "postgresql.42601" "Unrecognized maintenance option or invalid option argument"
  | .value => invalid "postgresql.22023" "Maintenance buffer size lies outside PostgreSQL's allowed range"
  | .combination => invalid "postgresql.0A000" "PostgreSQL disallows this combination of maintenance options and targets"
  | .unregistered => unsupported "maintenance.option_argument" "This option requires additional PostgreSQL numeric input rules"

def check (state : Option PrivilegeContract.State) (session : Phase) (cmd : Maintenance) (fuel : Nat) :
    Except Failure (Certificate state session cmd) := do
  if fuel == 0 then throw exhausted
  if failure : session = .failed then throw (invalid "postgresql.25P02" "The transaction is aborted")
  else
    match h : interpret cmd with
    | .error reason => throw (error reason)
    | .ok settings =>
      if tx : cmd.vacuum = true → session = .idle then
        if empty : cmd.targets = [] then return ⟨settings,_,h,⟨failure,tx⟩,.entire empty⟩
        else
          match hs : state with
          | none => throw (unsupported "maintenance.catalog" "Named maintenance targets require a relation and ownership inventory")
          | some s =>
            if wf : PrivilegeContract.wellFormed s then
              match found : cmd.targets.mapM (resolve s) with
              | some targets => return ⟨settings,.relations targets,h,⟨failure,tx⟩,hs.symm ▸ Selection.listed empty wf found⟩
              | none => throw (unsupported "maintenance.target" "A target, column list or owner requires additional catalog rules")
            else throw (invalid "maintenance.catalog" "Inconsistent relation and ownership inventory")
      else throw (invalid "postgresql.25001" "VACUUM cannot run inside a transaction block")

end SQLean.MaintenanceContract
