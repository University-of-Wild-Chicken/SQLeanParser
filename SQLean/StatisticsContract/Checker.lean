import SQLean.StatisticsContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.StatisticsContract
open Advanced SelectContract

private def failure : Error → Failure
  | .crossDatabase => invalid "postgresql.0A000" "Cross-database relation references are unsupported by PostgreSQL"
  | .relation => invalid "postgresql.0A000" "CREATE STATISTICS requires a single relation name"
  | .outside => unsupported "statistics.shape" "This source, generated name or expression needs another statistics rule"
  | .lookup => unsupported "statistics.lookup" "The namespace or relation cannot be established from the supplied catalogs"
  | .missing => invalid "postgresql.42704" "Statistics object does not exist"
  | .duplicate => invalid "postgresql.42710" "Statistics object already exists"
  | .privilege => invalid "postgresql.42501" "Insufficient privileges for this statistics object"
  | .low => invalid "postgresql.22023" "Statistics target is below -1"
  | .upperArity => invalid "postgresql.54011" "Extended statistics support at most eight dimensions"
  | .lowerArity => invalid "postgresql.42P17" "Extended statistics require two dimensions or a single expression"
  | .singleKind => invalid "postgresql.0A000" "Single expression statistics cannot specify kinds"
  | .badKind => invalid "postgresql.42601" "Unknown statistics kind"
  | .duplicateColumn => invalid "postgresql.42701" "Duplicate statistics column"
  | .systemColumn => invalid "postgresql.0A000" "Statistics on system columns are unsupported by PostgreSQL"
  | .unsortable => unsupported "statistics.order" "No registered default B-tree operator class for this dimension"

private def run (profile : Profile) (tables : Catalog) (p : PrivilegeContract.State)
    (s : State) (fuel : Nat) (cmd : StatisticsDDL) :
    Except Failure {out // BaseTransition profile tables p s cmd out} := do
  match hc : cmd with
  | .createSources .. => throw (failure .relation)
  | .alter names conditional target =>
    match ht : alter p s names conditional target with
    | .error e => throw (failure e)
    | .ok out => return ⟨out,hc.symm ▸ .alterTarget ht⟩
  | .create names conditional kinds els src =>
    match hr : sourceObject p src with
    | .error e => throw (failure e)
    | .ok obj =>
      if hi : resolvedColumns tables src = [(obj.id.schema,obj.id.name,obj.columns)] then
        let source ← checkSource fuel profile tables [] [] (some src)
        let fields ← match checkStoredItems fuel profile source.scope (items els) with
          | .error (.invalid diagnostic) =>
            if conditional then throw (unsupported "statistics.transform" "Conditional creation may skip bare column checks")
            else if els.any (fun e => (keyName e).toOption.join.any
                (["ctid","tableoid","xmin","xmax","cmin","cmax"].contains ·)) then throw (failure .systemColumn)
            else throw (.invalid diagnostic)
          | result => result
        if hs : source.uses = [] then
          if hf : fields.uses = [] then
            match ht : create p s obj names conditional kinds els fields.output with
            | .error e => throw (failure e)
            | .ok out => return ⟨out,hc.symm ▸ .createObject hr hi (hs ▸ source.valid) (hf ▸ fields.valid) ht⟩
          else throw (invalid "statistics.parameters" "Statistics expressions cannot contain parameters")
        else throw (failure .outside)
      else throw (failure .lookup)

def check (profile : Profile) (tables : Catalog) (auth : Option PrivilegeContract.State)
    (state : Option State) (cmd : StatisticsDDL) (fuel : Nat) :
    Except Failure (Certificate profile tables auth state cmd) := do
  if fuel == 0 then throw exhausted
  if hsrc : simpleSource cmd = true then
    checkSimple hsrc
  else throw (failure .relation)
where
  checkSimple (hsrc : simpleSource cmd = true) : Except Failure (Certificate profile tables auth state cmd) := do
    match hp : auth, hs : state with
    | some p, some s =>
      if wf : wellFormed p s then
        let ⟨env⟩ ← checkEnvironment profile tables []
        let base ← match hn : normalize p cmd with
          | .ok b => pure (⟨b,hn⟩ : {b // normalize p cmd = .ok b})
          | .error e => throw (failure e)
        let result ← run profile tables p s fuel base.val
        if out : wellFormed p result.val then
          return ⟨p,s,result.val,⟨hp,hs⟩,wf,⟨env.wellFormed,env.supported,env.collations⟩,(.analyzed hsrc base.property result.property),out⟩
        else throw (invalid "statistics.output" "Inconsistent successor statistics catalog")
      else throw (invalid "statistics.catalog" "Inconsistent statistics or ownership catalog")
    | _,_ => throw (unsupported "statistics.catalog" "Supply the statistics and ownership catalogs")

end SQLean.StatisticsContract
