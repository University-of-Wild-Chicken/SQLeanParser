import SQLean.StatisticsContract.Spec
import SQLean.StoredTransform

namespace SQLean.StatisticsContract
open Advanced SelectContract

private def failure : Error → Failure
  | .crossDatabase => invalid "postgresql.0A000" "Cross-database relation references are unsupported by PostgreSQL"
  | .relation => invalid "postgresql.0A000" "CREATE STATISTICS requires a single relation name"
  | .outside => unsupported "statistics.shape" "This source, generated name or expression needs another statistics rule"
  | .lookup => unsupported "statistics.lookup" "The namespace or relation cannot be established from the supplied catalogs"
  | .missingSchema => invalid "postgresql.3F000" "Statistics schema does not exist"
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

/-- transformStatsStmt first resolves parenthesized expressions. It leaves
bare attribute names to CreateStatistics, after permission and name checks. -/
private def transform (profile : Profile) (tables : Catalog) (p : PrivilegeContract.State)
    (fuel : Nat) (more : Option StoredTransform.Names) (src : From) (els : List StatisticsElement) : Except Failure Unit := do
  let .table name none [] ns := src | return ()
  if ns.isNone && more.any (fun s => s.missing StoredTransform.Names.relations name) &&
      !p.objects.any (fun o => o.id.name == name && [.table,.sequence].contains o.id.kind) then
    throw (invalid "postgresql.42P01" "Source relation not found")
  let some obj := PrivilegeContract.resolve p .table ⟨name,ns,none⟩ | return ()
  unless resolvedColumns tables src == [(obj.id.schema,obj.id.name,obj.columns)] do return ()
  let source ← checkSource fuel profile tables [] [] (some src)
  for el in els do
    if let .expression e := el then
      StoredTransform.check profile source.scope fuel e more

private def checkNames (p : PrivilegeContract.State) (s : State) (obj : PrivilegeContract.Object)
    (ns : List Name) (conditional : Bool) (els : List StatisticsElement) : Except Failure Unit := do
  let .ok (sc,n) := chooseName s obj ns els | return ()
  if sc == "pg_temp" then throw (failure .lookup)
  unless p.namespaces.contains sc do throw (failure .missingSchema)
  unless s.createSchemas.contains sc do throw (failure .privilege)
  if s.entries.any (fun e => e.schema == sc && e.name == n) then
    if !conditional then throw (failure .duplicate)
    return ()
  if els.length > 8 then throw (failure .upperArity)
  for el in els do
    if let .column key := el then
      if !StoredTransform.userField key then return ()
      unless obj.columns.contains key do
        throw (invalid "postgresql.42703" "Statistics column does not exist")

private def run (profile : Profile) (tables : Catalog) (p : PrivilegeContract.State)
    (s : State) (fuel : Nat) (more : Option StoredTransform.Names) (cmd : StatisticsDDL) :
    Except Failure {out // BaseTransition profile tables p s cmd out} := do
  match hc : cmd with
  | .createSources .. => throw (failure .relation)
  | .alter names conditional target =>
    match ht : alter p s names conditional target with
    | .error e => throw (failure e)
    | .ok out => return ⟨out,hc.symm ▸ .alterTarget ht⟩
  | .create names conditional kinds els src =>
    transform profile tables p fuel more src els
    match hr : sourceObject p src with
    | .error e => throw (failure e)
    | .ok obj =>
      if hi : resolvedColumns tables src = [(obj.id.schema,obj.id.name,obj.columns)] then
        let source ← checkSource fuel profile tables [] [] (some src)
        if cond : conditional = true then
          if found : namedExisting p s obj names els then
            let expressions ← checkStoredItems fuel profile source.scope (expressionItems els)
            if hs : source.uses = [] then
              if he : expressions.uses = [] then
                let already := BaseTransition.existingName hr hi (hs ▸ source.valid) (he ▸ expressions.valid) found
                return ⟨s,hc.symm ▸ (cond.symm ▸ already)⟩
            throw (failure .outside)
        checkNames p s obj names conditional els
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
    (state : Option State) (cmd : StatisticsDDL) (fuel : Nat)
    (more : Option StoredTransform.Names := none) :
    Except Failure (Certificate profile tables auth state cmd) := do
  if fuel == 0 then throw exhausted
  if hsrc : simpleSource cmd = true then
    checkSimple hsrc
  else throw (failure .relation)
where
  checkSimple (hsrc : simpleSource cmd = true) : Except Failure (Certificate profile tables auth state cmd) := do
    match hp : auth, hs : state with
    | some p, some s =>
      unless more.all (fun i => i.database == p.database && i.legal tables &&
          i.namespaces.all p.namespaces.contains && p.namespaces.all i.namespaces.contains &&
          i.usableSchemas.all p.usableSchemas.contains && p.usableSchemas.all i.usableSchemas.contains) do
        throw (invalid "statistics.catalog" "Inconsistent stored name inventory")
      if wf : wellFormed p s then
        let ⟨env⟩ ← checkEnvironment profile tables []
        let base ← match hn : normalize p cmd with
          | .ok b => pure (⟨b,hn⟩ : {b // normalize p cmd = .ok b})
          | .error e => throw (failure e)
        let result ← run profile tables p s fuel more base.val
        if out : wellFormed p result.val then
          return ⟨p,s,result.val,⟨hp,hs⟩,wf,⟨env.wellFormed,env.supported,env.collations⟩,(.analyzed hsrc base.property result.property),out⟩
        else throw (invalid "statistics.output" "Inconsistent successor statistics catalog")
      else throw (invalid "statistics.catalog" "Inconsistent statistics or ownership catalog")
    | _,_ => throw (unsupported "statistics.catalog" "Supply the statistics and ownership catalogs")

end SQLean.StatisticsContract
