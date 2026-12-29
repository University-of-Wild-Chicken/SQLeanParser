import SQLean.MaterializationContract.Spec
import SQLean.SelectContract.Checker
namespace SQLean.MaterializationContract
open Advanced SelectContract
private def snapshot := unsupported "materialization.catalog" "Supply the effective relation, type, storage and index inventory"
private def denied := invalid "materialization.permission" "Missing schema creation privilege or materialized view ownership"
private def outOfScope := unsupported "materialization.rows" "The stored row computation requires additional query or privilege rules"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def typed (profile : Profile) (s : State) (q : Advanced.Query) (fuel : Nat) :=
  (checkQuery profile (catalog s) [] q fuel).mapError fun e => match e with
    | .invalid diag => if diag.code == "relation_binding" then snapshot else e
    | _ => e

private def pinned := unsupported "materialization.definition" "The stored query needs stable, fully resolved persistent source references"
private def storageType := unsupported "materialization.typmod" "The catalog type cannot preserve this exact output modifier"

private def checkedRows (s : State) (actor : Name) (q : Advanced.Query) (output : List OutputColumn) (d : Bool) :
    Except Failure {rows // dataRows s actor q output d = some rows} := do
  match h : dataRows s actor q output d with
  | none => throw outOfScope
  | some rows => return ⟨rows,h⟩

private def step (profile : Profile) (s : State) (fuel : Nat) : (cmd : MaterializationDDL) →
    Except Failure {result // Valid profile s cmd result}
  | .create mv guarded ns n aliases q d => do
    let child ← typed profile s q fuel
    match addr : target s ns n with
    | none => throw (invalid "materialization.schema" "No creation schema is selected")
    | some id =>
      unless s.schemas.contains id.schema do throw (invalid "materialization.schema" "No such schema")
      unless s.closedNames.contains n do throw snapshot
      if present : occupied s id = true then
        let ⟨g⟩ ← need (guarded = true) (invalid "materialization.exists" "The target relation name already exists")
        return ⟨s,g ▸ Valid.present addr present child.valid⟩
      unless aliases.length ≤ child.output.length do
        throw (invalid "materialization.columns" "More aliases than source columns")
      unless s.createSchemas.contains id.schema do throw denied
      let ⟨clear⟩ ← need (newNameAllowed s id = true) snapshot
      let ⟨columns⟩ ← need (storedColumnsOk aliases child.output = true)
        (invalid "materialization.columns" "Invalid stored column names, count or indeterminate collation")
      let ⟨exact⟩ ← need (exactStorage child.output = true) storageType
      match hb : definitionFor s mv q with
      | none => throw pinned
      | some _defn =>
        let ⟨_rows,hr⟩ ← checkedRows s s.actor q child.output d
        return ⟨_,.create addr clear child.valid columns exact hb hr⟩
  | .refresh concurrent ns n d => do
    let ⟨closed⟩ ← need (n ∈ s.closedNames) snapshot
    if ns.any (fun x => !s.usableSchemas.contains x) then throw denied
    match hx : existing s ns n with
    | none =>
      if (ns <|> visible s n).any (fun schema => s.otherRelations.contains ⟨schema,n⟩) then throw snapshot
      throw (invalid "materialization.target" "No materialized view was resolved")
    | some r =>
      let ⟨own⟩ ← need ((s.superuser || s.actor == r.owner || s.ownedRoles.contains r.owner) = true) denied
      match hq : r.definition with
      | none => throw (invalid "materialization.kind" "The target is not a materialized view")
      | some q =>
        let ⟨index⟩ ← need ((!concurrent || (d && r.populated && r.indexes.any usable)) = true)
          (invalid "materialization.concurrent" "Concurrent refresh requires a populated view, WITH DATA and an eligible unique index")
        let child ← typed profile s q fuel
        let ⟨bound⟩ ← need ((bindDefinition s q == some q) = true) pinned
        let ⟨exact⟩ ← need (exactStorage child.output = true) storageType
        let ⟨shape⟩ ← need (projected r.aliases child.output = r.columns) snapshot
        let ⟨rows,hr⟩ ← checkedRows s r.owner q child.output d
        let ⟨consistent⟩ ← need ((!d || (knownIndexes r && uniqueRows r rows)) = true)
          (if !knownIndexes r then unsupported "materialization.index" "Additional index expression, predicate or equality semantics are required"
           else invalid "materialization.unique" "New contents violate a unique index")
        return ⟨_,.refresh closed hx own hq index child.valid bound exact shape hr consistent⟩

def check (profile : Profile) (state : Option State) (cmd : MaterializationDDL) (fuel : Nat := 1024) :
    Except Failure (Certificate profile state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw snapshot
  | some s =>
    let ⟨before⟩ ← need (legal s = true) snapshot
    let ⟨env⟩ ← checkEnvironment profile (catalog s) []
    let result ← step profile s fuel cmd
    let ⟨out⟩ ← need (legal result.val = true) snapshot
    return ⟨s,hs,before,env.wellFormed,env.collations,env.supported,result.val,result.property,out⟩
end SQLean.MaterializationContract
