import SQLean.CopyContract.Spec
import SQLean.MutationTreeContract.Checker
import Lean.Data.Json

namespace SQLean.CopyContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Relation
deriving instance FromJson, ToJson for Lookup
deriving instance FromJson, ToJson for State
deriving instance ToJson for Format
deriving instance ToJson for Header
deriving instance ToJson for Options

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "copyState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected copyState fields"
  return some s

def fail : Error → Failure
  | .syntax => invalid "postgresql.42601" "Invalid or conflicting COPY options"
  | .value => invalid "postgresql.22023" "Invalid COPY option value"
  | .feature => invalid "postgresql.0A000" "PostgreSQL disallows this COPY combination"
  | .badReference => invalid "postgresql.42P10" "COPY option or request references an ineligible column"
  | .column => invalid "postgresql.42703" "COPY column does not exist"
  | .duplicate => invalid "postgresql.42701" "Repeated COPY column"
  | .privilege => invalid "postgresql.42501" "Insufficient privilege for COPY"
  | .relativePath => invalid "postgresql.42602" "COPY TO a server file requires an absolute path"
  | .missingRelation => invalid "postgresql.42P01" "COPY relation does not exist"
  | .notFresh => invalid "postgresql.55000" "COPY FREEZE requires a relation created or truncated in this subtransaction"
  | .outside => unsupported "copy.scope" "The transfer requires additional catalog, snapshot or encoding rules"

private def derive (p : Profile) (ts : Catalog) (s : State) (o : Options) (fuel : Nat) :
    (subj : CopySubject) → (input : Bool) → (predicate : Option Advanced.Expr) →
    Except Failure {out // Transfer p ts s o subj input predicate out}
  | .selectInto _ _ q,false,none => do
    -- Transform the query before rejecting its utility wrapper. In
    -- particular a missing source table precedes the INTO restriction.
    let _ ← checkQuery p ts [] q fuel
    throw (fail .feature)
  | .selectInto ..,_,_ | .merge _,_,_ => throw (fail .feature)
  | .mutation tree,false,none => do
    if ha : writeAccess ts s then
      let c ← MutationTreeContract.check p ts [] tree fuel
      if hb : writeBound ts tree then
        if hr : producesRows tree then
          match hf : forceColumns o (c.output.map OutputColumn.name) (c.output.map OutputColumn.name) with
          | .error e => throw (fail e)
          | .ok _ => return ⟨_,.mutation ha hb c.valid hr hf⟩
        else throw (fail .feature)
      else throw (fail .missingRelation)
    else throw (unsupported "copy.query_privileges" "Extended COPY mutations need complete ordinary table privileges")
  | .mutation _,_,_ => throw (fail .syntax)
  | .statement cmd,false,none => do
    if ha : queryAccess ts s cmd = true then
      let c ← WithContract.analyze fuel p ts [] [] cmd
      if uses : c.uses = [] then
        if returns : returnsRows cmd c.output = true then
          match hf : forceColumns o (c.output.map OutputColumn.name) (c.output.map OutputColumn.name) with
          | .error e => throw (fail e)
          | .ok _ => return ⟨_,.query ha (uses ▸ c.valid) returns hf⟩
        else throw (fail .feature)
      else throw (unsupported "copy.parameters" "COPY queries need an independent parameter binding rule")
    else throw (unsupported "copy.query_privileges" "COPY query needs complete underlying relation privileges")
  | .statement _,_,_ => throw (fail .syntax)
  | .relation id ns,input,w => do
    match ht : resolve ts s id with
    | .error e => throw (fail e)
    | .ok (t,r) =>
      match hc : selected t r input w.isSome ns with
      | .error e => throw (fail e)
      | .ok cols =>
        match hf : forceColumns o (t.columns.map Column.name) cols with
        | .error e => throw (fail e)
        | .ok _ =>
          match hz : freezeCheck s r o input with
          | .error e => throw (fail e)
          | .ok _ =>
            let src ← checkSource fuel p ts [] [] (some (.table id.name none [] id.schema))
            let pred ← checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] src.scope w
            let fields ← checkStoredItems fuel p src.scope (projections cols)
            if hs : src.uses = [] then
              if hp : pred.val = [] then
                if he : fields.uses = [] then
                  return ⟨_,.relation ht hc hf hz (hs ▸ src.valid) (hp ▸ pred.property) (he ▸ fields.valid)⟩
            throw (unsupported "copy.parameters" "Stored COPY sources and filters have no parameter slots")

/-- PostgreSQL transforms a table COPY filter after opening the target
and before checking the requested columns or processing options. The
success path retains the full predicate derivation in Transfer. -/
private def checkFilter (p : Profile) (ts : Catalog) (s : State) (cmd : CopyCommand) (fuel : Nat) :
    Except Failure Unit := do
  let .relation id _ := cmd.subject | return ()
  let some pred := cmd.predicate | return ()
  let .ok (t,_) := resolve ts s id | return ()
  if let .column none n none := pred then
    if n != t.name && !["ctid","xmin","cmin","xmax","cmax","tableoid"].contains n &&
        !(t.columns.map Column.name).contains n then throw (fail .column)
  let src ← checkSource fuel p ts [] [] (some (.table id.name none [] id.schema))
  let _ ← checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] src.scope (some pred)
  return ()

def check (p : Profile) (ts : Catalog) (state : Option State) (cmd : CopyCommand) (fuel : Nat) :
    Except Failure (Certificate p ts state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "copy.catalog" "Supply the file, program and ordinary-table COPY privileges")
  | some s =>
    if wf : wellFormed ts s then
      let ⟨env⟩ ← checkEnvironment p ts []
      match hc : endpoint s cmd.fromInput cmd.endpoint with
      | .error e => throw (fail e)
      | .ok _ =>
        checkFilter p ts s cmd fuel
        match ht : prepare ts s cmd with
        | .error e => throw (fail e)
        | .ok _ =>
          match ho : options cmd.fromInput cmd.options with
          | .error e => throw (fail e)
          | .ok o =>
            let transfer ← derive p ts s o fuel cmd.subject cmd.fromInput cmd.predicate
            return ⟨s,o,transfer.val,hs,⟨env.wellFormed,env.supported,env.collations⟩,wf,hc,ht,ho,transfer.property⟩
    else throw (invalid "copy.catalog" "Inconsistent relation and column COPY privileges")
end SQLean.CopyContract
