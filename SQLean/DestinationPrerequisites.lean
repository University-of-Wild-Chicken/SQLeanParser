import SQLean.ObjectPrerequisites
import SQLean.QueryMaterialization.Spec
import SQLean.PreparedContract.Report

/-! Bind the unresolved destination to the parsed statement. Planning alone
does not construct relation storage. Guards can bypass physical checks. -/
namespace SQLean.DestinationPrerequisites
open Advanced
open Lean (Json toJson)

def conditions := [
  "The source and target share a stable PostgreSQL 16 catalog, effective search path and role.",
  "Table methods use the stock heap handler and option inventory. Additional names for that handler require explicit registration.",
  "Earlier failures in analysis, namespace lookup, permissions or target collisions may determine the first SQLSTATE."]

def handlerConditions (source : String) : List String := Id.run do
  let some site := (Json.parse source >>= (·.getObjVal? "executeIntoState")).toOption | return []
  if (site.getObjVal? "heapMethods").isOk then
    return ["Each additional heap method is backed by pg_catalog.heap_tableam_handler with stock heap reloptions."]
  return []

def registryText (source : String) (saved : Option String) : Except SelectContract.Failure (Option String) := do
  let obj ← (Json.parse source >>= Json.getObj?).mapError (SelectContract.invalid "prepared_registry")
  let some embedded := obj.get? "preparedState" | return saved
  if saved.isSome then throw (SelectContract.invalid "prepared_registry" "Supply the prepared registry once")
  return some embedded.compress

private theorem no_columns {sel : Advanced.Select} (empty : sel.items = [])
    (valid : SelectContract.SelectValid p cat ps
        ⟨.select sel,ctes,false,orders,limit,offset,locks,offsetFirst⟩ cols) : cols = [] := by
  cases valid with
  | certified _ _ _ q _ =>
    cases q with
    | recursiveWith _ _ wrong => contradiction
    | basic _ _ _ items =>
      rw [empty] at items
      cases items
      rfl

inductive Excess : MaterializationDDL → Prop where
  | empty {sel : Advanced.Select} (empty : sel.items = []) :
    Excess (.create mat false ns n (a :: aliases)
      ⟨.select sel,ctes,false,orders,limit,offset,locks,offsetFirst⟩ data)

def excess? : (cmd : MaterializationDDL) → Option (PLift (Excess cmd))
  | .create _ false _ _ (_ :: _) ⟨.select core,_,false,_,_,_,_,_⟩ _ =>
    if h : core.items = [] then some ⟨.empty h⟩ else none
  | _ => none

theorem excess_excludes (bad : Excess cmd) :
    ¬ Nonempty (MaterializationContract.Certificate p st cmd) := by
  rintro ⟨cert⟩
  rcases cert with ⟨before,_,_,_,_,_,after,step,_⟩
  cases bad with
  | empty h =>
    cases step with
    | create _ _ query cols =>
      have no := no_columns h query
      simp [MaterializationContract.storedColumnsOk, ViewContract.ColumnsValid, no] at cols

inductive Request where
  | materialization (cmd : MaterializationDDL)
  | query (cmd : QueryInto)
  | execute (cmd : ExecuteInto)
  | into (dest : SelectIntoTarget) (query : Advanced.Query)

structure Plan where
  request : Request
  mode : QueryMaterialization.Mode

def identify? : Advanced.Statement → Option Plan
  | .materialization c => some ⟨.materialization c,.create⟩
  | .queryInto c => some ⟨.query c,.create⟩
  | .executeInto c => some ⟨.execute c,.create⟩
  | .selectInto t q => some ⟨.into t q,.create⟩
  | .explainCommand opts child =>
    let mode := QueryMaterialization.explainMode opts
    match child with
    | .materialization c => some ⟨.materialization c,mode⟩
    | .queryInto c => some ⟨.query c,mode⟩
    | .executeInto c => some ⟨.execute c,mode⟩
    | .selectInto t q => some ⟨.into t q,mode⟩
    | _ => none
  | _ => none

inductive Failure : Request → Type where
  | aliases (bad : Excess c) : Failure (.materialization c)
  | destination {c : QueryInto} (why : QueryMaterialization.Obstruction)
      (bad : QueryMaterialization.obstruction c.destination = some why) : Failure (.query c)

def failure? : (r : Request) → Option (Failure r)
  | .materialization c => (excess? c).map (fun h => .aliases h.down)
  | .query c =>
    match h : QueryMaterialization.obstruction c.destination with
    | some why => some (.destination why h)
    | none => none
  | _ => none

def Failure.diagnostic : Failure r → String × String
  | .aliases _ => ("aliases","A zero-column query cannot supply nonempty destination aliases.")
  | .destination .onCommit _ => ("on-commit","ON COMMIT requires a temporary destination.")
  | .destination .heapFlag _ => ("heap-flag","A destination option is unknown to the stock heap handler.")

structure Report (source : String) (stmt : Advanced.Statement) where
  context : ObjectPrerequisites.Compact source
  plan : Plan
  bound : identify? stmt = some plan

def inspect? (source : String) (stmt : Advanced.Statement) : Option (Report source stmt) := do
  match h : identify? stmt with
  | none => none
  | some p => return ⟨← ObjectPrerequisites.compact? source,p,h⟩

def Report.problem? (r : Report src stmt) : Option (String × String) :=
  if r.plan.mode == .plan then none else (failure? r.plan.request).map Failure.diagnostic

/-- A compact exclusion must rule out every corresponding execution
certificate. Prepared lookup and direct SELECT INTO stay conditional. -/
def Excluded (mode : QueryMaterialization.Mode) : Request → Prop
  | .materialization cmd => ∀ p st, ¬ Nonempty (MaterializationContract.Certificate p st cmd)
  | .query cmd => ∀ p st site, ¬ Nonempty (QueryMaterialization.Certificate p st site cmd mode)
  | .execute _ | .into .. => False

theorem Failure.excludes (f : Failure request) (run : mode ≠ QueryMaterialization.Mode.plan) :
    Excluded mode request := by
  cases f with
  | aliases bad => exact fun _ _ => excess_excludes bad
  | destination _ bad => exact fun _ _ _ => QueryMaterialization.obstructed_destination bad run

theorem Report.excludes (r : Report src stmt) (diagnosed : r.problem? = some issue) :
    r.plan.mode ≠ QueryMaterialization.Mode.plan ∧ Excluded r.plan.mode r.plan.request := by
  have run : r.plan.mode ≠ QueryMaterialization.Mode.plan := by
    intro planning
    unfold Report.problem? at diagnosed
    rw [planning] at diagnosed
    contradiction
  refine ⟨run,?_⟩
  cases inspect : failure? r.plan.request with
  | none => simp [Report.problem?,inspect] at diagnosed
  | some failure => exact failure.excludes run

private def property (field ty : String) : Json :=
  Json.mkObj [("field",toJson field),("type",toJson ty)]

private def prerequisites (plan : Plan) : List Json :=
  let mat := property "materializationState" "MaterializationContract.State"
  let site := property "executeIntoState" "PreparedMaterialization.Site"
  match plan.request with
  | .into .. =>
    if plan.mode == .create then
      [property "tableNamespace" "TableNamespace.State",property "viewDefinitions" "ViewDefinitionContract.State"]
    else [mat,site]
  | .execute _ => [mat,site,property "preparedState" "PreparedContract.Snapshot"]
  | .query _ => [mat,site]
  | .materialization _ => [mat]

private def creation (operation : String) (d : IntoDestination) (data : Bool) : List (String × Json) :=
  let target := d.target.database.toList ++ d.target.schema.toList ++ [d.target.name]
  let persistence := match d.persistence with
    | .permanent => "permanent" | .unlogged => "unlogged" | .temporary => "temporary"
  [("target",toJson target),("operation",toJson operation),("guarded",toJson d.guarded),
   ("persistence",toJson persistence),("aliases",toJson d.aliases),("withData",toJson data),
   ("accessMethod",toJson d.accessMethod),("tablespace",toJson d.tablespace)]

private def details : Request → List (String × Json)
  | .materialization (.refresh concurrent ns n data) =>
    [("operation",toJson "refresh"),("target",toJson (ns.toList ++ [n])),
     ("concurrently",toJson concurrent),("withData",toJson data)]
  | .materialization (.create mat guarded ns n cols _ data) =>
    creation (if mat then "create-materialized-view" else "create-table")
      ⟨⟨n,ns,none⟩,.permanent,guarded,cols,none,[],false,none,none⟩ data
  | .query c =>
    creation (if c.materialized then "create-materialized-view" else "create-table") c.destination c.withData
  | .execute c => creation "execute" c.destination c.withData ++
    [("prepared",toJson c.prepared),("argumentCount",toJson c.args.length)]
  | .into t _ => creation "select-into" t.destination true

def Report.json (r : Report src stmt) : Json :=
  let mode := match r.plan.mode with | .create => "create" | .plan => "plan" | .analyze => "analyze"
  let problem := r.problem?
  Json.mkObj ([("kind",toJson "destination-prerequisites"),("stage",toJson "catalog-check"),
    ("status",toJson (if problem.isSome then "invalid" else "unsupported")),
    ("resolution",toJson ((problem.map Prod.fst).getD "registration")),("mode",toJson mode),
    ("conditions",toJson conditions),("obligations",toJson (if problem.isSome then [] else prerequisites r.plan))] ++
    details r.plan.request)

end SQLean.DestinationPrerequisites
