import SQLean.PreparedMaterialization.Spec

namespace SQLean.QueryMaterialization
open Advanced SelectContract PreparedMaterialization

def profileName := "sqlean-pg16-query-materialization-v0.1"

/-- Planning performs source privilege checks. Standalone WITH NO DATA can
build its relation directly from the analyzed target list. -/
inductive Mode where | create | plan | analyze deriving BEq, DecidableEq, Inhabited

def explainMode (options : List ExplainOption) : Mode := if explainFlag options .analyze then .analyze else .plan

def selectCommand (t : SelectIntoTarget) (q : Advanced.Query) : QueryInto :=
  ⟨t.destination,false,q,true,none⟩

/-- The binder has expanded stars and qualified each stored table reference.
It declines query shapes whose dependencies it cannot enumerate. -/
def sourceRelation (s : State) (q : Advanced.Query) : Result (Option MaterializationContract.Store) := do
  match q.body with
  | .values _ => return none
  | .select core =>
    match core.source with
    | none => return none
    | some (.table n _ [] (some ns)) =>
      let some r := MaterializationContract.lookup s ⟨ns,n⟩ | throw (.outside "source relation inventory")
      return some r
    | _ => throw (.outside "source relation binding")
  | _ => throw (.outside "query source dependencies")

def createStorage (s : State) (x : Site) (c : QueryInto) (id : Id) (bound : Advanced.Query)
    (out : List OutputColumn) : Result (State × Placement) := do
  let d := c.destination
  unless d.aliases.length ≤ out.length do throw (.sql "42601")
  if c.materialized && x.temporarySchema == some id.schema then throw (.sql "42501")
  let placement ← destinationPlacement s x d id
  let cols := MaterializationContract.projected d.aliases out
  unless (cols.map (·.name)).Nodup do throw (.sql "42701")
  unless cols.length ≤ 1600 do throw (.sql "54011")
  unless s.usableSchemas.contains id.schema && MaterializationContract.storedColumnsOk d.aliases out &&
      MaterializationContract.exactStorage out do throw (.outside "stored tuple descriptor or schema visibility")
  unless id.name.utf8ByteSize ≤ 62 && !s.types.contains id && !s.types.contains (MaterializationContract.arrayId id) do
    throw (.outside "row type or implicit array name")
  let some rows := MaterializationContract.dataRows s s.actor c.query out c.withData | throw (.outside "exact result rows")
  let definition := if c.materialized then some bound else none
  return (MaterializationContract.createStore s id d.aliases definition out rows c.withData,placement)

/-- An occupied IF NOT EXISTS destination can bypass physical checks.
Plain EXPLAIN does not create storage. -/
inductive Obstruction where | onCommit | heapFlag deriving Repr, BEq

def obstruction (d : IntoDestination) : Option Obstruction :=
  if d.guarded then none
  else if d.persistence != .temporary && d.onCommit.isSome then some .onCommit
  else if unrecognizedFlag d then some .heapFlag
  else none

inductive Transition (s : State) (x : Site) (c : QueryInto) (id : Id) (bound : Advanced.Query)
    (out : List OutputColumn) (source : Option MaterializationContract.Store) :
    Mode → Option State → Option Placement → Prop where
  | skipped (exists_ : MaterializationContract.occupied s id = true) (guarded : c.destination.guarded = true) :
      Transition s x c id bound out source mode (if mode == .plan then none else some s) none
  | plan (absent : MaterializationContract.occupied s id = false)
      (readable : source.all (fun r => s.superuser || r.owner == s.actor || r.readers.contains s.actor) = true) :
      Transition s x c id bound out source .plan none none
  | created (run : mode ≠ .plan) (absent : MaterializationContract.occupied s id = false)
      (readable : (mode == .create && !c.withData) || source.all (fun r => s.superuser || r.owner == s.actor || r.readers.contains s.actor))
      (stored : createStorage s x c id bound out = .ok (after,physical)) (wellFormed : MaterializationContract.legal after = true) :
      Transition s x c id bound out source mode (some after) (some physical)

structure Certificate (p : Profile) (st : Option State) (site : Option Site) (c : QueryInto) (mode : Mode) where
  before : State
  supplied : st = some before
  context : Site
  provided : site = some context
  coherent : legal context before = true
  singleTarget : c.innerInto = none
  columns : List OutputColumn
  typed : SelectValid p (MaterializationContract.catalog before) [] c.query columns
  bound : Advanced.Query
  definition : MaterializationContract.bindDefinition before c.query = some bound
  source : Option MaterializationContract.Store
  references : sourceRelation before bound = .ok source
  permanent : !c.materialized || (c.destination.persistence != .unlogged && source.all (fun r => context.temporarySchema != some r.id.schema))
  id : Id
  resolved : destinationTarget before context c.destination = .ok id
  after : Option State
  physical : Option Placement
  transition : Transition before context c id bound columns source mode after physical

/-- For SELECT of only literals (including the zero-column SELECT), nothing
in the source can depend on a relation lookup. PostgreSQL rejects UNLOGGED
on a materialized view after source analysis and before testing the target
or IF NOT EXISTS. More complex sources need a resolved input catalog. -/
def standaloneSource (q : Advanced.Query) : Bool := Id.run do
  let .select core := q.body | return false
  return q == {body := .select {items := core.items}} && core.items.all (fun
    | .expression (.literal _) _ => true
    | _ => false)

theorem unlogged_no_certificate {c : QueryInto} (view : c.materialized = true)
    (persist : c.destination.persistence = Advanced.TablePersistence.unlogged) :
    ¬ Nonempty (Certificate p st site c mode) := by
  rintro ⟨cert⟩
  have valid := cert.permanent
  have same : (TablePersistence.unlogged != TablePersistence.unlogged) = false := rfl
  simp [view,persist,same] at valid

theorem doubleInto_no_certificate (h : c.innerInto.isSome = true) : ¬ Nonempty (Certificate p st site c mode) := by
  rintro ⟨cert⟩
  simp [cert.singleTarget] at h

theorem obstructed_transition {c : QueryInto} (failure : obstruction c.destination = some issue) (execute : mode ≠ Mode.plan)
    (step : Transition s x c targetId bound out source mode after physical) : False := by
  cases step with
  | skipped _ guarded => simp [obstruction,guarded] at failure
  | plan => exact execute rfl
  | created _ _ _ stored _ =>
    unfold createStorage at stored
    cases place : destinationPlacement s x c.destination targetId with
    | error issue =>
      simp only [place,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at stored
      split at stored <;> first | contradiction | split at stored <;> contradiction
    | ok p =>
      obtain ⟨commit,flag⟩ := placement_obligations place
      have permitted : (c.destination.persistence != .temporary && c.destination.onCommit.isSome) = false := by
        cases hp : c.destination.persistence <;> cases ho : c.destination.onCommit <;>
          first | rfl | rw [hp,ho] at commit; contradiction
      simp only [obstruction,permitted,flag] at failure
      split at failure <;> contradiction

theorem obstructed_destination {c : QueryInto} (failure : obstruction c.destination = some issue) (execute : mode ≠ Mode.plan) :
    ¬ Nonempty (Certificate p st site c mode) := by
  rintro ⟨cert⟩
  exact obstructed_transition failure execute cert.transition

end SQLean.QueryMaterialization
