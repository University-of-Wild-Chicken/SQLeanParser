import SQLean.DestinationLookup
import SQLean.PreparedMaterialization.Checker
import SQLean.SchemaContract.Json
import SQLean.MaterializationContract.Json

/-! Register a self-contained query destination from namespace, actor and
physical placement facts. No source relation is inferred from a name. -/
namespace SQLean.DestinationRegistration
open Advanced SelectContract DestinationPrerequisites
open Lean (Json toJson)
open PreparedMaterialization (Site Placement)
open QueryMaterialization (Mode)
abbrev State := MaterializationContract.State
abbrev Key := TableNamespace.ObjectName
abbrev Address := MaterializationContract.Id

structure Inventory where
  ns : TableNamespace.State
  roles : SchemaContract.Context
  site : Site

def Inventory.coherent (e : Inventory) : Bool :=
  let schemas := e.roles.namespaces.map (·.name)
  e.roles.wellFormed && TableNamespace.wellFormed e.ns && e.ns.searchPath.contains "pg_catalog" &&
    e.ns.namespaces.all schemas.contains && e.ns.searchPath.contains e.ns.creationSchema &&
    e.site.temporarySchema.all (fun n => e.ns.namespaces.contains n && e.ns.searchPath.contains n) &&
    e.site.otherPrepared.all TableNamespace.idOK

def inventory? (source : String) : Option Inventory := do
  let fields ← (Json.parse source >>= Json.getObj?).toOption
  guard (fields.get? "tables" == some (.arr #[]) && fields.toList.all (fun (k,v) =>
    ["tables","tableNamespace","schemaState","executeIntoState","preparedState"].contains k ||
      (k == "rawModeVariables" && v == .arr #[])))
  let some ns ← (DDLContract.SchemaCreate.decode source).toOption | none
  let some actor ← (SchemaContract.decodeEnvironment source).toOption | none
  let some site ← (PreparedMaterialization.decode source).toOption | none
  let e := Inventory.mk ns actor site
  guard e.coherent
  return e

def key (id : Address) : Key := (id.schema,id.name)
def address (k : Key) : Address := ⟨k.1,k.2⟩

/-- Only the target name and its potential implicit array participate.
Use effective schema and tablespace privileges without a superuser
override. The result is local to this statement. -/
def project (e : Inventory) (n : Name) : State :=
  {actor := e.roles.currentUser, superuser := false, ownedRoles := []
   schemas := e.roles.namespaces.map (·.name), usableSchemas := e.ns.searchPath
   createSchemas := e.ns.createSchemas, creationSchema := some e.ns.creationSchema
   searchPath := e.ns.searchPath, closedNames := [n]
   otherRelations := (e.ns.relations.filter (·.2 == n)).map address
   types := (e.ns.types.filter (fun k => k.2 == n || k.2 == "_" ++ n)).map address
   stores := []}

private theorem equal (a b : ViewContract.ViewName) : (a == b) = true ↔ a = b := by
  cases a
  cases b
  change (_ == _ && _ == _) = true ↔ _
  simp

local instance : LawfulBEq ViewContract.ViewName where
  eq_of_beq := (equal _ _).mp
  rfl := (equal _ _).mpr rfl

theorem membership (names : List Key) (id : Address) (p : Key → Bool)
    (selected : p (key id) = true) :
    ((names.filter p).map address).contains id = names.contains (key id) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨k,⟨h,_⟩,rfl⟩
    exact h
  · intro h
    exact ⟨key id,⟨h,selected⟩,rfl⟩

theorem occupancy (e : Inventory) (id : Address) :
    DestinationLookup.Agrees e.ns id (project e id.name) := by
  simpa [DestinationLookup.Agrees,MaterializationContract.occupied,MaterializationContract.lookup,
    project,key] using membership e.ns.relations id (·.2 == id.name) (by simp [key])

theorem row_type (e : Inventory) (id : Address) :
    (project e id.name).types.contains id = e.ns.types.contains (key id) :=
  membership _ _ (fun k => k.2 == id.name || k.2 == "_" ++ id.name) (by simp [key])

theorem array_type (e : Inventory) (id : Address) :
    (project e id.name).types.contains (MaterializationContract.arrayId id) =
      e.ns.types.contains (id.schema,"_" ++ id.name) :=
  membership _ (MaterializationContract.arrayId id)
    (fun k => k.2 == id.name || k.2 == "_" ++ id.name) (by simp [key,MaterializationContract.arrayId])

theorem missing_prepared {c : ExecuteInto} (e : Inventory) (id : Address)
    (vacant : e.ns.relations.contains (key id) = false)
    (missing : PreparedContract.named registry c.prepared = []) :
    ¬ Nonempty (PreparedMaterialization.Valid p (project e id.name) e.site registry
        c id explained run after placement) := by
  have free := (occupancy e id).trans vacant
  rintro ⟨step⟩
  cases step <;> simp_all

def extend (ns : TableNamespace.State) (id : Address) : TableNamespace.State :=
  {ns with relations := ns.relations ++ [key id]
           types := ns.types ++ [key id,key (MaterializationContract.arrayId id)]}

theorem preserved (ns : TableNamespace.State) (id : Address) (k : Key)
    (row : k ≠ key id) (array : k ≠ key (MaterializationContract.arrayId id)) :
    ((extend ns id).relations.contains k = ns.relations.contains k) ∧
    ((extend ns id).types.contains k = ns.types.contains k) := by
  simp [extend, row, array]

theorem added (e : Inventory) (id : Address) (aliases definition cols rows data) :
    let state := MaterializationContract.createStore (project e id.name) id aliases definition cols rows data
    state.stores.map (·.id) = [id] ∧ state.stores.map (·.owner) = [e.roles.currentUser] ∧
    state.types.map key = (project e id.name).types.map key ++ [key id,key (MaterializationContract.arrayId id)] := by
  simp [MaterializationContract.createStore,project]

inductive Action where
  | select (c : QueryInto)
  | prepared (c : ExecuteInto)
  | refresh (concurrent : Bool) (schema : Option Name) (name : Name) (data : Bool)

def action? : Request → Option Action
  | .materialization (.refresh concurrent ns n data) => some (.refresh concurrent ns n data)
  | .materialization (.create mv g schema name aliases q data) =>
    some (.select ⟨⟨⟨name,schema,none⟩,.permanent,g,aliases,none,[],false,none,none⟩,mv,q,data,none⟩)
  | .query c => some (.select c)
  | .into t q => some (.select (QueryMaterialization.selectCommand t q))
  | .execute c => some (.prepared c)

def Action.name : Action → Name
  | .select c => c.destination.target.name
  | .prepared c => c.destination.target.name
  | .refresh _ _ n _ => n

def permitted (e : Inventory) (d : IntoDestination) : Bool := Id.run do
  let target := d.target
  if target.schema == some "pg_temp" || (target.schema.isNone && d.persistence == .temporary) then
    return e.site.temporarySchema.isSome && e.site.temporaryPrivilege
  let ns := target.schema.getD e.ns.creationSchema
  return !ns.startsWith "pg_" && ns != "information_schema" &&
    (e.ns.searchPath.contains ns || !(e.roles.namespaces.map (·.name)).contains ns)

def standaloneEntry (r : PreparedContract.Entry) : Bool := Id.run do
  let .query q := r.definition.body | return false
  match q.body with
  | .select core => return q == {body := .select {items := core.items}} && core.items.all fun
      | .expression (.literal _) _ | .expression (.parameter (.numbered _)) _ | .expression .null _ => true
      | _ => false
  | _ => return false

def registry? (source : String) (column : OutputColumn → Json) : Option PreparedContract.Registry := do
  let text ← (registryText source none).toOption
  let some text := text | return []
  let reg := (← (PreparedContract.decode .basicV37 [] text 1024 column).toOption).registry
  guard (reg.all standaloneEntry)
  return reg

def run (mode : Mode) := mode != .plan
def explained (mode : Mode) := mode != .create

/-- Reuse the typed planning and execution proofs, including skip, parameter
binding, placement, tuple construction and final-state checks. -/
inductive Derivation (e : Inventory) (mode : Mode) (reg : PreparedContract.Registry) :
    Action → Option State → Option Placement → Type where
  | select (cert : QueryMaterialization.Certificate .basicV37
      (some (project e c.destination.target.name)) (some e.site) c mode) :
      Derivation e mode reg (.select c) cert.after cert.physical
  | prepared (cert : PreparedMaterialization.Certificate .basicV37
      (some (project e c.destination.target.name)) (some e.site) reg c (run mode) (explained mode)) :
      Derivation e mode reg (.prepared c) cert.after cert.physical

structure Result (e : Inventory) (mode : Mode) (reg : PreparedContract.Registry) (op : Action) where
  after : Option State
  placement : Option Placement
  proof : Derivation e mode reg op after placement

private def outside := SelectContract.unsupported "destination.registration" "More catalog facts are required"

def execute (e : Inventory) (mode : Mode) (reg : PreparedContract.Registry) :
    (op : Action) → Except Failure (Result e mode reg op)
  | .select c => do
    unless c.innerInto.isNone && (!c.materialized || c.destination.persistence == .permanent) do throw outside
    if let some ⟨why,_⟩ := DestinationLookup.inputError? ⟨e.ns,none⟩ c.query then
      if let some code := why.error then
        throw (SelectContract.invalid ("postgresql." ++ code) "Source name does not resolve in this query")
    unless permitted e c.destination && QueryMaterialization.standaloneSource c.query do throw outside
    let cert ← QueryMaterialization.check .basicV37 (some (project e c.destination.target.name))
      (some e.site) c mode
    return ⟨_,_,.select cert⟩
  | .prepared c => do
    unless permitted e c.destination && reg.all standaloneEntry do throw outside
    let cert ← PreparedMaterialization.check .basicV37 (some (project e c.destination.target.name))
      (some e.site) reg c (run mode) 1024 (explained mode)
    return ⟨_,_,.prepared cert⟩
  | .refresh _ schema n _ => do
    if mode == .create && DestinationLookup.clear ⟨e.ns,none⟩ schema n then
      throw (SelectContract.invalid "postgresql.42P01" "No refresh target on the registered path")
    if mode == .create && DestinationLookup.withoutType ⟨e.ns,none⟩ schema n then
      throw (SelectContract.invalid "postgresql.42809" "A refreshable relation needs a row type")
    throw outside

/-- Never export the projection as a complete materialization catalog.
The public successor carries the original names plus the one newly
stored relation and its two associated type identities. -/
inductive Mutation (e : Inventory) : Option State → Option Placement → Type where
  | unchanged (same : after.all (fun s => s == project e n) = true) : Mutation e after none
  | created (row : MaterializationContract.Store)
      (stored : s.stores = [row]) (actor : row.owner = e.roles.currentUser)
      (target : row.id = ⟨p.schema,p.name⟩)
      (types : s.types = (project e row.id.name).types ++ [row.id,MaterializationContract.arrayId row.id])
      (fresh : e.ns.relations.contains (key row.id) = false)
      (legal : TableNamespace.wellFormed (extend e.ns row.id) = true) : Mutation e (some s) (some p)

def mutation? (e : Inventory) (n : Name) : (after : Option State) → (placement : Option Placement) →
    Option (Mutation e after placement)
  | after, none => do
    if same : after.all (fun s => s == project e n) then return .unchanged same
    none
  | some s, some p => do
    match stored : s.stores with
    | [row] =>
      if h : row.owner = e.roles.currentUser ∧ row.id = ⟨p.schema,p.name⟩ ∧
          s.types = (project e row.id.name).types ++ [row.id,MaterializationContract.arrayId row.id] ∧
          e.ns.relations.contains (key row.id) = false ∧ TableNamespace.wellFormed (extend e.ns row.id) = true then
        return .created row stored h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      none
    | _ => none
  | _, _ => none

structure Input (source : String) (stmt : Advanced.Statement) (column : OutputColumn → Json) where
  env : Inventory
  envBound : inventory? source = some env
  plan : Plan
  identified : identify? stmt = some plan
  options : ExplainContract.OptionsValid (DestinationLookup.explainOptions stmt)
  op : Action
  extracted : action? plan.request = some op
  registry : PreparedContract.Registry
  decoded : registry? source column = some registry
  legal : PreparedMaterialization.legal env.site (project env op.name) = true
  unique : (registry.map (·.definition.name) ++ env.site.otherPrepared).Nodup

inductive Decision (i : Input source stmt column) where
  | rejected (diag : Diagnostic) (sql : diag.code.startsWith "postgresql.")
      (failed : execute i.env i.plan.mode i.registry i.op = .error (.invalid diag))
  | accepted (result : Result i.env i.plan.mode i.registry i.op)
      (checked : execute i.env i.plan.mode i.registry i.op = .ok result)
      (change : Mutation i.env result.after result.placement)

structure Certificate (source : String) (stmt : Advanced.Statement) (column : OutputColumn → Json) where
  input : Input source stmt column
  decision : Decision input

def check? (source : String) (stmt : Advanced.Statement) (column : OutputColumn → Json) :
    Option (Certificate source stmt column) := do
  let ⟨e,env⟩ ← (inventory? source).attach
  let ⟨p,identified⟩ ← (identify? stmt).attach
  let .isTrue opts := (inferInstance : Decidable (ExplainContract.OptionsValid (DestinationLookup.explainOptions stmt))) | none
  let ⟨op,extracted⟩ ← (action? p.request).attach
  let ⟨reg,decoded⟩ ← (registry? source column).attach
  if h : PreparedMaterialization.legal e.site (project e op.name) = true ∧
      (reg.map (·.definition.name) ++ e.site.otherPrepared).Nodup then
    let input : Input source stmt column := ⟨e,env,p,identified,opts,op,extracted,reg,decoded,h.1,h.2⟩
    match step : execute e p.mode reg op with
    | .error (.invalid diag) =>
      if code : diag.code.startsWith "postgresql." then return ⟨input,.rejected diag code step⟩
    | .ok result =>
      let change ← mutation? e op.name result.after result.placement
      return ⟨input,.accepted result step change⟩
    | _ => none
  none

def Certificate.issue (c : Certificate source stmt column) : Option Diagnostic :=
  match c.decision with
  | .rejected diag _ _ => some diag
  | .accepted .. => none

def Mutation.output {e : Inventory} : Mutation e after placement → List (String × Json)
  | .created (s := state) (p := p) row .. =>
    [("outputTableNamespace",toJson (extend e.ns row.id)),("outputTablePlacement",toJson p),
     ("createdStores",((MaterializationContract.encode state).getObjVal? "stores").toOption.getD .null)]
  | _ => []

def Certificate.output (c : Certificate source stmt column) : List (String × Json) :=
  match c.decision with
  | .accepted _ _ change => change.output
  | .rejected .. => []

def conditions := [
  "The namespace and schema inventories describe this session. Effective schema and tablespace privileges include superuser rights. Physical defaults and prepared names are complete.",
  "Stock PostgreSQL 16.15 types and operators, no concurrent DDL, extension checks, event triggers or security hooks. The new store is observed before ON COMMIT actions."]

end SQLean.DestinationRegistration
