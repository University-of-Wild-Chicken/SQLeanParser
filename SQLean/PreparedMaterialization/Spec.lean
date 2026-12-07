import SQLean.MaterializationContract.Spec
import SQLean.PreparedContract.Spec
import SQLean.DDLContract.HeapSettings

namespace SQLean.PreparedMaterialization
open Advanced SelectContract
abbrev State := MaterializationContract.State
abbrev Id := MaterializationContract.Id

def profileName := "sqlean-pg16-prepared-materialization-v0.1"

structure Space where
  name : Name
  oid : Nat
  create : Bool
  deriving Repr, BEq, Inhabited

/-- Effective physical defaults and the already initialized session temporary
namespace. Each effective default tablespace is supplied as one resolved OID. -/
structure Site where
  database : Name
  otherPrepared : List Name
  temporarySchema : Option Name
  temporaryPrivilege : Bool
  databaseSpace : Nat
  permanentSpace : Nat
  temporarySpace : Nat
  tablespaces : List Space
  accessMethods : List (Name × Bool)
  defaultMethod : Name
  deriving Repr, BEq, Inhabited

structure Placement where
  schema : Name
  name : Name
  persistence : String
  accessMethod : Name
  /-- pg_class.reltablespace is zero for the database's default tablespace. -/
  tablespace : Nat
  options : List String
  onCommit : Option String
  deriving Repr, BEq, Inhabited

inductive Issue where | outside (why : String) | sql (code : String) deriving Repr, BEq
abbrev Result := Except Issue

private def need (b : Bool) (code : String) : Result Unit := unless b do throw (.sql code)
private def covered (b : Bool) (msg : String) : Result Unit := unless b do throw (.outside msg)

def legal (x : Site) (s : State) := MaterializationContract.legal s &&
  x.otherPrepared.Nodup && DDLContract.exactName x.database && x.temporarySchema.all (fun n =>
    n.startsWith "pg_temp_" && (n.drop 8).toString.toNat?.isSome && s.schemas.contains n) &&
  (x.tablespaces.map (·.oid)).Nodup && (x.tablespaces.map (·.name)).Nodup &&
  [x.databaseSpace,x.permanentSpace,x.temporarySpace].all (fun i => x.tablespaces.any (·.oid == i)) &&
  (x.accessMethods.map Prod.fst).Nodup && x.accessMethods.contains (x.defaultMethod,true)

def destinationTarget (s : State) (x : Site) (c : IntoDestination) : Result Id := do
  need (c.target.database.all (· == x.database)) "0A000"
  let ns ← if c.target.schema == some "pg_temp" || (c.target.schema.isNone && c.persistence == .temporary) then do
      let some sc := x.temporarySchema | do
        need x.temporaryPrivilege "42501"
        throw (.outside "temporary namespace allocation")
      pure sc
    else do
      let some sc := c.target.schema <|> s.creationSchema | throw (.sql "3F000")
      need (s.schemas.contains sc) "3F000"
      pure sc
  covered (s.closedNames.contains c.target.name) "complete destination relation and type names"
  return ⟨ns,c.target.name⟩

/-- Stock PostgreSQL 16 heap reloptions, including the options shared with TOAST. -/
private def heapOptionNames : List String := [
  "autovacuum_enabled", "user_catalog_table", "vacuum_truncate",
  "fillfactor", "autovacuum_vacuum_threshold", "autovacuum_vacuum_insert_threshold",
  "autovacuum_analyze_threshold", "autovacuum_vacuum_cost_limit", "autovacuum_freeze_min_age",
  "autovacuum_multixact_freeze_min_age", "autovacuum_freeze_max_age", "autovacuum_multixact_freeze_max_age",
  "autovacuum_freeze_table_age", "autovacuum_multixact_freeze_table_age", "log_autovacuum_min_duration",
  "toast_tuple_target", "parallel_workers", "autovacuum_vacuum_cost_delay",
  "autovacuum_vacuum_scale_factor", "autovacuum_vacuum_insert_scale_factor", "autovacuum_analyze_scale_factor",
  "vacuum_index_cleanup"]

private def heapDestinationOptions (entries : List (Name × Option Name)) : Result (List String) := do
  if let some opts := DDLContract.TableStorage.heapSettings entries then return opts
  if let [(n,v)] := entries then
    if n == "oids" then
      if v.isNone || v.any (fun a => ["on","true","1","yes"].contains a.toLower) then throw (.sql "0A000")
      if v.any (fun a => ["off","false","0","no"].contains a.toLower) then return []
    else if !heapOptionNames.contains n then throw (.sql "22023")
    if n == "fillfactor" then
      if let some val := v.bind String.toInt? then
        if val < 10 || val > 100 then throw (.sql "22023")
    if ["autovacuum_enabled","user_catalog_table","vacuum_truncate"].contains n && v.isNone then return [n ++ "=true"]
  if !(entries.map Prod.fst).Nodup && entries.all (fun e => e.1 == "fillfactor" && (e.2.bind String.toNat?).isSome) then
    throw (.sql "22023")
  throw (.outside "heap storage options")

def destinationPlacement (s : State) (x : Site) (c : IntoDestination) (id : Id) : Result Placement := do
  need (c.persistence == .temporary || c.onCommit.isNone) "42P16"
  need (s.superuser || s.createSchemas.contains id.schema) "42501"
  let temp := x.temporarySchema == some id.schema
  covered (temp || !id.schema.startsWith "pg_temp_") "another session's temporary schema"
  if c.persistence == .temporary then need temp "42P16"
  if c.persistence == .unlogged then need (!temp) "42P16"
  let space ← match c.tablespace with
    | some name =>
      let some ts := x.tablespaces.find? (·.name == name) | throw (.sql "42704")
      pure ts
    | none =>
      let some ts := x.tablespaces.find? (·.oid == (if temp then x.temporarySpace else x.permanentSpace))
        | throw (.outside "effective tablespace")
      pure ts
  need (s.superuser || space.oid == x.databaseSpace || space.create) "42501"
  need (space.name != "pg_global") "22023"
  let method := c.accessMethod.getD x.defaultMethod
  let some (_,isTable) := x.accessMethods.find? (·.1 == method) | throw (.sql "42704")
  need isTable "55000"
  covered (method == "heap") "table access method implementation"
  let normalized := c.storage.map fun o => (o.name,o.value.map fun
    | .identifier n | .string n | .numeric n | .operator n => n)
  covered (c.storage.all (·.namespaceName.isNone)) "TOAST or other namespaced relation options"
  let opts ← heapDestinationOptions normalized
  let persist := if temp then "t" else if c.persistence == .unlogged then "u" else "p"
  let action := c.onCommit.bind fun a => match a with | .drop => some "drop" | .deleteRows => some "delete" | .preserveRows => none
  return ⟨id.schema,id.name,persist,method,if space.oid == x.databaseSpace then 0 else space.oid,opts,action⟩

def target (s : State) (x : Site) (c : ExecuteInto) := destinationTarget s x c.destination
def placement (s : State) (x : Site) (c : ExecuteInto) := destinationPlacement s x c.destination

/-- EXECUTE always evaluates its arguments, even for a plan or WITH NO DATA.
These constant operands have exact values under their declared input types. -/
def inputValue (e : Advanced.Expr) (t : DataType) : Result Advanced.Expr := do
  if e == .null then return .null
  let integer : Option Int := match e with
    | .literal (.int n) => some (Int.ofNat n)
    | .unary .neg (.literal (.int n)) => some (-(Int.ofNat n))
    | _ => none
  if let some n := integer then
    let bits : Nat ← match t.name with
      | .smallInt => pure 16 | .int => pure 32 | .bigInt => pure 64
      | _ => throw (.outside "integer argument conversion")
    need (-(2 ^ (bits - 1) : Int) ≤ n && n < (2 ^ (bits - 1) : Int)) "22003"
    return e
  match e with
  | .literal (.text _) => covered ([TypeName.text,.varchar].contains t.name) "string argument conversion"; return e
  | .literal (.bool _) => covered (t.name == TypeName.bool) "Boolean argument conversion"; return e
  | _ => throw (.outside "EXECUTE argument evaluation")

def arguments (c : ExecuteInto) (e : PreparedContract.Entry) : Result (List Advanced.Expr) := do
  need (e.definition.types.length == c.args.length) "42601"
  (c.args.zip e.definition.types).mapM fun (a,t) => inputValue a t

private def cell (args : List Advanced.Expr) : Advanced.Expr → Option Advanced.Expr
  | .parameter (.numbered n) => do guard (0 < n); args[n-1]?
  | e@(.column ..) | e@(.literal _) | e@(.null) => some e
  | e@(.cast (.literal (.text _)) t) => do guard ([.text,.varchar].contains t.name); return e
  | _ => none

/-- Direct projections and VALUES may observe a verified bound parameter.
Source privileges also apply to SELECT plans and WITH NO DATA. -/
def boundQuery (s : State) (args : List Advanced.Expr) (q : Advanced.Query) : Result Advanced.Query := do
  covered (q.ctes.isEmpty && !q.recursive && q.orderBy.isEmpty && q.locking.isEmpty && q.limit.isNone && q.offset.isNone)
    "prepared query structure"
  match q.body with
  | .values rows =>
    let some rs := rows.mapM (List.mapM (cell args)) | throw (.outside "prepared VALUES expression")
    return {q with body := .values rs}
  | .select core =>
    covered (core.whereClause.isNone && core.groupBy.isEmpty && core.having.isNone && !core.distinct && core.distinctOn.isEmpty)
      "prepared filtering and grouping"
    if let some src := core.source then
      let .table n _ [] ns := src | throw (.outside "prepared query sources")
      let some sc := ns <|> MaterializationContract.visible s n | throw (.outside "prepared relation lookup")
      let some r := MaterializationContract.lookup s ⟨sc,n⟩ | throw (.outside "prepared relation rows")
      covered r.populated "unpopulated source relation"
      need (s.superuser || s.actor == r.owner || r.readers.contains s.actor) "42501"
    let items ← core.items.mapM fun item => match item with
      | .all .. => pure item
      | .expression e a => do
        let some val := cell args e | throw (.outside "prepared target expression")
        pure (.expression val a)
    return {q with body := .select {core with items}}
  | _ => throw (.outside "prepared set operation")

/-- PostgreSQL restricts CREATE TABLE AS EXECUTE to a prepared SELECT query. -/
def boundDefinition (s : State) (args : List Advanced.Expr) : PreparedBody → Result Advanced.Query
  | .query q => boundQuery s args q
  | .mutation _ | .selectInto .. => .error (.sql "42809")

def storage (s : State) (x : Site) (c : ExecuteInto) (id : Id) (q : Advanced.Query)
    (out : List OutputColumn) : Result (State × Placement) := do
  need (c.aliases.length ≤ out.length) "42601"
  let physical ← placement s x c id
  let cols := MaterializationContract.projected c.aliases out
  need ((cols.map (·.name)).Nodup) "42701"
  need (cols.length ≤ 1600) "54011"
  covered (s.usableSchemas.contains id.schema) "successor visibility in the materialization catalog"
  covered (MaterializationContract.storedColumnsOk c.aliases out && MaterializationContract.exactStorage out)
    "stored tuple descriptor, collations and type modifiers"
  covered (id.name.utf8ByteSize ≤ 62 && !s.types.contains id && !s.types.contains (MaterializationContract.arrayId id))
    "relation row-type and implicit array names"
  let some rows := MaterializationContract.dataRows s s.actor q out c.withData | throw (.outside "exact prepared result rows")
  return (MaterializationContract.createStore s id c.aliases none out rows c.withData,physical)

inductive Valid (p : Profile) (s : State) (x : Site) (reg : PreparedContract.Registry)
    (c : ExecuteInto) (id : Id) : Bool → Option State → Option Placement → Type where
  | skipped (present : MaterializationContract.occupied s id = true) (guarded : c.guarded = true) :
      Valid p s x reg c id run (if run then some s else none) none
  | planned (free : MaterializationContract.occupied s id = false) (entry : PreparedContract.named reg c.prepared = [e])
      (exec : PreparedContract.Certificate p (MaterializationContract.catalog s) reg (.execute c.prepared c.args))
      (args : arguments c e = .ok values) (bound : boundDefinition s values e.definition.body = .ok query) :
      Valid p s x reg c id false none none
  | created (free : MaterializationContract.occupied s id = false) (entry : PreparedContract.named reg c.prepared = [e])
      (exec : PreparedContract.Certificate p (MaterializationContract.catalog s) reg (.execute c.prepared c.args))
      (shape : exec.output = e.output) (args : arguments c e = .ok values)
      (bound : boundDefinition s values e.definition.body = .ok query)
      (stored : storage s x c id query e.output = .ok (after,physical)) (wellFormed : MaterializationContract.legal after = true) :
      Valid p s x reg c id true (some after) (some physical)

structure Certificate (p : Profile) (st : Option State) (site : Option Site) (reg : PreparedContract.Registry)
    (c : ExecuteInto) (run : Bool) where
  before : State
  supplied : st = some before
  context : Site
  provided : site = some context
  coherent : legal context before = true
  id : Id
  resolved : target before context c = .ok id
  after : Option State
  physical : Option Placement
  valid : Valid p before context reg c id run after physical

end SQLean.PreparedMaterialization
