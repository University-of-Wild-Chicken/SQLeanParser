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
  /-- Extra table methods registered with the stock heap_tableam_handler.
  The absence of this field authorizes no additional implementation. -/
  heapMethods? : Option (List Name) := none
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
  (x.accessMethods.map Prod.fst).Nodup && x.accessMethods.contains (x.defaultMethod,true) &&
    x.heapMethods?.all (fun ns => ns.Nodup && ns.all (fun n => DDLContract.exactName n &&
      n != "heap" && x.accessMethods.contains (n,true)))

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

private def placementHeader (s : State) (x : Site) (c : IntoDestination) (id : Id) : Result Placement := do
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
  covered (method == "heap" || x.heapMethods?.any (·.contains method)) "table access method implementation"
  let persist := if temp then "t" else if c.persistence == .unlogged then "u" else "p"
  let action := c.onCommit.bind fun a => match a with | .drop => some "drop" | .deleteRows => some "delete" | .preserveRows => none
  return ⟨id.schema,id.name,persist,method,if space.oid == x.databaseSpace then 0 else space.oid,[],action⟩

private def storageOptions (c : IntoDestination) : Result (List String) := do
  let normalized := c.storage.map fun o => (o.name,o.value.map fun
    | .identifier n | .string n | .numeric n | .operator n => n)
  covered (c.storage.all (·.namespaceName.isNone)) "TOAST or other namespaced relation options"
  heapDestinationOptions normalized

/-- With stock PostgreSQL heap reloptions, no catalog or default
placement can admit this flag. An extension adding reloptions is outside
the profile. The namespace checks can fail before this validation. -/
def unrecognizedFlag (d : IntoDestination) : Bool :=
  (match d.storage with
   | [opt] => opt.namespaceName.isNone && opt.value.isNone && opt.name != "oids" &&
      !heapOptionNames.contains opt.name
   | _ => false) && (storageOptions d matches .error (.sql "22023"))

def destinationPlacement (s : State) (x : Site) (c : IntoDestination) (id : Id) : Result Placement := do
  let placement ← placementHeader s x c id
  let opts ← storageOptions c
  return {placement with options := opts}

theorem placement_obligations (h : destinationPlacement s x d dest = .ok physical) :
    (d.persistence == .temporary || d.onCommit.isNone) = true ∧ unrecognizedFlag d = false := by
  cases header : placementHeader s x d dest with
  | error issue => simp [destinationPlacement,header,Bind.bind,Except.bind] at h
  | ok p =>
    constructor
    · unfold placementHeader at header
      cases flag : (d.persistence == .temporary || d.onCommit.isNone) with
      | true => rfl
      | false =>
        rw [flag] at header
        simp [need,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at header
    · cases opts : storageOptions d with
      | error issue => simp [destinationPlacement,header,opts,Bind.bind,Except.bind] at h
      | ok values => simp [unrecognizedFlag,opts]

def target (s : State) (x : Site) (c : ExecuteInto) := destinationTarget s x c.destination
def placement (s : State) (x : Site) (c : ExecuteInto) := destinationPlacement s x c.destination

/-- Integer constants in a prepared argument have a width before the
assignment to the declared parameter. Int.tdiv truncates towards zero.
The int4/8 remainder functions return zero on MIN % (-1). -/
private def fits (bits : Nat) (v : Int) : Bool :=
  -(2 ^ (bits - 1) : Int) ≤ v && v < (2 ^ (bits - 1) : Int)

private def literalInt (n : Int) : Result (Int × Nat) := do
  if fits 32 n then return (n,32)
  if fits 64 n then return (n,64)
  throw (.outside "numeric literal outside int8")

private def integral : Advanced.Expr → Result (Int × Nat)
  | .literal (.int n) => literalInt n
  | .unary .neg (.literal (.int n)) => literalInt (-Int.ofNat n)
  | .binary op l r => do
    covered ([BinOp.add,.sub,.mul,.div,.mod].contains op) "integer operator"
    let (a,w) ← integral l
    let (b,x) ← integral r
    let width := max w x
    let v ← match op with
      | .add => pure (a+b)
      | .sub => pure (a-b)
      | .mul => pure (a*b)
      | .div => do need (b != 0) "22012"; pure (a.tdiv b)
      | .mod => do need (b != 0) "22012"; pure (a.tmod b)
      | _ => throw (.outside "integer operator")
    need (fits width v) "22003"
    return (v,width)
  | _ => .error (.outside "non-integer operand")

private def integerExpr (n : Int) : Advanced.Expr :=
  if n < 0 then .unary .neg (.literal (.int n.natAbs)) else .literal (.int n.natAbs)

/-- EXECUTE evaluates nonempty parameter lists even for EXPLAIN and
WITH NO DATA. Assignment may narrow a successfully evaluated integer. -/
def inputValue (e : Advanced.Expr) (t : DataType) : Result Advanced.Expr := do
  if let .null := e then return .null
  match e with
  | .literal (.text raw) =>
    match t.name with
    | .text | .varchar => return e
    | .bool =>
      let some b := LiteralInput.booleanValue raw | throw (.sql "22P02")
      return .literal (.bool b)
    | .smallInt | .int | .bigInt =>
      let bits := if t.name == .smallInt then 16 else if t.name == .int then 32 else 64
      match LiteralInput.integerValue raw bits with
      | .ok n => return integerExpr n
      | .error code => throw (.sql code)
    | _ => throw (.outside "string argument conversion")
  | .literal (.bool _) => covered (t.name == TypeName.bool) "Boolean argument conversion"; return e
  | _ =>
    let bits : Nat ← match t.name with
      | .smallInt => pure 16 | .int => pure 32 | .bigInt => pure 64
      | _ => throw (.outside "integer argument conversion")
    let (n,_) ← integral e
    need (fits bits n) "22003"
    return integerExpr n

def arguments (c : ExecuteInto) (e : PreparedContract.Entry) : Result (List Advanced.Expr) := do
  let args := PreparedContract.effectiveOperands e.definition.types c.args
  need (e.definition.types.length == args.length) "42601"
  (args.zip e.definition.types).mapM fun (a,t) => inputValue a t

theorem arguments.noParameters {e : PreparedContract.Entry} (c : ExecuteInto)
    (empty : e.definition.types = []) : arguments c e = .ok [] := by
  simp [arguments, empty, PreparedContract.effectiveOperands, need]
  <;> rfl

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

/-- EXPLAIN EXECUTE may plan a write. With ANALYZE it can materialize
RETURNING rows as well as changing the target of the INSERT. The source
table must be an ordinary fully specified heap with no additional effects. -/
private def insertedRow (cols : List MaterializationContract.StoredColumn)
    (args row : List Advanced.Expr) : Result (List Advanced.Expr) := do
  covered (cols.length == row.length) "complete INSERT value list"
  (cols.zip row).mapM fun (col,e) => do
    let some value := cell args e | throw (.outside "INSERT expressions")
    covered (col.type.modifiers.isEmpty) "INSERT column type modifiers"
    if value == .null then
      covered col.nullable "nullable INSERT cell"
      return value
    inputValue value col.type

private def returning (cols : List MaterializationContract.StoredColumn)
    (values : List Advanced.Expr) (items : List Advanced.SelectItem) : Result (List Advanced.Expr) := do
  items.mapM fun item => do
    let .expression (.column none n none) _ := item | throw (.outside "direct RETURNING columns")
    let some idx := cols.findIdx? (·.name == n) | throw (.outside "RETURNING name")
    let some e := values[idx]? | throw (.outside "RETURNING position")
    return e

def explainInsert (s : State) (x : Site) (c : ExecuteInto) (id : Id)
    (args : List Advanced.Expr) (i : WrittenInsert) (out : List OutputColumn) (run : Bool) :
    Result (Option State × Option Placement) := do
  let [ns,n] := i.target.path | throw (.outside "schema-qualified INSERT target")
  let some r := MaterializationContract.lookup s ⟨ns,n⟩ | throw (.outside "INSERT table inventory")
  covered (r.definition.isNone && r.indexes.isEmpty && (s.superuser || s.actor == r.owner) &&
    i.overriding.isNone && i.intoTarget.isNone && i.conflict.isNone && i.target.alias.isNone &&
    (i.columns.isEmpty || (i.columns.map (·.name) == r.columns.map (·.name) &&
      i.columns.all (·.steps.isEmpty)))) "ordinary writable heap and full column order"
  let .values [row] := i.source | throw (.outside "one literal INSERT tuple")
  if !run then return (none,none)
  let inputs ← insertedRow r.columns args row
  let some [cells] := MaterializationContract.resultRows s s.actor {body := .values [inputs]}
    | throw (.outside "exact INSERT row")
  let updated := if c.withData then MaterializationContract.refresh s r (r.rows ++ [cells]) true else s
  if i.returning.isEmpty then return (some updated,none)
  let projected ← returning r.columns inputs i.returning
  let (after,phys) ← storage updated x c id {body := .values [projected]} out
  return (some after,some phys)

inductive Valid (p : Profile) (s : State) (x : Site) (reg : PreparedContract.Registry)
    (c : ExecuteInto) (id : Id) (explained : Bool) : Bool → Option State → Option Placement → Type where
  | skipped (present : MaterializationContract.occupied s id = true) (guarded : c.guarded = true) :
      Valid p s x reg c id explained run (if run then some s else none) none
  | planned (free : MaterializationContract.occupied s id = false) (entry : PreparedContract.named reg c.prepared = [e])
      (exec : PreparedContract.Certificate p (MaterializationContract.catalog s) reg (.execute c.prepared c.args))
      (args : arguments c e = .ok values) (bound : boundDefinition s values e.definition.body = .ok query) :
      Valid p s x reg c id explained false none none
  | created (free : MaterializationContract.occupied s id = false) (entry : PreparedContract.named reg c.prepared = [e])
      (exec : PreparedContract.Certificate p (MaterializationContract.catalog s) reg (.execute c.prepared c.args))
      (shape : exec.output = e.output) (args : arguments c e = .ok values)
      (bound : boundDefinition s values e.definition.body = .ok query)
      (stored : storage s x c id query e.output = .ok (after,physical)) (wellFormed : MaterializationContract.legal after = true) :
      Valid p s x reg c id explained true (some after) (some physical)

  | insert (plan : explained = true) (free : MaterializationContract.occupied s id = false)
      (entry : PreparedContract.named reg c.prepared = [e])
      (write : e.definition.body = .mutation (.insert ins))
      (exec : PreparedContract.Certificate p (MaterializationContract.catalog s) reg (.execute c.prepared c.args))
      (shape : exec.output = e.output) (args : arguments c e = .ok values)
      (effects : explainInsert s x c id values ins e.output run = .ok (after,phys))
      (wellFormed : after.all MaterializationContract.legal = true) :
      Valid p s x reg c id explained run after phys

structure Certificate (p : Profile) (st : Option State) (site : Option Site) (reg : PreparedContract.Registry)
    (c : ExecuteInto) (run : Bool) (explained : Bool := false) where
  before : State
  supplied : st = some before
  context : Site
  provided : site = some context
  coherent : legal context before = true
  id : Id
  resolved : target before context c = .ok id
  after : Option State
  physical : Option Placement
  valid : Valid p before context reg c id explained run after physical

end SQLean.PreparedMaterialization
