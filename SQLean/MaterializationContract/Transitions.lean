import SQLean.IndexContract.Lookup
import SQLean.InitialCatalog.Transfer
import SQLean.InitialCatalog.MaterializationRegistration
import SQLean.InitialCatalog.DescribedTable

/-! Project query destinations to their catalog addresses and physical attributes.
Query transformation precedes destination lookup. The creation namespace can
be explicitly supplied without changing the search path of the source. -/
namespace SQLean.MaterializationContract.Transitions
open Advanced SelectContract InitialCatalog
open Lean (Json toJson)

def profileName := "sqlean-pg16-materialization-transitions-v0.1"

def conditions := [
  "PostgreSQL 16.15, bootstrap superuser sqlean_test, UTF8, C locale, ISO dates, postgres intervals, stock objects and heap defaults. The search path resolves pg_catalog before public. No application objects or session overrides.",
  "The target schema exists with CREATE privilege. Its relation, row type and implicit array names are vacant, including for IF NOT EXISTS. No concurrent DDL, event hooks or resource failures.",
  "A descriptor without a row count gives the registration conditional on successful execution. It does not certify arithmetic, slot access, row contents, side effects, heap order or refresh. EXPLAIN instrumentation is external."]

structure Request where
  schema : Name
  name : Name
  view : Bool
  guarded : Bool
  aliases : List Name
  query : Advanced.Query
  data : Bool
  explained : Bool

private def request? (stmt : Advanced.Statement) : Option Request := do
  let (ddl,explained) ← match stmt with
    | .materialization ddl => pure (ddl,false)
    | .explainCommand opts (.materialization ddl) => do
      guard (decide (ExplainContract.OptionsValid opts) && explainFlag opts .analyze)
      pure (ddl,true)
    | _ => none
  let .create mv guarded ns name aliases q data := ddl | none
  let schema := ns.getD "public"
  guard (TableNamespace.idOK schema && (schema == "public" ||
    (unknownSchema schema && !schema.startsWith "pg_")) && TableNamespace.idOK name &&
    TableNamespace.idOK ("_" ++ name))
  return ⟨schema,name,mv,guarded,aliases,q,data,explained⟩

structure Field where
  name : Name
  sqlType : Name
  typeSchema : Name := "pg_catalog"
  modifier : Int := -1
  collation : Option Name := none
  deriving Lean.ToJson

structure Description where
  fields : List Field
  rows : Option Nat

abbrev Result := Except String Description

private def field? (c : StoredColumn) : Option Field := do
  guard (c.type.modifiers.isEmpty)
  let ty ← match c.type.name with
    | .int => some "int4" | .smallInt => some "int2" | .bigInt => some "int8"
    | .bool => some "bool" | .text => some "text"
    | _ => none
  return {name := c.name, sqlType := ty, collation := c.collation.map CollationId.label}

private def physical? (r : Request) (after : State) (p : PreparedMaterialization.Placement) :
    Option Description := do
  let [store] := after.stores | none
  guard (legal after && store.id.schema == r.schema && store.id.name == r.name &&
    store.owner == "sqlean_test" && store.definition.isSome == r.view &&
    store.populated == (!r.view || r.data) && (r.data || store.rows.isEmpty) &&
    p.schema == r.schema && p.name == r.name && p.persistence == "p" &&
    p.accessMethod == "heap" && p.tablespace == 0 && p.options.isEmpty && p.onCommit.isNone)
  return ⟨← store.columns.mapM field?, if store.populated then some store.rows.length else none⟩

/-- A separately named creation namespace is usable and writable, but does
not enter the source search path. Only the destination and its two types
need to be closed. -/
def inventory (r : Request) : State :=
  let ns := (schemas ++ ["pg_temp_3",r.schema]).eraseDups
  ⟨"sqlean_test",true,["sqlean_test"],ns,ns,ns,some "public",
    ["pg_catalog","public"],[r.name],[],[],[]⟩

private def defaults : PreparedMaterialization.Site :=
  ⟨"postgres",[],none,true,1663,1663,1663,[⟨"pg_default",1663,true⟩],[("heap",true)],"heap",none⟩

/-- Restrict an executing EXPLAIN to the two-argument integer ProjectSet.
In particular, WITH NO DATA still plans the SELECT, so a potentially
failing constant expression cannot be silently discarded here. -/
private def simpleSeries (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let [.expression (.call p [.literal (.int a),.literal (.int b)]) _] := s.items | return false
  return q == {body := .select {items := s.items}} && SetReturningContract.series p &&
    a ≤ 2147483647 && b ≤ 2147483647

private def qualified? (r : Request) : Option Description := do
  let c : QueryInto :=
    ⟨⟨⟨r.name,some r.schema,none⟩,.permanent,r.guarded,r.aliases,none,[],false,none,none⟩,
      r.view,r.query,r.data,none⟩
  let s := inventory r
  if simpleSeries r.query then
    let .ok (after,p) ← Transfer.Series.evaluate c s | none
    return ← physical? r after p
  guard (!r.explained)
  let .values rows := r.query.body | none
  guard (r.query == {body := .values rows} &&
    rows.all fun row => row.all fun | .literal (.int n) => n ≤ 2147483647 | _ => false)
  let cert ← (QueryMaterialization.check .basicV37 (some s) (some defaults) c .create).toOption
  physical? r (← cert.after) (← cert.physical)

/-- A domain's base modifier travels on the wire. Its stored attribute
retains the domain identity and has no separate type modifier. -/
private def described? (s : DescribedTable.Source) : Option Description := do
  if let some attributes := s.attributes then
    let fields : List Field := attributes.map fun c =>
      ⟨c.label,c.typeName,c.typeSchema,if c.typeSchema == "information_schema" then -1 else c.baseModifier,
        c.typeCollation⟩
    return ⟨fields,none⟩
  let fields ← s.columns.mapM fun (n,t) => do
    match t with
    | "text" => some (Field.mk n "text" "pg_catalog" (-1) (some "default"))
    | "boolean" => some (Field.mk n "bool" "pg_catalog" (-1) none)
    | _ => none
  return ⟨fields,none⟩

private def derive? (stmt : Advanced.Statement) (r : Request) : Option Result := do
  if let some cert := QueryChild.refute? stmt then
    guard (cert.error matches .noRoutine _ | .noType _)
    return .error cert.error.code
  if r.schema != "public" then return .ok (← qualified? r)
  if let some cert := Transfer.decide? stmt then
    match cert.result with
    | .error d =>
      guard (d.code.startsWith "postgresql.")
      return .error (d.code.drop 11).toString
    | .ok (after,p) => return .ok (← physical? r after p)
  if let some cert := MaterializationRegistration.check stmt then
    let reg := cert.registration
    guard (reg.schema == r.schema && reg.name == r.name && reg.kind == (if r.view then "m" else "r"))
    let fields : List Field := reg.columns.map fun c =>
      {name := c.name, sqlType := c.sqlType, collation := c.collation}
    return .ok ⟨fields,none⟩
  let cert ← DescribedTable.check stmt
  return .ok (← described? cert.val)

def WellShaped (r : Request) (d : Description) : Prop :=
  let names := d.fields.map Field.name
  names.Nodup ∧ names.length ≤ 1600 ∧ names.take r.aliases.length = r.aliases ∧
    names.all (fun n => TableNamespace.idOK n && DDLContract.userColumn n) = true

structure Report (source : String) (stmt : Advanced.Statement) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  request : Request
  extracted : request? stmt = some request
  result : Result
  checked : derive? stmt request = some result
  shape : ∀ d, result = .ok d → WellShaped request d

def check? (source : String) (stmt : Advanced.Statement) : Option (Report source stmt) := do
  if h : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match req : request? stmt with
      | some r =>
        match decided : derive? stmt r with
        | some (.error code) =>
          return ⟨h,empty,r,req,_,decided,by intro _ e; contradiction⟩
        | some (.ok d) =>
          if valid : (d.fields.map Field.name).Nodup ∧ d.fields.length ≤ 1600 ∧
              (d.fields.map Field.name).take r.aliases.length = r.aliases ∧
              (d.fields.map Field.name).all (fun n => TableNamespace.idOK n && DDLContract.userColumn n) = true then
            return ⟨h,empty,r,req,_,decided,by
              intro desc he
              cases he
              simpa [WellShaped] using valid⟩
          none
        | none => none
      | none => none
    | _ => none
  else none

theorem Report.excludes (bad good : Report source stmt)
    (refused : bad.result = .error code) (created : good.result = .ok desc) : False := by
  have same := Option.some.inj (good.extracted.symm.trans bad.extracted)
  have eq := good.checked
  rw [same, bad.checked, refused, created] at eq
  cases eq

abbrev Address := Name × Name

def Request.target (r : Request) : Address := (r.schema,r.name)
def Request.arrayType (r : Request) : Address := (r.schema,"_" ++ r.name)

structure Inventory where
  relations : List Address
  types : List Address

def Report.extend (c : Report source stmt) (before : Inventory) : Inventory :=
  match c.result with
  | .error _ => before
  | .ok _ => ⟨before.relations ++ [c.request.target],
      before.types ++ [c.request.target,c.request.arrayType]⟩

theorem Report.insert (c : Report source stmt) (before : Inventory) (ok : c.result = .ok d) :
    c.request.target ∈ (c.extend before).relations ∧ c.request.target ∈ (c.extend before).types ∧
    c.request.arrayType ∈ (c.extend before).types := by
  simp [Report.extend,ok]

theorem Report.frame (c : Report source stmt) (before : Inventory) (k : Address)
    (target : k ≠ c.request.target) (array : k ≠ c.request.arrayType) :
    (k ∈ (c.extend before).relations ↔ k ∈ before.relations) ∧
    (k ∈ (c.extend before).types ↔ k ∈ before.types) := by
  unfold Report.extend
  cases c.result <;> simp [target,array]

def Inventory.unique (s : Inventory) : Prop := s.relations.Nodup ∧ s.types.Nodup

def Inventory.vacant (s : Inventory) (r : Request) : Prop :=
  r.target ∉ s.relations ∧ r.target ∉ s.types ∧ r.arrayType ∉ s.types

private theorem distinct (r : Request) : r.target ≠ r.arrayType := by
  intro h
  have len : r.name.length = ("_" ++ r.name).length := congrArg (fun k => k.2.length) h
  rw [String.length_append, show "_".length = 1 by rfl] at len
  omega

/-- The vacancy premise is both sufficient and necessary. In particular,
a free relation address alone cannot guarantee a collision-free addition. -/
theorem Report.unique_iff (c : Report source stmt) (before : Inventory)
    (prior : before.unique) (ok : c.result = .ok d) :
    (c.extend before).unique ↔ before.vacant c.request := by
  obtain ⟨rels,types⟩ := prior
  simp [Inventory.unique,Inventory.vacant,Report.extend,ok,List.nodup_append,
    rels,types,distinct]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun h => a _ _ h rfl,fun h => (b _ _ h).1 rfl,fun h => (b _ _ h).2 rfl⟩
  · rintro ⟨a,b,t⟩
    exact ⟨fun _ _ h e => a (e ▸ h),fun _ _ h => ⟨fun e => b (e ▸ h),fun e => t (e ▸ h)⟩⟩

theorem Report.rollback (c : Report source stmt) (before : Inventory)
    (refused : c.result = .error code) : c.extend before = before := by
  simp [Report.extend,refused]

def Report.issue (c : Report source stmt) : Option String :=
  match c.result with | .error code => some code | .ok _ => none

def Report.json (c : Report source stmt) : Json :=
  let r := c.request
  let created := c.extend ⟨[],[]⟩
  let registration := match c.result with
    | .error _ => Json.null
    | .ok d => Json.mkObj [
      ("schema",toJson r.schema),("name",toJson r.name),("kind",toJson (if r.view then "m" else "r")),
      ("owner",toJson "sqlean_test"),("persistence",toJson "p"),("populated",toJson (!r.view || r.data)),
      ("tablespace",toJson 0),("accessMethod",toJson "heap"),("arrayType",toJson r.arrayType.2),
      ("columns",toJson d.fields)]
  Json.mkObj [("kind",toJson "query-destination"),("schema",toJson r.schema),("name",toJson r.name),
    ("ifNotExists",toJson r.guarded),("withData",toJson r.data),("explainAnalyze",toJson r.explained),
    ("registration",registration),("rowCount",toJson (c.result.toOption.bind (·.rows))),
    ("relationsAdded",toJson created.relations),("typesAdded",toJson created.types)]

end SQLean.MaterializationContract.Transitions
