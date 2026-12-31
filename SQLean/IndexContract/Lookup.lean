import SQLean.IndexContract.Json
import SQLean.IndexContract.Checker
import SQLean.StoredItemJson

/-! Ordered name checks for CREATE INDEX on plain columns. A concurrent
admission checks the same column definition as a standalone build. It does
not advance the catalog through the concurrent execution phases. -/
namespace SQLean.IndexContract.Lookup
open Advanced SelectContract
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def selfConflict (cmd : CreateIndex) : Bool :=
  !cmd.ifNotExists && cmd.name == some cmd.table

private theorem contained {n : ObjectName} {xs : List ObjectName} (member : n ∈ xs) :
    xs.contains n = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.contains_cons]
    rcases List.mem_cons.mp member with eq | tail
    · subst x
      have same : (n == n) = true := by
        obtain ⟨ns,n⟩ := n
        change (ns == ns && n == n) = true
        simp
      simp [same]
    · simp [ih tail]

private theorem occupied {p ts st c t e}
    (definition : DefinitionValid p ts st c t e) (named : c.name = some c.table) :
    (objectNames ts st).contains (object t e.name) = true := by
  have member : t ∈ ts.filter (matchesTarget c) := by simp [definition.target]
  obtain ⟨declared,correct⟩ := List.mem_filter.mp member
  have tableName : t.name = c.table := by
    simp [matchesTarget] at correct
    exact correct.1
  have allocated := definition.name
  simp [indexName,named] at allocated
  apply contained
  unfold objectNames
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨t,declared,?_⟩
  simp [tableName,allocated]

/-- A table reserves its own pg_class name. IF NOT EXISTS can skip
that collision only after the definition itself has been checked. -/
theorem noCertificate {cmd} (blocked : selfConflict cmd = true) (p ts st) :
    ¬ Nonempty (Certificate p ts st cmd) := by
  simp [selfConflict] at blocked
  rintro ⟨⟨_,_,_,_,_,_,_,_,_,_,valid⟩⟩
  cases valid with
  | create definition fresh =>
    have h := occupied definition blocked.2
    rw [fresh] at h
    contradiction
  | skip _ conditional => simp [conditional] at blocked

/-- Optional named classes whose operator and support-function families are
the stock int4 comparison or hash semantics. A method name alone never
authorizes the class. -/
structure IntClass where
  schema : String
  name : String
  method : String
  handler : String
  visible : Bool
  isDefault : Bool
  deriving Lean.FromJson, Lean.ToJson, Repr, DecidableEq

def IntClass.legal (a : IntClass) (methods : List String) : Bool :=
  DDLContract.exactName a.name && DDLContract.exactName a.schema && methods.contains a.method &&
    if a.method == "btree" then a.handler == "bthandler" && !a.isDefault && a.name != "int4_ops"
    else a.handler == "hashhandler" && !["brin","gist","gin","spgist"].contains a.method

private def selects (names : StoredTransform.Names) (method : String)
    (key : IndexColumn) (a : IntClass) : Bool :=
  a.method == method && names.usableSchemas.contains a.schema &&
    (method != "btree" || names.btreeClasses.contains (a.schema,a.name)) &&
    match key.opclass with
    | none => a.isDefault
    | some [n] => a.visible && n == a.name
    | some [ns,n] => ns == a.schema && n == a.name
    | _ => false

structure Facts where
  methods : List String
  ordinaryPermanent : Bool
  authorized : Bool
  allowConcurrent : Bool
  intClasses : List IntClass
  deriving Lean.FromJson, Lean.ToJson, Repr

def decode (source : String) : Except String (Option Facts) := do
  let some j := (← (← Json.parse source).getObj?).get? "indexLookup" | return none
  let f : Facts ← Lean.fromJson? j
  unless toJson f == j do throw "Unexpected indexLookup fields"
  return some f

def legal (facts : Facts) : Bool :=
  facts.methods.Nodup && facts.methods.all DDLContract.exactName &&
    ["btree","hash","brin","gin","gist","spgist"].all facts.methods.contains &&
    facts.intClasses.all (·.legal facts.methods) &&
    (facts.intClasses.map fun a => (a.method,a.schema,a.name)).Nodup &&
    ((facts.intClasses.filter (·.isDefault)).map (·.method)).Nodup &&
    ((facts.intClasses.filter (·.visible)).map fun a => (a.method,a.name)).Nodup

/-- Physical hash definitions use stock class identities. An unqualified
name can resolve to an explicitly supplied integer class in another
namespace. A qualified pg_catalog reference bypasses that shadow. -/
def stockHashClasses (facts : Facts) (cmd : CreateIndexDefinition) : Bool :=
  cmd.method != some "hash" || cmd.keys.all fun k =>
    facts.intClasses.all fun a =>
      let stock := a.schema == "pg_catalog" && a.name == "int4_ops"
      a.method != "hash" || match k.opclass with
        | none => !a.isDefault || stock
        | some [n] => n != a.name || a.visible == stock
        | some [ns,n] => ns != a.schema || n != a.name || stock
        | _ => true

def permitted (facts : Facts) (c : CreateIndex) (transactionSupplied : Bool) : Bool :=
  facts.ordinaryPermanent && facts.authorized &&
    (!c.concurrently || (facts.allowConcurrent && !transactionSupplied))

private def coherent (tabs : Catalog) (st : State) (names : StoredTransform.Names) (facts : Facts) : Bool :=
  (objectNames tabs st).all (fun n => names.namespaces.contains n.schema &&
    !(names.missing StoredTransform.Names.relations n.name)) &&
  facts.intClasses.all (fun a => names.namespaces.contains a.schema &&
    (a.method != "btree" || names.btreeClasses.contains (a.schema,a.name)))

private def sql (code : String) := invalid ("postgresql." ++ code) "PostgreSQL rejected the index definition"
private def gap (msg : String) := unsupported "index_lookup" msg
private def inconsistent (msg : String) := invalid "environment.indexLookup" msg

/-- Collation lookup is before typcollation and opclass validation. A
spelling in the closed database projection alone is not a resolved OID. -/
private def collation (p : Profile) (s : StoredTransform.Names) (path : List String)
    (base : ScalarType) : Except Failure Unit := do
  let name ← match path with
    | [name] => pure name
    | [ns,name] => do
      if ns == "pg_temp" then throw (gap "Temporary collation namespace")
      unless s.namespaces.contains ns do throw (sql "3F000")
      unless s.usableSchemas.contains ns do throw (gap "Inaccessible collation namespace")
      pure name
    | _ => throw (gap "Qualified collation namespace")
  let known := (p.collations.lookup path).isSome
  if s.missing StoredTransform.Names.collations name then
    if known then throw (inconsistent "Collation inventory disagrees with the supplied profile")
    throw (sql "42704")
  unless known do throw (gap "A visible collation descriptor is required")
  unless base.collatable do throw (sql "42804")

private def inspect (p : Profile) (tabs : Catalog) (s : StoredTransform.Names) (facts : Facts)
    (c : CreateIndex) : Except Failure Unit := do
  if c.schema.any (fun ns => !s.usableSchemas.contains ns) then throw (gap "Qualified table namespace")
  let table ← match tabs.filter (matchesTarget c) with
    | [t] => pure t
    | [] =>
      if s.missing StoredTransform.Names.relations c.table then throw (sql "42P01")
      throw (gap "A relation with this spelling still needs namespace and kind lookup")
    | _ => throw (gap "Ambiguous table inventory")
  if c.keys.isEmpty then throw (sql "42P17")
  if c.keys.length + c.includes.length > 32 then throw (sql "54011")
  let method := c.method.getD "btree"
  if method == "rtree" then throw (gap "Legacy access-method compatibility")
  unless facts.methods.contains method do throw (sql "42704")
  unless method == "btree" do throw (gap "Additional access-method rules are required")
  for k in c.keys do
    let some col := table.columns.find? (·.name == k.name) |
      if StoredTransform.userField k.name then throw (sql "42703") else throw (gap "System attribute key")
    let some base := concreteType col.type | throw (gap "Unknown column type")
    if let some path := k.collation then collation p s path base
    if let some code := k.opclass.bind s.classFailure then
      if (resolveKey p table k).isSome then throw (inconsistent "B-tree class inventory disagrees with the profile")
      throw (sql code)
    if k.opclass.isNone && base == .json then throw (sql "42704")
    unless (resolveKey p table k).isSome do throw (gap "Operator-class resolution requires more evidence")
  for n in c.includes do
    unless table.columns.any (·.name == n) do
      if StoredTransform.userField n then throw (sql "42703") else throw (gap "System attribute in INCLUDE")

/-- The named class branch admits just one int4 column, with no ordering,
collation, uniqueness or INCLUDE options. Its descriptor uses the caller's
method and class. Only column binding and name allocation are shared with
the ordinary B-tree transition. -/
def binding (tabs : Catalog) (names : StoredTransform.Names) (facts : Facts)
    (cmd : CreateIndex) : Option IntClass := do
  guard (!cmd.concurrently && !cmd.unique && cmd.nullsNotDistinct.isNone && cmd.includes.isEmpty)
  let [key] := cmd.keys | none
  guard (key.descending.isNone && key.nullsFirst.isNone && key.collation.isNone)
  let [t] := tabs.filter (matchesTarget cmd) | none
  let col ← t.columns.find? (·.name == key.name)
  guard (concreteType col.type == some .int32)
  let [a] := facts.intClasses.filter (selects names (cmd.method.getD "btree") key) | none
  return a

def columnRequest (cmd : CreateIndex) (resolved : Option IntClass) : CreateIndex :=
  {cmd with concurrently := false
            method := if resolved.isSome then none else cmd.method
            keys := if resolved.isSome then cmd.keys.map fun k => {k with opclass := none} else cmd.keys}

structure Admission (p : Profile) (tabs : Catalog) (st : State) (names : StoredTransform.Names)
    (facts : Facts) (transactionSupplied : Bool) (cmd : CreateIndex) where
  inventory : legal facts = true ∧ names.legal tabs = true ∧ coherent tabs st names facts = true
  permission : permitted facts cmd transactionSupplied = true
  resolved : Option IntClass
  selected : binding tabs names facts cmd = resolved
  checked : inspect p tabs names facts (columnRequest cmd resolved) = .ok ()
  definition : Certificate p tabs (some st) (columnRequest cmd resolved)

def Admission.requested {p tabs st names facts tx cmd} (a : Admission p tabs st names facts tx cmd) : Entry :=
  let e := a.definition.requested
  match a.resolved with
  | none => e
  | some cls => {e with method := cls.method, keys := e.keys.map fun k => {k with opclass := cls.name}}

theorem noAdmission {cmd} (blocked : selfConflict cmd = true) (p ts st names facts tx) :
    ¬ Nonempty (Admission p ts st names facts tx cmd) := by
  rintro ⟨a⟩
  exact noCertificate (cmd := columnRequest cmd a.resolved) blocked p ts (some st) ⟨a.definition⟩

def check (p : Profile) (tabs : Catalog) (st : State) (names : StoredTransform.Names)
    (facts : Facts) (transactionSupplied : Bool) (cmd : CreateIndex) (fuel : Nat) :
    Except Failure (Admission p tabs st names facts transactionSupplied cmd) := do
  if fuel == 0 then throw exhausted
  if wf : legal facts = true ∧ names.legal tabs = true ∧ coherent tabs st names facts = true then
    if authorized : permitted facts cmd transactionSupplied = true then
      unless IndexContract.inventory p tabs st do throw (gap "Complete standalone index inventory")
      let _ ← checkEnvironment p tabs []
      let cls := binding tabs names facts cmd
      let req := columnRequest cmd cls
      match checked : inspect p tabs names facts req with
      | .error e => throw e
      | .ok _ =>
        match IndexContract.check p tabs (some st) req fuel with
        | .ok cert => return ⟨wf,authorized,cls,rfl,checked,cert⟩
        | .error (.invalid d) =>
          if d.code == "index_duplicate" then throw (sql "42P07")
          throw (.invalid d)
        | .error e => throw e
    else throw (gap "Ordinary permanent table authority and concurrent-build admission are required")
  else throw (inconsistent "Malformed access method or stored name inventory")

/-- Record a new relation only when the finite projection covers its name. -/
def successorName (names : StoredTransform.Names) (created : Bool) (name : String) (catalog : Json) : Json :=
  if created && names.missing StoredTransform.Names.relations name then
    catalog.setObjVal! "storedNames" (toJson {names with relations := names.relations ++ [name]})
  else catalog

def successor (names : StoredTransform.Names) (created : Bool) (index : Entry) (catalog : Json) : Json :=
  successorName names created index.name catalog

def conditions := [
  "Complete ordinary permanent tables, relation names, standalone indexes, index access methods and visible collations. The actor owns the target and can create an index. Stock B-tree operator classes are unshadowed.",
  "Named int4 classes use the stated PostgreSQL handler, operators and support functions for integer comparison or hashing. Their definition admission yields no catalog successor.",
  "Concurrent admission assumes a top-level command with no conflicting build. It does not certify execution, uniqueness of existing rows, lock acquisition or a concurrent catalog successor."]

private def key (k : IndexColumn) : Json :=
  Json.mkObj [("name",toJson k.name),("collation",toJson k.collation),("opclass",toJson k.opclass),
    ("descending",toJson k.descending),("nullsFirst",toJson k.nullsFirst)]

def report (cmd : CreateIndex) : Json :=
  Json.mkObj [("kind","column-index-prerequisites"),("table",toJson cmd.table),("schema",toJson cmd.schema),
    ("name",toJson cmd.name),("unique",toJson cmd.unique),("ifNotExists",toJson cmd.ifNotExists),
    ("only",toJson cmd.only),("concurrently",toJson cmd.concurrently),("method",toJson (cmd.method.getD "btree")),
    ("nullsNotDistinct",toJson cmd.nullsNotDistinct),("keys",toJson (cmd.keys.map key)),
    ("includes",toJson cmd.includes),("obstruction",toJson (if selfConflict cmd then some "table_name" else none)),
    ("obligations",toJson (["indexState","storedNames","indexLookup","column-and-opclass-binding",
      if cmd.ifNotExists then "skip-only-after-binding" else "fresh-relation-name"] ++
      (if cmd.concurrently then ["top-level-concurrent-admission"] else []))),
    ("conditions",toJson conditions)]

end SQLean.IndexContract.Lookup
