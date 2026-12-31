import SQLean.SuppliedCall
import SQLean.VisibleScalar.Additional
import SQLean.VisibleScalar.Candidates
import SQLean.CallContract.Signature
import SQLean.SchemaJson
import SQLean.InitialCatalog.FunctionInventory

/-! Exact positional binding in the supplied application registry and the
stock PostgreSQL catalog. Rank by path and then by whether the declaration
needs variadic expansion. A defaulted suffix may be omitted. Distinct
declarations can thus have the same effective input vector. -/
namespace SQLean.VisibleScalar
open Advanced SelectContract
open Lean (Json)

def profileName := "sqlean-pg16-visible-scalar-v0.1"

inductive Kind where
  | function | procedure | window
  deriving BEq, Repr, DecidableEq

structure Entry where
  schema : String
  name : String
  inputs : List ScalarType
  kind : Kind
  result : Option ScalarType
  stockOid : Option Nat := none
  variadic : Option ScalarType := none
  defaults : Nat := 0
  deriving BEq, Repr, DecidableEq

/-- A table type has its own identity, independent of its attributes
and of the alias used to refer to the row. Only the first argument
can be composite in this fragment. The other arguments may have
defaults, including a final variadic array. -/
structure RowEntry where
  schema : String
  name : String
  row : RelationIdentity
  array : Bool
  suffix : List ScalarType
  variadic : Bool
  defaults : Nat
  kind : Kind
  result : Option ScalarType
  deriving BEq, Repr, DecidableEq

def RowEntry.expands (r : RowEntry) : Bool :=
  r.variadic && r.suffix.isEmpty

def RowEntry.unary (r : RowEntry) : Bool :=
  r.suffix.length ≤ r.defaults && r.array == r.expands

/-- A declaration with a pseudo-type or a system type that is outside
the ordinary scalar judgment. Preserve the installed pg_proc input OIDs.
Only the system-column checker may consume such a registry. -/
structure SystemEntry where
  schema : String
  name : String
  inputs : List Nat
  kind : Kind
  output : Nat
  variadic : Option Nat
  defaults : Nat
  deriving BEq, Repr, DecidableEq

structure Snapshot where
  path : List String
  declaredEntries : List Entry
  declaredRows : List RowEntry := []
  stockRecord : Bool := true
  tables : Advanced.Catalog := []
  extended : List SystemEntry := []

/-- Qualification can select a schema outside the effective path. Keep
the complete scalar and composite registries and filter both at lookup. -/
def Snapshot.entries (s : Snapshot) := s.declaredEntries.filter (fun r => s.path.contains r.schema)

def Snapshot.names (s : Snapshot) := s.entries.map Entry.name

/-- Keep the full registry for schema-qualified calls. Bare calls and
field notation see only row declarations on the effective path. -/
def Snapshot.rows (s : Snapshot) := s.declaredRows.filter (fun r => s.path.contains r.schema)

def Snapshot.allNames (s : Snapshot) :=
  s.names ++ s.rows.map RowEntry.name ++
    (s.extended.filter (fun r => s.path.contains r.schema)).map SystemEntry.name

/-- In this closed type namespace, OID denotes pg_catalog.oid. Keep
explicitly qualified application types and type modifiers untouched. -/
private def stockName : Advanced.TypeName → Advanced.TypeName
  | .named none "oid" => .named (some "pg_catalog") "oid"
  | .named none "xid" => .named (some "pg_catalog") "xid"
  | .array t => .array (stockName t)
  | t => t

def stockType (t : Advanced.DataType) : Advanced.DataType :=
  {t with name := stockName t.name}

/-- Installation resolves argument types before storing them. Typmods
are absent from the identity, including from the function result type. -/
private def storedType (t : Advanced.DataType) : Option ScalarType := do
  guard (decide (DataTypeWellFormed t))
  return (← RoutineContract.routineType (stockType t)).unmodified

private def rowInput (catalog : Catalog) (t : Advanced.DataType) :
    Option (RelationIdentity × Bool) := do
  guard (t.modifiers.isEmpty && (storedType t).isNone)
  let (ty,arr) := match t.name with
    | .array elem => (elem,true)
    | other => (other,false)
  let .named (some ns) name := ty | none
  guard (TableNamespace.idOK ns && TableNamespace.idOK name &&
    !ns.startsWith "pg_" && ns != "information_schema")
  let [table] := catalog.filter (·.matchesReference name (some ns)) | none
  return (table.identity,arr)

/-- Invert the stock scalar inventory only for representable pg_proc
identities. An input array retains its own OID until variadic expansion. -/
def systemScalarOid? : ScalarType → Option Nat
  | .array (.catalogAtom .tid) => some 1010
  | .array (.catalogAtom .xid) => some 1011
  | .catalogAtom .regproc => some 24
  | .catalogAtom .regprocedure => some 2202
  | .catalogAtom .regoper => some 2203
  | .catalogAtom .regoperator => some 2204
  | .catalogAtom .regnamespace => some 4089
  | .catalogAtom .regrole => some 4096
  | .catalogAtom .regcollation => some 4191
  | t => [16,17,18,19,20,21,23,25,26,27,28,114,142,600,601,602,603,604,628,700,701,718,869,
          1005,1007,1009,1016,1021,1022,1028,1042,1043,1082,1083,1114,1184,1186,1266,1560,
          1562,1700,2205,2206,2249,2278,2950,3220,3614,3615,3734,3769,3802,3904,3906,3908,
          3910,3912,3926,4072,5069].find? fun n =>
           decide (InitialCatalog.FunctionInventory.scalar n = some t.unmodified)

private def systemName? : Name → Option Nat
  | "cid" => some 29
  | "tid" => some 27
  | "xid" => some 28
  | "oid" => some 26
  | "regproc" => some 24
  | "regprocedure" => some 2202
  | "regoper" => some 2203
  | "regoperator" => some 2204
  | "regclass" => some 2205
  | "regtype" => some 2206
  | "regconfig" => some 3734
  | "regdictionary" => some 3769
  | "regnamespace" => some 4089
  | "regrole" => some 4096
  | "regcollation" => some 4191
  | "anyarray" => some 2277
  | "anyelement" => some 2283
  | "anynonarray" => some 2776
  | "anycompatible" => some 5077
  | "anycompatiblearray" => some 5078
  | "anycompatiblenonarray" => some 5079
  | _ => none

private def systemType? (t : Advanced.DataType) : Option Nat := do
  if let some ty := storedType t then
    if let some oid := systemScalarOid? ty then return oid
  guard t.modifiers.isEmpty
  let (n,arr) := match t.name with
    | .array el => (el,true)
    | other => (other,false)
  let .named ns label := n | none
  guard (ns.all (· == "pg_catalog"))
  let oid ← systemName? label
  if !arr then return oid
  match oid with
  | 26 => some 1028
  | 27 => some 1010
  | 28 => some 1011
  | 29 => some 1012
  | 2205 => some 2210
  | 2206 => some 2211
  | _ => none

private def systemVariadic? : Nat → Option Nat
  | 1010 => some 27
  | 1011 => some 28
  | 1012 => some 29
  | 1028 => some 26
  | 2210 => some 2205
  | 2211 => some 2206
  | 2277 => some 2283
  | 5078 => some 5077
  | _ => none

private def ordinaryDefinition (catalog : Catalog) (schema name : String) (args : List RoutineArgument)
    (result : RoutineResult) (window hasVariadic : Bool) (positions : List Nat) :
    Option (Sum Entry RowEntry) := do
  let (kind,output) ← match result with
    | .scalar t => do pure (if window then Kind.window else Kind.function, some (← storedType t))
    | .procedure => do guard (!window); pure (Kind.procedure, none)
    | _ => none
  if let some inputs := args.mapM (fun a => storedType a.type) then
    let variadic ← if hasVariadic then do
        let some (.array element) := inputs.getLast? | none
        pure (some element)
      else pure none
    return .inl {schema, name, inputs, kind, result := output, variadic, defaults := positions.length}
  let first :: rest := args | none
  let (row,arr) ← rowInput catalog first.type
  let suffix ← rest.mapM (fun a => storedType a.type)
  if hasVariadic then
    guard (if rest.isEmpty then arr else suffix.getLast?.any ScalarType.isArray)
  return .inr ⟨schema,name,row,arr,suffix,hasVariadic,positions.length,kind,output⟩

private abbrev Installed := Sum (Sum Entry RowEntry) SystemEntry

private def definition (catalog : Catalog) (ns : Option String) (name : String) (args : List RoutineArgument)
    (result : RoutineResult) (window : Bool) (defaults : List (Nat × Advanced.Expr)) :
    Option Installed := do
  let some schema := ns | none
  guard (schema != "pg_catalog" && TableNamespace.idOK schema && TableNamespace.idOK name &&
    args.length ≤ 100 && args.all RoutineContract.inputOnly)
  let positions := defaults.map Prod.fst
  let omitted := (List.range args.length).drop (args.length - positions.length)
  guard (positions.length ≤ args.length && positions.Nodup && omitted.all positions.contains)
  let hasVariadic := args.any (·.mode == .variadic)
  guard ((args.dropWhile (·.mode != .variadic)).length ≤ 1)
  if let some entry := ordinaryDefinition catalog schema name args result window hasVariadic positions then
    return .inl entry
  let inputs ← args.mapM (fun a => systemType? a.type)
  let (kind,output) ← match result with
    | .scalar t => do pure (if window then Kind.window else Kind.function, ← systemType? t)
    | .procedure => do guard (!window); pure (Kind.procedure,2278)
    | _ => none
  let variadic ← if hasVariadic then do pure (some (← systemVariadic? (← inputs.getLast?))) else pure none
  return .inr ⟨schema,name,inputs,kind,output,variadic,positions.length⟩

/-- The registry supplies already installed declarations. The type identity
uses the declared array OID even when a call later expands the final slot.
Default expressions and function bodies do not run during lookup. -/
private def installed (catalog : Catalog) (sql : String) : Option Installed := do
  match ← (Advanced.parse sql).toOption with
  | .routine r =>
    guard r.typeColumns.isEmpty
    let resolved ← (RoutineContract.resolveSignature [] r).toOption
    definition catalog r.schema r.name resolved.arguments resolved.result false r.defaults
  | .routineDeclaration r | .quotedRoutine r _ =>
    guard (r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
    definition catalog r.schema r.name r.arguments r.result r.isWindow r.defaults
  | _ => none

/-- The effective routine path already excludes temporary namespaces.
PostgreSQL prepends pg_catalog only if it was not explicitly positioned. -/
def effectivePath (path : List String) :=
  if path.contains "pg_catalog" then path else "pg_catalog" :: path

def decodeIncludingSystem (src : String) : Option Snapshot := do
  let doc ← (Json.parse src).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all fun (k,_) => ["tables","routineRegistry"].contains k)
  let state ← (doc.getObjVal? "routineRegistry").toOption
  let raw ← state.getObj?.toOption
  guard (raw.toList.all fun (k,_) => ["searchPath","definitions"].contains k)
  let path ← (state.getObjValAs? (List String) "searchPath").toOption
  guard (path.all (fun s => TableNamespace.idOK s && s != "$user" && s != "pg_temp" &&
    !s.startsWith "pg_temp_") && path.Nodup)
  let definitions ← (state.getObjValAs? (List String) "definitions").toOption
  let catalog ← (Advanced.decodeCatalogJson src).toOption
  let all ← definitions.mapM (installed catalog)
  let entries := all.filterMap (fun | .inl (.inl e) => some e | _ => none)
  let rows := all.filterMap (fun | .inl (.inr e) => some e | _ => none)
  let extended := all.filterMap (fun | .inr e => some e | _ => none)
  if !extended.isEmpty then
    let keys ← entries.mapM fun e => do pure (e.schema,e.name,← e.inputs.mapM systemScalarOid?)
    guard (decide (keys ++ extended.map (fun r => (r.schema,r.name,r.inputs))).Nodup)
  guard (decide (entries.map (fun r => (r.schema,r.name,r.inputs))).Nodup)
  guard (decide (rows.map (fun (r : RowEntry) => (r.schema,r.name,r.row,r.array,r.suffix))).Nodup)
  let search := effectivePath path
  -- The implicit type lookup in record(row) also uses the path. A
  -- relation creates a same-named composite type in its own schema.
  let earlier := search.takeWhile (· != "pg_catalog")
  let shadow := catalog.any (fun t => t.name == "record" && t.schema.any earlier.contains)
  return ⟨search,entries,rows,!shadow,catalog,extended⟩

/-- Never omit a competing pseudo-type when using ordinary scalar rules. -/
def decode (src : String) : Option Snapshot := do
  let s ← decodeIncludingSystem src
  guard s.extended.isEmpty
  return s

/-- Concrete declarations include stock-only OIDs such as the first
argument of pg_get_viewdef(oid,int4). Polymorphic competitors are
accounted for separately when an exact match is absent. -/
def concreteStock? (n : String) (arity : Nat) : Option (List Entry) := do
  if let some rows := additionalStock n then
    return rows.map fun row =>
      ⟨"pg_catalog",n,row.inputs,.function,some row.output,some row.oid,row.variadic,row.defaults⟩
  guard (hasStockName n)
  let rows := (identityRows n).filter (fun f => f.inputs.length == arity) ++ widerRows n arity
  return rows.map fun row =>
    {schema := "pg_catalog", name := n, inputs := row.inputs, kind := .function,
      result := some row.output, stockOid := some row.oid}

def stockEntries (n : String) (args : List ScalarType) : Option (List Entry) := do
  guard (args.length ≤ 100 && args.all (fun t => rankingInput t || additionalInput t))
  concreteStock? n args.length

/-- The explicit VARIADIC marker disables expansion even when the selected
routine is fixed. An omitted defaulted array is not an expanded argument. -/
def Entry.expanded (r : Entry) (marked : Bool) (arity : Nat) : Nat :=
  if !marked && r.variadic.isSome && r.inputs.length ≤ arity
  then arity - r.inputs.length + 1 else 0

def Entry.effective (r : Entry) (marked : Bool) (arity : Nat) : Option (List ScalarType) := do
  let count := r.expanded marked arity
  if count > 0 then
    let some element := r.variadic | none
    return r.inputs.dropLast ++ List.replicate count element
  guard (arity ≤ r.inputs.length && r.inputs.length - arity ≤ r.defaults)
  return r.inputs.take arity

theorem Entry.marked_no_expansion (r : Entry) (arity : Nat) : r.expanded true arity = 0 := by
  simp [expanded]

theorem Entry.fixed_identity (r : Entry) (fixed : r.variadic = none) (marked : Bool) :
    r.effective marked r.inputs.length = some r.inputs := by
  simp [effective, expanded, fixed, guard]

def exact (n : String) (args : List ScalarType) (marked : Bool) (r : Entry) : Bool :=
  decide (r.name = n ∧ r.effective marked args.length = some args)

/-- Within one namespace an ordinary exact signature hides any expansion
of the same type vector. A later namespace cannot win that tie. -/
def levels (s : Snapshot) (arity : Nat) (marked : Bool) (stock : List Entry) : List (List Entry) :=
  s.path.flatMap fun ns =>
    let here := (stock ++ s.entries).filter fun r => r.schema == ns
    [here.filter (fun r => r.expanded marked arity == 0),
     here.filter (fun r => r.expanded marked arity != 0)]

structure Choice (s : Snapshot) (n : String) (args : List ScalarType) (marked : Bool) where
  stock : List Entry
  inventory : stockEntries n args = some stock
  level : List Entry
  first : (levels s args.length marked stock).find? (·.any (exact n args marked)) = some level
  entry : Entry
  tied : List Entry
  matchesAtLevel : level.filter (exact n args marked) = entry :: tied
  distinct : ((entry :: tied).map Entry.inputs).Nodup

variable {s : Snapshot} {n : String} {args : List ScalarType} {marked : Bool}

/-- No earlier namespace or higher priority group has an exact match.
Every tied candidate is retained, independently of declaration order. -/
theorem Choice.precedence (c : Choice s n args marked) :
    ∃ before after, levels s args.length marked c.stock = before ++ c.level :: after ∧
      ∀ group ∈ before, ∀ r ∈ group, ¬ (r.name = n ∧ r.effective marked args.length = some args) := by
  obtain ⟨_,a,b,h,no⟩ := List.find?_eq_some_iff_append.mp c.first
  refine ⟨a,b,h,fun group hg r hr hit => ?_⟩
  have yes : group.any (exact n args marked) = true := List.any_eq_true.mpr ⟨r,hr,decide_eq_true hit⟩
  simpa [yes] using no group hg

theorem Choice.exhaustive (c : Choice s n args marked) (r : Entry) :
    r ∈ c.entry :: c.tied ↔ r ∈ c.level ∧ r.name = n ∧ r.effective marked args.length = some args := by
  rw [← c.matchesAtLevel]
  simp only [List.mem_filter, exact, decide_eq_true_eq]

theorem Choice.unique (c : Choice s n args marked) (single : c.tied = []) {r : Entry}
    (hr : r ∈ c.level) (name : r.name = n) (types : r.effective marked args.length = some args) :
    r = c.entry := by
  simpa [single] using (c.exhaustive r).mpr ⟨hr,name,types⟩

theorem Choice.ambiguity (c : Choice s n args marked) (more : c.tied ≠ []) :
    ∃ r ∈ c.level, r.inputs ≠ c.entry.inputs ∧ r.name = n ∧
      r.effective marked args.length = some args := by
  obtain ⟨r,rest,h⟩ := List.exists_cons_of_ne_nil more
  have mem : r ∈ c.tied := by simp [h]
  have ⟨here,name,types⟩ := (c.exhaustive r).mp (List.mem_cons_of_mem _ mem)
  refine ⟨r,here,fun eq => ?_,name,types⟩
  have no := (List.nodup_cons.mp c.distinct).1
  exact no (List.mem_map.mpr ⟨r,mem,eq⟩)

theorem Choice.deterministic (a b : Choice s n args marked) :
    a.entry = b.entry ∧ a.tied = b.tied := by
  have eq := Option.some.inj (a.inventory.symm.trans b.inventory)
  have h := a.first
  rw [eq] at h
  have same := Option.some.inj (h.symm.trans b.first)
  have comparison := a.matchesAtLevel
  rw [same, b.matchesAtLevel] at comparison
  exact List.cons.inj comparison.symm

def choose? (s : Snapshot) (n : String) (args : List ScalarType) (marked : Bool) :
    Option (Choice s n args marked) := do
  match h : stockEntries n args with
  | none => none
  | some pg =>
    match first : (levels s args.length marked pg).find? (·.any (exact n args marked)) with
    | none => none
    | some level =>
      match hit : level.filter (exact n args marked) with
      | [] => none
      | e :: rest =>
        if distinct : ((e :: rest).map Entry.inputs).Nodup then
          return ⟨pg,h,level,first,e,rest,hit,distinct⟩
        none

end SQLean.VisibleScalar
