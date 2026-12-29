import SQLean.SuppliedCall
import SQLean.VisibleScalar.Additional
import SQLean.VisibleScalar.Candidates
import SQLean.CallContract.Signature
import SQLean.SchemaJson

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

structure Snapshot where
  path : List String
  entries : List Entry
  rows : List RowEntry := []
  stockRecord : Bool := true

def Snapshot.names (s : Snapshot) := s.entries.map Entry.name

def Snapshot.allNames (s : Snapshot) := s.names ++ s.rows.map RowEntry.name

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

private def definition (catalog : Catalog) (ns : Option String) (name : String) (args : List RoutineArgument)
    (result : RoutineResult) (window : Bool) (defaults : List (Nat × Advanced.Expr)) :
    Option (Sum Entry RowEntry) := do
  let some schema := ns | none
  guard (schema != "pg_catalog" && TableNamespace.idOK schema && TableNamespace.idOK name &&
    args.length ≤ 100 && args.all RoutineContract.inputOnly)
  let positions := defaults.map Prod.fst
  let omitted := (List.range args.length).drop (args.length - positions.length)
  guard (positions.length ≤ args.length && positions.Nodup && omitted.all positions.contains)
  let (kind,output) ← match result with
    | .scalar t => do pure (if window then Kind.window else Kind.function, some (← storedType t))
    | .procedure => do guard (!window); pure (Kind.procedure, none)
    | _ => none
  let hasVariadic := args.any (·.mode == .variadic)
  guard ((args.dropWhile (·.mode != .variadic)).length ≤ 1)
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

/-- The registry supplies already installed declarations. The type identity
uses the declared array OID even when a call later expands the final slot.
Default expressions and function bodies do not run during lookup. -/
private def installed (catalog : Catalog) (sql : String) : Option (Sum Entry RowEntry) := do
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

def decode (src : String) : Option Snapshot := do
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
  let entries : List Entry := all.filterMap (fun | .inl e => some e | _ => none)
  let rows : List RowEntry := all.filterMap (fun | .inr e => some e | _ => none)
  guard (decide (entries.map (fun r => (r.schema,r.name,r.inputs))).Nodup)
  guard (decide (rows.map (fun (r : RowEntry) => (r.schema,r.name,r.row,r.array,r.suffix))).Nodup)
  let search := effectivePath path
  -- The implicit type lookup in record(row) also uses the path. A
  -- relation creates a same-named composite type in its own schema.
  let earlier := search.takeWhile (· != "pg_catalog")
  let shadow := catalog.any (fun t => t.name == "record" && t.schema.any earlier.contains)
  return ⟨search,entries.filter (fun r => path.contains r.schema),
    rows.filter (fun r => path.contains r.schema),!shadow⟩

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
