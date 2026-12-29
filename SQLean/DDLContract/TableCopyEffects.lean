import SQLean.DDLContract.TableSources

/-! Copy physical LIKE sources with complete optional attribute evidence.
Defaults belong to the column catalog. Generation expressions refer to
live names, independent of gaps in the source's physical attnums.
An identity copy has a fresh, internally linked sequence. -/
namespace SQLean.DDLContract.TableCopyEffects
open Advanced SelectContract TableNamespace
open Lean (Json fromJson? toJson)
open TableSources (Registry matchesTable locate included optionalAttributes Result)

structure Identity where
  column : Name
  mode : Name
  sequence : Name
  width : Name
  start : Int
  increment : Int
  min : Int
  max : Int
  cache : Int
  cycle : Bool
  deriving Lean.FromJson, Lean.ToJson, Repr, BEq, Inhabited

structure Generated where
  column : Name
  input : Name
  operator : String
  constant : Int
  deriving Lean.FromJson, Lean.ToJson, Repr, BEq, Inhabited

structure Effects where
  id : ObjectName
  identities : List Identity
  generated : List Generated
  deriving Lean.FromJson, Lean.ToJson, Repr, BEq, Inhabited

def decode? (source : String) : Option (Registry × List Effects) := do
  let fields ← (Json.parse source >>= Json.getObj?).toOption
  let data ← fields.get? "tableCopyEffects"
  let es ← (fromJson? (α := List Effects) data).toOption
  guard (toJson es == data && !es.isEmpty)
  let r ← TableSources.decode? (Json.obj (fields.erase "tableCopyEffects")).compress
  return (r,es)

def legalIdentity (s : State) (t : CatalogTable) (a : Identity) : Bool := Id.run do
  let some col := t.columns.find? (·.name == a.column) | return false
  let some kind := (match col.type.name with
    | .int => some SequenceType.integer
    | .smallInt => some .smallint
    | .bigInt => some .bigint
    | _ => none) | return false
  let width := if a.width == "bigint" then SequenceType.bigint else kind
  let p : SequenceContract.Parameters :=
    ⟨width,a.increment,a.min,a.max,a.start,a.start,false,a.cache,a.cycle⟩
  return a.width == width.sql && p.legal && (a.mode == "a" || a.mode == "d") && !columnNullable t col &&
    col.defaultValue.isNone && a.sequence != t.name && !t.namedKeys.any (·.1 == a.sequence) &&
    t.schema.any (fun ns => s.relations.contains (ns,a.sequence))

def legalExpression (cols : List Column) (excluded : List Name) (e : Generated) : Bool :=
  !excluded.contains e.input && cols.any (fun c => c.name == e.input && c.type == ⟨.int,[]⟩) &&
  SequenceContract.lower .integer ≤ e.constant && e.constant ≤ SequenceContract.upper .integer &&
  cols.any (fun c => c.name == e.column && c.defaultValue.isNone &&
    ((c.type == ⟨.bool,[]⟩ && ["=", "<>", "<", ">", "<=", ">="].contains e.operator) ||
     (c.type == ⟨.int,[]⟩ && ["+", "-", "*"].contains e.operator)))

def legalEffects (s : State) (t : CatalogTable) (e : Effects) : Bool :=
  let generated := e.generated.map Generated.column
  let keys := (if t.primaryKey.isEmpty then [] else [t.primaryKey]) ++ t.uniqueKeys
  matchesTable e.id t && (generated ++ e.identities.map Identity.column).Nodup &&
    (e.identities.map Identity.sequence).Nodup && e.identities.all (legalIdentity s t) &&
    e.generated.all (legalExpression t.columns generated) &&
    t.columns.all (fun col => col.defaultValue.isNone || addableColumn col) &&
    keys.Nodup && indexesKnown t && keys.length == t.namedKeys.length &&
    t.namedKeys.all (fun (n,_) => s.relations.contains (e.id.1,n))

def legal (s : State) (ts : Catalog) (r : Registry) (es : List Effects) : Bool :=
  let relations := ts.flatMap fun t =>
    t.schema.toList.flatMap fun ns => (t.name :: t.namedKeys.map Prod.fst).map fun n => (ns,n)
  let sequences := es.flatMap fun e => e.identities.map (fun a => (e.id.1,a.sequence))
  TableSources.legal s ts r && (es.map Effects.id).Nodup &&
  (relations ++ sequences ++ r.compositeTypes.map (·.id)).Nodup &&
  es.all fun e =>
    !r.plainCopies.contains e.id && r.tables.any (·.1 == e.id) &&
      (ts.find? (matchesTable e.id)).any (fun t => legalEffects s t e)

structure Piece where
  columns : List Column := []
  keys : List TableConstraint := []
  identities : List Identity := []
  generated : List Generated := []
  deriving Inhabited

def append (a b : Piece) : Piece :=
  ⟨a.columns ++ b.columns,a.keys ++ b.keys,a.identities ++ b.identities,a.generated ++ b.generated⟩

def properties (t : CatalogTable) (e : Effects) (opts : List (Bool × Name)) : Piece :=
  let keys := (if t.primaryKey.isEmpty then [] else [TableConstraint.primaryKey t.primaryKey]) ++
    t.uniqueKeys.map TableConstraint.unique
  {columns := t.columns.map fun c =>
      { c with
        nullable := some (columnNullable t c), primaryKey := false, unique := false,
        defaultValue := if included opts "defaults" then c.defaultValue else none }
   keys := if included opts "indexes" then keys else []
   identities := if included opts "identity" then e.identities else []
   generated := if included opts "generated" then e.generated else []}

/-- DEFAULTS and GENERATED control disjoint pieces of the catalog. NOT
NULL is retained even when every optional property is excluded. -/
theorem copy_fields (t : CatalogTable) (e : Effects) (opts : List (Bool × Name)) :
    (properties t e opts).columns.map (fun c => (c.name,c.type,c.nullable,c.defaultValue)) =
      t.columns.map (fun c => (c.name,c.type,some (columnNullable t c),
        if included opts "defaults" then c.defaultValue else none)) := by
  simp [properties,Function.comp_def]

theorem copy_generated (t : CatalogTable) (e : Effects) (opts : List (Bool × Name)) (g : Generated) :
    g ∈ (properties t e opts).generated ↔ included opts "generated" = true ∧ g ∈ e.generated := by
  simp only [properties]
  split <;> simp_all

def piece (s : State) (ts : Catalog) (r : Registry) (es : List Effects) :
    CreateTableElement → Result Piece
  | .like ref opts => do
    let id ← locate s false ref
    unless opts.all (fun p => p.2 == "all" || optionalAttributes.contains p.2) do throw .outside
    let some (_,allowed) := r.tables.find? (·.1 == id) | throw .outside
    unless allowed do throw .denied
    let some t := ts.find? (matchesTable id) | throw .outside
    let some e := es.find? (·.id == id) | throw .outside
    return properties t e opts
  | d => do return {columns := ← TableSources.piece s ts r d}

def collect (s : State) (ts : Catalog) (r : Registry) (es : List Effects) :
    List CreateTableElement → Result Piece
  | [] => .ok {}
  | d :: ds => do
    let first ← piece s ts r es d
    return append first (← collect s ts r es ds)

inductive Expansion (s : State) (ts : Catalog) (r : Registry) (es : List Effects) :
    List CreateTableElement → Piece → Prop where
  | nil : Expansion s ts r es [] {}
  | cons (binding : piece s ts r es d = .ok head) (tail : Expansion s ts r es ds rest) :
      Expansion s ts r es (d :: ds) (append head rest)

theorem expansion_iff : collect s ts r es ds = .ok f ↔ Expansion s ts r es ds f := by
  constructor
  · induction ds generalizing f with
    | nil => simp [collect]; rintro rfl; exact .nil
    | cons d ds ih =>
      cases a : piece s ts r es d <;> cases b : collect s ts r es ds <;>
        simp [collect,a,b,Bind.bind,Except.bind,pure,Except.pure]
      rintro rfl
      exact .cons a (ih b)
  · intro h
    induction h with
    | nil => rfl
    | cons binding _ ih => simp [collect,binding,ih,Bind.bind,Except.bind,pure,Except.pure]

def elements? (c : CreateTable) : Option (List CreateTableElement) := do
  let o := c.options
  guard (c.constraints.isEmpty && o == {
    persistence := o.persistence, declarations := o.declarations,
    likeTable := o.likeTable, withoutOids := o.withoutOids, onCommit := o.onCommit})
  if let some (ref,options) := o.likeTable then
    guard (o.declarations.isEmpty && c.columns.isEmpty)
    return [.like ref options]
  guard (o.declarations.any (fun d => d matches .like ..) &&
    o.declarations.filterMap (fun | .column col _ => some col | _ => none) == c.columns)
  return o.declarations

/-- A clone uses START, never the sequence's current counter. The name
is chosen in the new schema. PostgreSQL 16 LIKE creates a bigint sequence
also for smallint and integer columns. Truncated names need separate evidence. -/
def rename? (s : State) (dest : ObjectName) (i : Identity) : Option Identity := do
  let stem := dest.2 ++ "_" ++ i.column ++ "_seq"
  let some n := (List.range (s.relations.length + 1)).find? (fun k =>
    !s.relations.contains (dest.1,stem ++ if k = 0 then "" else toString k)) | none
  let fresh := stem ++ if n = 0 then "" else toString n
  guard (exactName fresh && !s.types.contains (dest.1,fresh))
  return {i with sequence := fresh, width := "bigint"}

theorem rename_fresh (h : rename? s dest i = some j) :
    (dest.1,j.sequence) ∉ s.relations ∧ j.width = "bigint" ∧
      {j with sequence := i.sequence, width := i.width} = i := by
  simp only [rename?] at h
  split at h
  next n choice =>
    have free := List.find?_some choice
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    exact ⟨by simpa using free, rfl, rfl⟩
  · contradiction

def reserve (s : State) (e : Effects) : State :=
  {s with relations := s.relations ++ e.identities.map (fun i => (e.id.1,i.sequence))}

def skeleton (c : CreateTable) (ns : Name) (f : Piece) : CreateTable :=
  {c with
   columns := f.columns.map fun col => {col with defaultValue := none}
   constraints := f.keys
   schema := some ns
   options := {}}

/-- SchemaCreate handles key/index naming. Restore the independently
bound defaults on just the new row after that step. -/
def restore (id : ObjectName) (f : Piece) (t : CatalogTable) : CatalogTable :=
  if matchesTable id t then
    {t with columns := t.columns.map fun col =>
      {col with defaultValue := (f.columns.find? (·.name == col.name)).bind (·.defaultValue)}}
  else t

theorem existing_unchanged {id : ObjectName} (other : matchesTable id t = false) : restore id f t = t := by
  simp [restore,other]

theorem restored_defaults {id : ObjectName} (hit : matchesTable id t = true) :
    (restore id f t).columns.map Column.defaultValue =
      t.columns.map (fun col => (f.columns.find? (·.name == col.name)).bind (·.defaultValue)) := by
  simp [restore,hit,Function.comp_def]

def register (r : Registry) (e : Effects) : Registry :=
  {r with tables := r.tables ++ [(e.id,true)]}

/-- PostgreSQL issues the sequence creations before creating the heap.
Names chosen by two LIKE clauses see the same initial namespace. Repeated
column names are checked before the deferred indexes are installed. -/
def primaryCount (f : Piece) : Nat :=
  (f.keys.filter (fun k => k matches .primaryKey _)).length

inductive Conflict (f : Piece) (ids : List Identity) : String → Prop where
  | sequence (clash : ¬(ids.map Identity.sequence).Nodup) : Conflict f ids "42P07"
  | column (free : (ids.map Identity.sequence).Nodup) (clash : ¬(f.columns.map Column.name).Nodup) :
      Conflict f ids "42701"
  | primary (free : (ids.map Identity.sequence).Nodup) (distinct : (f.columns.map Column.name).Nodup)
      (several : 1 < primaryCount f) : Conflict f ids "42P16"

theorem unique_conflict (h : Conflict f ids a) (k : Conflict f ids b) : a = b := by
  cases h <;> cases k <;> first | rfl | contradiction

def conflict? (f : Piece) (ids : List Identity) : Option { code : String // Conflict f ids code } :=
  if free : (ids.map Identity.sequence).Nodup then
    if distinct : (f.columns.map Column.name).Nodup then
      if multi : 1 < primaryCount f then some ⟨_,.primary free distinct multi⟩ else none
    else some ⟨_,.column free distinct⟩
  else some ⟨_,.sequence free⟩

theorem conflict_iff (f : Piece) (ids : List Identity) (code : String) :
    (conflict? f ids).map Subtype.val = some code ↔ Conflict f ids code := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact x.property
  · intro h
    cases h <;> simp [conflict?, *]

inductive Decision (p : Profile) (ts : Catalog) (s : State) (r : Registry) (es : List Effects)
    (c : CreateTable) (ds : List CreateTableElement) (x : TableStorage.Site) (target : Name) where
  | denied (failed : collect s ts r es ds = .error .denied)
  | conflict (code : String) (f : Piece) (expanded : Expansion s ts r es ds f)
      (limit : f.columns.length ≤ 1600) (ids : List Identity)
      (fresh : f.identities.mapM (rename? s (target,c.name)) = some ids)
      (issue : Conflict f ids code)
  | created (f : Piece) (expanded : Expansion s ts r es ds f)
      (e : Effects) (dest : e.id = (target,c.name))
      (fresh : f.identities.mapM (rename? s e.id) = some e.identities)
      (expressions : e.generated = f.generated)
      (tables : Catalog) (ns : State)
      (step : SchemaCreate.applyCreate ts (reserve s e) (skeleton c target f)
        (if x.temp then some target else none) = .ok (tables,ns))
      (post : wellFormed ns = true ∧ compatible ns (tables.map (restore e.id f)) = true ∧
        legal ns (tables.map (restore e.id f)) (register r e) (es ++ [e]) = true)
      (out : WellFormedEnvironment (tables.map (restore e.id f)) [] ∧
        CollationEnvironment p (tables.map (restore e.id f)))

inductive Registration (p : Profile) (ts : Catalog) (s : State) (r : Registry) (es : List Effects)
    (c : CreateTable) (ds : List CreateTableElement) (x : TableStorage.Site) where
  | skipped (guarded : c.ifNotExists = true) (skip : TableStorage.opening ts s c x = .ok none)
  | fresh (target : Name) (opened : TableStorage.opening ts s c x = .ok (some target))
      (free : s.relations.contains (target,c.name) = false)
      (commit : c.options.onCommit.isSome = true → x.temp = true)
      (decision : Decision p ts s r es c ds x target)

structure Certificate (p : Profile) (ts : Catalog) (s : State) (c : CreateTable) (src : String) where
  r : Registry
  es : List Effects
  supplied : decode? src = some (r,es)
  ds : List CreateTableElement
  declarations : elements? c = some ds
  legalInput : wellFormed s = true ∧ compatible s ts = true ∧ legal s ts r es = true
  env : WellFormedEnvironment ts [] ∧ CollationEnvironment p ts
  views : Option ViewDefinitionContract.State
  decoded : ViewDefinitionContract.decode src = .ok views
  x : TableStorage.Site
  placed : CreationLookup.placement? s ts c views = some x
  result : Registration p ts s r es c ds x

private def decide? (p : Profile) (ts : Catalog) (s : State) (r : Registry) (es : List Effects)
    (c : CreateTable) (ds : List CreateTableElement) (x : TableStorage.Site) (target : Name) :
    Option (Decision p ts s r es c ds x target) := do
  match h : collect s ts r es ds with
  | .error .denied => some (.denied h)
  | .error _ => none
  | .ok f =>
    have expanded := expansion_iff.mp h
    if hlen : f.columns.length ≤ 1600 then
      let ⟨ids,seq⟩ ← (f.identities.mapM (rename? s (target,c.name))).attach
      if let some ⟨code,clash⟩ := conflict? f ids then
        return .conflict code f expanded hlen ids seq clash
      let e := Effects.mk (target,c.name) ids f.generated
      match step : SchemaCreate.applyCreate ts (reserve s e) (skeleton c target f)
          (if x.temp then some target else none) with
      | .ok (tables,ns) =>
        let after := tables.map (restore e.id f)
        if post : wellFormed ns = true ∧ compatible ns after = true ∧
            legal ns after (register r e) (es ++ [e]) = true then
          let ⟨out⟩ ← (checkEnvironment p after []).toOption
          return .created f expanded e rfl seq rfl tables ns step post ⟨out.wellFormed,out.collations⟩
        none
      | .error _ => none
    else none

def inspect? (p : Profile) (ts : Catalog) (s : State) (c : CreateTable) (src : String) :
    Option (Certificate p ts s c src) := do
  let ⟨ds,decl⟩ ← (elements? c).attach
  let ⟨(r,es),supplied⟩ ← (decode? src).attach
  if valid : wellFormed s = true ∧ compatible s ts = true ∧ legal s ts r es = true then
    let ⟨env⟩ ← (checkEnvironment p ts []).toOption
    let ⟨v,decoded⟩ : { v // ViewDefinitionContract.decode src = .ok v } ←
      match h : ViewDefinitionContract.decode src with
      | .ok v => some ⟨v,h⟩
      | _ => none
    guard (v.all (·.views.isEmpty))
    let ⟨x,placed⟩ ← (CreationLookup.placement? s ts c v).attach
    let result : Registration p ts s r es c ds x ← match opened : TableStorage.opening ts s c x with
      | .error _ => none
      | .ok none =>
        if guarded : c.ifNotExists then some (.skipped guarded opened) else none
      | .ok (some t) => do
        if free : s.relations.contains (t,c.name) = false then
          if commit : c.options.onCommit.isSome = true → x.temp = true then
            guard (!s.types.contains (t,c.name) && !s.types.contains (t,"_" ++ c.name) && exactName ("_" ++ c.name))
            let decision ← decide? p ts s r es c ds x t
            some (.fresh t opened free commit decision)
          else none
        else none
    return ⟨r,es,supplied,ds,decl,valid,⟨env.wellFormed,env.collations⟩,v,decoded,x,placed,result⟩
  none

def conditions := [
  "tableSources supplies effective SELECT on ordinary heaps. The actor can use the stock field types and retains owner SELECT on the new table under stock default privileges.",
  "tableCopyEffects and tables completely describe live fields, literal defaults, stored expressions, identity dependencies with sequence types and options, and plain immediate primary and unique keys with default B-tree options. No other indexes, checks, statistics, comments, custom storage, compression or collations are present.",
  "Copies bind generated inputs by live name. Each new bigint identity sequence uses its own START with is_called false. Sequence counters, physical attribute slots and OIDs are outside the catalog projection."]

end SQLean.DDLContract.TableCopyEffects
