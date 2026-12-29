import SQLean.PostgresEncoding
import SQLean.DDLContract.CreationLookup

/-! Source projection for CREATE TABLE OF and CREATE TABLE LIKE. Name
resolution precedes access. An unregistered source earlier on the path
hides a later registration, even if the latter is readable. -/
namespace SQLean.DDLContract.TableSources
open Advanced SelectContract TableNamespace
open Lean (Json toJson fromJson?)
open TableStorage (CompositeShape Site typeColumn refId)

structure Registry where
  compositeTypes : List CompositeShape
  /-- Effective SELECT privilege on each listed physical table. -/
  tables : List (ObjectName × Bool)
  /-- All optional LIKE attributes are absent or set to their defaults. -/
  plainCopies : List ObjectName
  deriving Lean.FromJson, Lean.ToJson, Inhabited

def matchesTable (id : ObjectName) (t : CatalogTable) : Bool :=
  t.schema == some id.1 && t.name == id.2

def legal (s : State) (ts : Catalog) (r : Registry) : Bool :=
  let ids := r.compositeTypes.map (·.id) ++ r.tables.map Prod.fst
  ids.Nodup && ids.all (fun id => s.relations.contains id && s.types.contains id) &&
    r.plainCopies.Nodup && r.plainCopies.all ids.contains &&
    r.compositeTypes.all (fun t =>
      !ts.any (matchesTable t.id) && t.fields.length ≤ 1600 && (t.fields.map Prod.fst).Nodup &&
      t.fields.all (fun f => userColumn f.1 && (typeColumn f).isSome)) &&
    r.tables.all (fun (id,_) =>
      match ts.filter (matchesTable id) with
      | [t] =>
        t.columnCollations.isEmpty && t.columns.length ≤ 1600 &&
        t.columns.all (fun c => userColumn c.name && c.type.modifiers.isEmpty &&
          [TypeName.int,.smallInt,.bigInt,.bool,.text,.date,.jsonb,.bytea].contains c.type.name) &&
        (!r.plainCopies.contains id ||
          (t.primaryKey.isEmpty && t.uniqueKeys.isEmpty && t.namedKeys.isEmpty &&
            t.columns.all (fun c => c.defaultValue.isNone && !c.unique && !c.primaryKey)))
      | _ => false)

def decode? (src : String) : Option Registry := do
  let obj ← (Json.parse src >>= Json.getObj?).toOption
  guard (obj.contains "tables" && obj.contains "tableNamespace" &&
    obj.toList.all fun (k,v) =>
      ["tables","tableNamespace","viewDefinitions","tableSources"].contains k ||
      k == "rawModeVariables" && v == Json.arr #[])
  let data ← obj.get? "tableSources"
  let r ← (fromJson? (α := Registry) data).toOption
  guard (toJson r == data)
  return r

inductive Error where
  | outside | denied | unknown | duplicate
  deriving BEq, DecidableEq, Repr

def Error.sqlstate : Error → Option String
  | .outside => none
  | .denied => some "42501"
  | .unknown => some "42703"
  | .duplicate => some "42701"

abbrev Result := Except Error

def locate (s : State) (typed : Bool) (ref : TableDefinitionRef) : Result ObjectName := do
  unless exactName ref.name && ref.schema.all s.searchPath.contains do throw .outside
  let some id := refId (if typed then s.types else s.relations) s.searchPath ref | throw .outside
  return id

def attributes (t : CompositeShape) : Result (List Column) := do
  unless t.usable do throw .denied
  let some fields := t.fields.mapM typeColumn | throw .outside
  return fields

def optionalAttributes : List Name :=
  ["comments","compression","constraints","defaults","generated","identity","indexes","statistics","storage"]

/-- Each optional feature is controlled by the last mention of the feature
or ALL. Its initial setting is EXCLUDING. -/
def included (flags : List (Bool × Name)) (attr : Name) : Bool :=
  (flags.reverse.find? fun flag => flag.2 == attr || flag.2 == "all").any Prod.fst

theorem included_last (flags : List (Bool × Name)) (enabled : Bool) (k attr : Name) :
    included (flags ++ [(enabled,k)]) attr =
      if k == attr || k == "all" then enabled else included flags attr := by
  simp [included,List.find?_cons]
  split <;> simp_all

def optionalCopy (flags : List (Bool × Name)) : Bool :=
  optionalAttributes.any (included flags)

/-- LIKE takes live columns and NOT NULL, without the source's key flags
or defaults. INCLUDING needs evidence that it has no further effect. -/
def copy (s : State) (ts : Catalog) (r : Registry) (ref : TableDefinitionRef)
    (options : List (Bool × Name)) : Result (List Column) := do
  let id ← locate s false ref
  unless options.all (fun p => p.2 == "all" || optionalAttributes.contains p.2) do throw .outside
  unless !optionalCopy options || r.plainCopies.contains id do throw .outside
  if let some t := r.compositeTypes.find? (·.id == id) then
    return ← attributes t
  let some (_,ok) := r.tables.find? (·.1 == id) | throw .outside
  unless ok do throw .denied
  let some t := ts.find? (matchesTable id) | throw .outside
  return t.columns.map fun c =>
    {c with nullable := some (columnNullable t c), primaryKey := false, unique := false, defaultValue := none}

def piece (s : State) (ts : Catalog) (r : Registry) : CreateTableElement → Result (List Column)
  | .like ref opts => copy s ts r ref opts
  | .column c [] =>
    if userColumn c.name && c.defaultValue.isNone && !c.unique && !c.primaryKey &&
        c.type.modifiers.isEmpty && [TypeName.int,.smallInt,.bigInt,.bool,.text].contains c.type.name then
      .ok [c]
    else .error .outside
  | _ => .error .outside

def expand (s : State) (ts : Catalog) (r : Registry) :
    List CreateTableElement → Result (List Column)
  | [] => .ok []
  | d :: rest => do
    let xs ← piece s ts r d
    let ys ← expand s ts r rest
    return xs ++ ys

inductive Expansion (s : State) (ts : Catalog) (r : Registry) :
    List CreateTableElement → List Column → Prop where
  | nil : Expansion s ts r [] []
  | cons (head : piece s ts r d = .ok first) (tail : Expansion s ts r ds rest) :
      Expansion s ts r (d :: ds) (first ++ rest)

/-- Multiple LIKE sources and explicit columns expand in declaration
order. This also covers a zero-column source in any position. -/
theorem expansion_iff : expand s ts r ds = .ok cols ↔ Expansion s ts r ds cols := by
  constructor
  · induction ds generalizing cols with
    | nil => simp [expand]; rintro rfl; exact .nil
    | cons d ds ih =>
      cases a : piece s ts r d <;> cases b : expand s ts r ds <;>
        simp [expand,a,b,Bind.bind,Except.bind,pure,Except.pure]
      rintro rfl
      exact .cons a (ih b)
  · intro derivation
    induction derivation with
    | nil => rfl
    | cons head _ ih => simp [expand,head,ih,Bind.bind,Except.bind,pure,Except.pure]

/-- A typed table may tighten nullability. Its columns retain the source
type's order regardless of the order in which overrides were written. -/
def amend (cs : List Column) (seen : List Name) : List CreateTableElement → Result (List Column)
  | [] => .ok cs
  | .overrideColumn n _ rules :: ds => do
    let nullable ← match rules with
      | [] => pure true
      | [⟨none,.nullable b,[]⟩] => pure b
      | _ => throw .outside
    let n := PostgresEncoding.clipName n
    unless cs.any (·.name == n) do throw .unknown
    if seen.contains n then throw .duplicate
    amend (cs.map fun c => if c.name == n then {c with nullable := some nullable} else c)
      (n :: seen) ds
  | _ => .error .outside

theorem amend_preserves (h : amend cs seen ds = .ok out) :
    out.map (fun c => (c.name, c.type)) = cs.map (fun c => (c.name, c.type)) := by
  induction ds generalizing cs seen with
  | nil => simp [amend] at h; rw [h]
  | cons d ds ih =>
    cases d <;> simp only [amend] at h <;> try contradiction
    split at h <;> simp [Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at h <;> split at h <;> try contradiction
    all_goals
      split at h <;> try contradiction
      rw [ih h,List.map_map]
      apply List.map_congr_left
      intro col _
      simp only [Function.comp_apply]
      split <;> rfl

structure Fields where
  columns : List Column
  ofType : Option ObjectName
  deriving Inhabited

def project (s : State) (ts : Catalog) (r : Registry) (c : CreateTable) : Result Fields := do
  let o := c.options
  unless c.constraints.isEmpty && o == {
      origin := o.origin, persistence := o.persistence, declarations := o.declarations,
      likeTable := o.likeTable, withoutOids := o.withoutOids, onCommit := o.onCommit} do throw .outside
  match o.origin with
  | .typed ref =>
    unless c.columns.isEmpty && o.likeTable.isNone do throw .outside
    let id ← locate s true ref
    let some t := r.compositeTypes.find? (·.id == id) | throw .outside
    let fields ← attributes t
    return ⟨← amend fields [] o.declarations,some id⟩
  | .ordinary =>
    let ds ← match o.likeTable with
      | some (ref,options) => do
        unless o.declarations.isEmpty && c.columns.isEmpty do throw .outside
        pure [.like ref options]
      | none => do
        unless o.declarations.any (fun d => d matches .like ..) &&
          o.declarations.filterMap (fun | .column col _ => some col | _ => none) == c.columns do throw .outside
        pure o.declarations
    let columns ← expand s ts r ds
    unless columns.length ≤ 1600 do throw .outside
    unless (columns.map Column.name).Nodup do throw .duplicate
    return ⟨columns,none⟩
  | _ => throw .outside

/-- A typed successor identifies the actual registered composite. Each
field keeps its position, name and type through every permitted override. -/
theorem typed_preserves (typed : c.options.origin = .typed ref)
    (h : project s ts r c = .ok f) :
    ∃ t ∈ r.compositeTypes, locate s true ref = .ok t.id ∧ t.usable = true ∧
      f.ofType = some t.id ∧ ∃ fields, t.fields.mapM typeColumn = some fields ∧
        f.columns.map (fun c => (c.name,c.type)) = fields.map (fun c => (c.name,c.type)) := by
  simp only [project,typed] at h
  cases found : locate s true ref <;>
    simp [found,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h <;>
    split at h <;> try contradiction
  all_goals split at h <;> try contradiction
  rename_i id _ _
  cases a : r.compositeTypes.find? (·.id == id) with
  | none => simp [a] at h
  | some t =>
    have mem := List.mem_of_find?_eq_some a
    have hit := List.find?_some a
    have same : t.id = id := eq_of_beq hit
    cases allowed : t.usable <;> cases fs : t.fields.mapM typeColumn <;>
      simp [a,attributes,allowed,fs,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,
        MonadExceptOf.throw] at h
    rename_i fields
    cases step : amend fields [] c.options.declarations with
    | error => simp [step] at h
    | ok out =>
      simp [step] at h
      subst f
      exact ⟨t,mem,by rw [same],allowed,by rw [same],fields,fs,amend_preserves step⟩

def plain (c : CreateTable) (target : Name) (f : Fields) :=
  {c with columns := f.columns, schema := some target, options := {}}

inductive Decision (p : Profile) (ts : Catalog) (s : State) (r : Registry)
    (c : CreateTable) (x : Site) (target : Name) where
  | refused (e : Error) (code : String)
      (failed : project s ts r c = .error e) (known : e.sqlstate = some code)
  | created (f : Fields) (tables : Catalog) (ns : State)
      (bound : project s ts r c = .ok f)
      (step : SchemaCreate.applyCreate ts s (plain c target f) (if x.temp then some target else none)
        = .ok (tables,ns))
      (post : wellFormed ns = true ∧ compatible ns tables = true ∧ legal ns tables r = true)
      (out : WellFormedEnvironment tables [] ∧ CollationEnvironment p tables)

inductive Registration (p : Profile) (ts : Catalog) (s : State) (r : Registry)
    (c : CreateTable) (x : Site) where
  | early (e : TableStorage.Error) (code : String)
      (failed : TableStorage.opening ts s c x = .error e)
      (known : TableStorage.rejectionState e = some code) (early : e ≠ .defaultConflict)
  | skipped (guarded : c.ifNotExists = true) (skip : TableStorage.opening ts s c x = .ok none)
  | fresh (target : Name) (opened : TableStorage.opening ts s c x = .ok (some target))
      (free : s.relations.contains (target,c.name) = false)
      (commit : c.options.onCommit.isSome = true → x.temp = true)
      (decision : Decision p ts s r c x target)

structure Certificate (p : Profile) (ts : Catalog) (s : State) (c : CreateTable) (src : String) where
  r : Registry
  supplied : decode? src = some r
  legalInput : wellFormed s = true ∧ compatible s ts = true ∧ legal s ts r = true
  env : WellFormedEnvironment ts [] ∧ CollationEnvironment p ts
  views : Option ViewDefinitionContract.State
  decoded : ViewDefinitionContract.decode src = .ok views
  x : Site
  placed : CreationLookup.placement? s ts c views = some x
  result : Registration p ts s r c x

private def registration? (p : Profile) (ts : Catalog) (s : State) (c : CreateTable)
    (r : Registry) (x : Site) : Option (Registration p ts s r c x) := do
  match opened : TableStorage.opening ts s c x with
  | .error e =>
    if early : e ≠ .defaultConflict then
      match known : TableStorage.rejectionState e with
      | some code => some (.early e code opened known early)
      | none => none
    else none
  | .ok none =>
    if guarded : c.ifNotExists then some (.skipped guarded opened) else none
  | .ok (some t) =>
    if free : s.relations.contains (t,c.name) = false then
      if commit : c.options.onCommit.isSome = true → x.temp = true then
        let result : Decision p ts s r c x t ← match h : project s ts r c with
          | .error e =>
            match code : e.sqlstate with
            | some n => some (.refused e n h code)
            | none => none
          | .ok f => do
            match step : SchemaCreate.applyCreate ts s (plain c t f) (if x.temp then some t else none) with
            | .error _ => none
            | .ok (tables,ns) => do
              if post : wellFormed ns = true ∧ compatible ns tables = true ∧ legal ns tables r = true then
                let ⟨out⟩ ← (checkEnvironment p tables []).toOption
                some (.created f tables ns h step post ⟨out.wellFormed,out.collations⟩)
              else none
        return .fresh t opened free commit result
    none

def inspect? (p : Profile) (ts : Catalog) (s : State) (c : CreateTable) (src : String) :
    Option (Certificate p ts s c src) := do
  let ⟨r,supplied⟩ ← (decode? src).attach
  if valid : wellFormed s = true ∧ compatible s ts = true ∧ legal s ts r = true then
    let ⟨env⟩ ← (checkEnvironment p ts []).toOption
    let ⟨v,decoded⟩ : { v // ViewDefinitionContract.decode src = .ok v } ←
      match h : ViewDefinitionContract.decode src with
      | .ok v => some ⟨v,h⟩
      | _ => none
    guard (v.all (·.views.isEmpty))
    let ⟨x,placed⟩ ← (CreationLookup.placement? s ts c v).attach
    guard ((c.options.origin matches .typed _) || c.options.likeTable.isSome ||
      c.options.declarations.any (fun d => d matches .like ..))
    let result ← registration? p ts s c r x
    return ⟨r,supplied,valid,⟨env.wellFormed,env.collations⟩,v,decoded,x,placed,result⟩
  none

def conditions := [
  "tableSources gives effective USAGE on standalone composites, SELECT on physical tables, and their live stock fields. Type modifiers and nondefault collations are absent. The actor can use all stock field types.",
  "plainCopies identifies sources with no additional LIKE attributes to copy. The successor retains the source inventory and reports the new table's OF type separately."]

end SQLean.DDLContract.TableSources
