import SQLean.PLpgSQL.SessionCommand
import SQLean.AdvancedPretty

/-! First-use temporary views in PL/pgSQL. Materialize the aliased user
attributes, check the metadata and data reads against that same relation,
and account for removal of both the relation and its row type. -/
namespace SQLean.PLpgSQL.ViewInspections
open Advanced SelectContract SessionCommand
open Lean (Json toJson)

private def modifier (m : List Nat) : String :=
  if m.isEmpty then "" else "(" ++ String.intercalate "," (m.map toString) ++ ")"

/-- Stock format_type with the attribute modifier. regtype output instead
uses the unmodified identity. Array rank is not part of either spelling. -/
def display : ScalarType → String
  | .bool => "boolean" | .smallInt => "smallint" | .int32 => "integer" | .int64 => "bigint"
  | .real => "real" | .doublePrecision => "double precision"
  | .text => "text" | .name => "name" | .date => "date" | .uuid => "uuid"
  | .json => "json" | .jsonb => "jsonb" | .bytea => "bytea"
  | .negativeScaleNumeric p n => "numeric(" ++ toString p ++ ",-" ++ toString n ++ ")"
  | .numeric [p] => "numeric" ++ modifier [p,0]
  | .numeric m => "numeric" ++ modifier m
  | .varchar m => "character varying" ++ modifier m
  | .char m => "character" ++ modifier m
  | .bit m => "bit" ++ modifier m
  | .varbit m => "bit varying" ++ modifier m
  | .time m => "time" ++ modifier m ++ " without time zone"
  | .timeTZ m => "time" ++ modifier m ++ " with time zone"
  | .timestamp m => "timestamp" ++ modifier m ++ " without time zone"
  | .timestampTZ m => "timestamp" ++ modifier m ++ " with time zone"
  | .interval m => "interval" ++ modifier m
  | .intervalRange f m => "interval " ++ f.toSql.toLower ++ modifier m
  | .catalogAtom a => a.name
  | .array t => display t ++ "[]"

/-- An unbounded bit result has typmod -1. SQL BIT with no length
instead defaults to BIT(1). Use the catalog name for this round trip. -/
def storedType : ScalarType → DataType
  | .bit [] => ⟨.named (some "pg_catalog") "bit",[]⟩
  | .array (.bit []) => ⟨.array (.named (some "pg_catalog") "bit"),[]⟩
  | t => t.dataType

def formatType : ScalarType → String
  | .bit [] => "\"bit\""
  | .array (.bit []) => "\"bit\"[]"
  | t => display t

/-- Opaque catalog and pseudo-types have no implicit text/JSON contract. -/
def exposed (c : OutputColumn) : Bool :=
  (match c.collation with | some (.custom _) => false | _ => true) &&
    match c.type.base.arrayElement with
    | .catalogAtom a =>
      a.geometry || c.type.base.arrayElement.singleRange?.isSome ||
        [CatalogAtom.inet,.xml,.macaddr,.macaddr8,.pgLsn,.oid,.money,.tsvector,.tsquery,.jsonpath].contains a
    | .char [] => false
    | _ => true

/-- A non-strict dynamic INTO with one scalar target assigns the first
column, ignoring trailing fields under the default PL/pgSQL settings.
The record aggregate requires whole-row resolution of the table alias. -/
inductive Reads : Inspection → List OutputColumn → List OutputColumn → Prop where
  | typeName : Reads .typeName (x :: xs) [x]
  | prepared : Reads (.prepared d) (x :: xs) [x]
  | firstRow : Reads .firstRow (x :: xs) [x]
  | ordered (id : x.name = "id") (val : y.name = "val")
      (sort : x.type.base.orderable = true) : Reads .orderedValues [x,y] [y]
  | records (clear : (x :: xs).any (fun c => c.name == alias) = false) :
      Reads (.records alias) (x :: xs) (x :: xs)

def read? : (site : Inspection) → (cols : List OutputColumn) →
    Option {seen // Reads site cols seen}
  | .typeName, x :: _ => some ⟨[x],.typeName⟩
  | .prepared _, x :: _ => some ⟨[x],.prepared⟩
  | .firstRow, x :: _ => some ⟨[x],.firstRow⟩
  | .records a, x :: xs =>
    if h : (x :: xs).any (fun c => c.name == a) = false then some ⟨x :: xs,.records h⟩
    else none
  | .orderedValues, [x,y] =>
    if id : x.name = "id" then
      if val : y.name = "val" then
        if sort : x.type.base.orderable = true then some ⟨[y],.ordered id val sort⟩
        else none
      else none
    else none
  | _,_ => none

/-- Zero-based indexes corresponding to the frame's attnum predicate. -/
def indexes (site : Inspection) (cols : List OutputColumn) : List Nat :=
  match site with
  | .orderedValues => [1]
  | .records _ => List.range cols.length
  | _ => [0]

theorem selected {site : Inspection} {cols seen : List OutputColumn} (h : Reads site cols seen) :
    (indexes site cols).mapM (fun i => cols[i]?) = some seen := by
  cases h with
  | records =>
    have all (cs : List OutputColumn) (k : Nat) (len : k ≤ cs.length) :
        (List.range k).mapM (fun i => cs[i]?) = some (cs.take k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.mapM_append, ih (by omega)]
        have bound : k < cs.length := len
        rw [List.take_succ_eq_append_getElem bound,List.mapM_cons,List.getElem?_eq_getElem bound]
        rfl
    simpa only [indexes,List.take_length] using all _ _ (Nat.le_refl _)
  | _ => rfl

abbrev NS := TableNamespace.State
abbrev Views := ViewDefinitionContract.State
def initial := ViewDefinitionContract.defaultNamespace [] [] "pg_temp"

def install (n : Name) (cols : List OutputColumn) : NS × Views :=
  let id := ("pg_temp",n)
  ({initial with relations := [id], types := [id]},
   {views := [⟨"pg_temp",n,true,cols⟩]})

/-- The one-view inventory is fresh, owned, and has no underlying tables.
Check the stored attributes using catalog identities, including unbounded
bit operator results, independently of SQL declaration defaults. -/
def registered (s : NS × Views) (n : Name) : Bool :=
  TableNamespace.wellFormed s.1 && s.1.relations.contains ("pg_temp",n) &&
    s.1.types.contains ("pg_temp",n) && !["pg_attribute","pg_collation"].contains n &&
    match s.2.views with
    | [v] =>
      v.owned && v.schema == "pg_temp" && v.name == n && v.columns.length ≤ 1600 &&
      (v.columns.map (·.name)).Nodup && v.columns.all fun c =>
        TableNamespace.idOK c.name && c.type.nullable &&
        decide (concreteType (storedType c.type.base) = some c.type.base) &&
        c.collation.isSome == c.type.base.collatable
    | _ => false

def release (s : NS × Views) (n : Name) : NS × Views :=
  let keep := fun id => id != ("pg_temp",n)
  ({s.1 with relations := s.1.relations.filter keep, types := s.1.types.filter keep},
   {s.2 with views := s.2.views.filter (fun e => keep (e.schema,e.name))})

theorem cleaned (n : Name) (cols : List OutputColumn) :
    release (install n cols) n = (initial,{}) := by
  simp [release,install]
  rfl

def Plan (p : Profile) (site : Inspection) (out : List OutputColumn) : Prop :=
  ∀ d, site = .prepared d → Cycle p d true out

private def plan? (p : Profile) (site : Inspection) (out : List OutputColumn) (fuel : Nat) :
    Option (PLift (Plan p site out)) := do
  match atSite : site with
  | .prepared d =>
    match shape : d.body with
    | .query _ =>
      let cert ← (PreparedContract.checkDefinition p [] d fuel).toOption
      if arity : d.types = [] then
        if same : cert.val = out then
          return ⟨by
            intro other h
            have unique := atSite.symm.trans h
            cases unique
            rw [← same]
            exact cycle cert.property shape (fun _ => arity)⟩
      none
    | _ => none
  | .typeName | .records _ | .firstRow | .orderedValues =>
    return ⟨by intro d h; have conflict := atSite.symm.trans h; cases conflict⟩

structure Certificate (p : Profile) (r : Routine) (source : String) where
  view : ViewDefinition
  site : Inspection
  frame : view? r source = some (view,site)
  created : ViewDefinitionContract.Certificate p [] initial {} view
  address : created.id = ("pg_temp",view.name)
  fresh : created.replaced = false
  columns : List OutputColumn
  attributes : columns = ViewContract.viewColumns view.aliases created.output
  live : registered (install view.name columns) view.name = true
  visible : TableNamespace.visible (install view.name columns).1 "pg_temp" view.name = true
  supported : columns.all exposed = true
  seen : List OutputColumn
  reads : Reads site columns seen
  plan : Plan p site created.output
  removed : release (install view.name columns) view.name = (initial,{})

/-- Every inspected attribute has the stored view's nullability,
a round-trippable physical type, and a supported stock representation. -/
theorem Certificate.inspected {p r source} (c : Certificate p r source)
    (x : OutputColumn) (seen : x ∈ c.seen) :
    x.type.nullable = true ∧ concreteType (storedType x.type.base) = some x.type.base ∧
      exposed x = true := by
  have subset {site cols observed} (h : Reads site cols observed) : observed ⊆ cols := by
    cases h <;> simp
  have member := subset c.reads seen
  have live := c.live
  simp only [registered,install,Bool.and_eq_true,List.all_eq_true] at live
  have att := live.2.2 x member
  exact ⟨att.1.1.2, of_decide_eq_true att.1.2, List.all_eq_true.mp c.supported x member⟩

def check? (p : Profile) (r : Routine) (source : String) (fuel : Nat) :
    Option (Certificate p r source) := do
  match matched : view? r source with
  | none => none
  | some (view,site) =>
    let created ← (ViewDefinitionContract.check p [] initial {} view fuel).toOption
    let cols := ViewContract.viewColumns view.aliases created.output
    let state := install view.name cols
    if address : created.id = ("pg_temp",view.name) then
      if fresh : created.replaced = false then
        if live : registered state view.name = true then
          if visible : TableNamespace.visible state.1 "pg_temp" view.name = true then
            if supported : cols.all exposed = true then
              let read ← read? site cols
              let plan ← plan? p site created.output fuel
              return ⟨view,site,matched,created,address,fresh,cols,rfl,live,visible,supported,
                read.val,read.property,plan.down,cleaned _ _⟩
    none

def columnJson (c : OutputColumn) : Json := Json.mkObj [
  ("name",toJson c.name),("type",toJson (formatType c.type.base)),
  ("regtype",toJson (display c.type.base.unmodified)),("nullable",toJson c.type.nullable),
  ("collation",toJson (c.collation.map CollationId.label))]

def Certificate.report {p : Profile} {r : Routine} {source : String}
    (c : Certificate p r source) : Json :=
  let mode := match c.site with
    | .typeName => "type-name" | .firstRow => "first-row" | .prepared _ => "prepared"
    | .orderedValues => "ordered-values" | .records _ => "records"
  let plan := match c.site with | .prepared d => some d.name | _ => none
  Json.mkObj [("mode",toJson mode),("attributes",toJson (c.columns.map columnJson)),
    ("inspectedAttnums",toJson ((indexes c.site c.columns).map Nat.succ)),
    ("preparedName",toJson plan)]

end SQLean.PLpgSQL.ViewInspections
