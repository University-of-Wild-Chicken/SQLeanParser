import SQLean.ViewDefinitionContract.Spec
import SQLean.DDLContract.SchemaCreateSpec

namespace SQLean.SelectIntoContract
open Advanced SelectContract

def profileName := "sqlean-pg16-select-into-v0.1"

/-- A SELECT on the left branch supplies the INTO location for an entire set operation. -/
def hasSelect (q : Advanced.Query) : Bool := match _h : q.body with
  | .namedWindows .. => true
  | .fetchWithTies inner => hasSelect inner
  | .select _ => true | .values _ => false | .set _ _ l _ => hasSelect l
termination_by sizeOf q
decreasing_by all_goals (cases q; simp_all; omega)

/-- An INTO inside a scalar subquery is not a top-level destination.
In a set operation the left input is processed before the right input.
Discharge that prerequisite for a literal SELECT, leaving relation and
expression failures in other left inputs to the ordinary analyzer. -/
def misplaced : IntoPlacement → Bool
  | .scalar _ => true
  | .right l _ _ =>
    match l.body with
    | .select s => l == {body := .select {items := s.items}} && s.items.length ≤ 1664 &&
        s.items.all (fun
          | .expression (.literal (.int n)) _ => n ≤ 2147483647
          | .expression (.literal (.bool _)) _ => true
          | _ => false)
    | _ => false

inductive RejectedInto : Advanced.Statement → Prop where
  | placement (misplacedSite : misplaced site = true) (destination : hasSelect child = true) :
      RejectedInto (.misplacedInto site target child)

def reject? (site : IntoPlacement) (target : SelectIntoTarget) (child : Advanced.Query) :
    Option (PLift (RejectedInto (.misplacedInto site target child))) := do
  if h : misplaced site then
    if k : hasSelect child then return ⟨.placement h k⟩
  none

def targetNamespace (ns : TableNamespace.State) (temp : Name) (t : SelectIntoTarget) :=
  if t.relation.schema == some "pg_temp" then temp else
    t.relation.schema.getD (if t.persistence == .temporary then temp else ns.creationSchema)

def table (id : Name × Name) (fields : List OutputColumn) : CreateTable :=
  {schema := some id.1, name := id.2, ifNotExists := false,
   columns := fields.map (fun c => {name := c.name,type := c.type.base.dataType,nullable := some true})}

def collations (id : Name × Name) (fields : List OutputColumn) (tables : Catalog) :=
  tables.map fun t => if t.schema == some id.1 && t.name == id.2 then
    {t with columnCollations := fields.filterMap (fun c => c.collation.map (fun k => (c.name,k)))}
    else t

inductive Issue where | sql (code : String) | outside deriving Repr
abbrev Result := Except Issue

structure Created where
  persistence : IntoPersistence
  tables : Catalog
  after : TableNamespace.State

def create (tables : Catalog) (ns : TableNamespace.State) (s : ViewDefinitionContract.State)
    (target : SelectIntoTarget) (fields : List OutputColumn) : Result Created := do
  if let some db := target.relation.database then
    let some current := s.database | throw .outside
    if db != current then throw (.sql "0A000")
  let dest := targetNamespace ns s.temporarySchema target
  let isTemp := dest == s.temporarySchema
  if !ns.namespaces.contains dest then throw (.sql "3F000")
  if target.persistence == .temporary && !isTemp then throw (.sql "42P16")
  if target.persistence == .unlogged && isTemp then throw (.sql "42P16")
  if isTemp && !s.canCreateTemporary then throw (.sql "42501")
  if !fields.all (fun c => concreteType c.type.base.dataType == some c.type.base) then throw .outside
  let id := (dest,target.relation.name)
  if !(fields.map (·.name)).Nodup || fields.any (fun c =>
      DDLContract.exactName c.name && !DDLContract.userColumn c.name) then throw (.sql "42701")
  if fields.any (fun c => c.type.base.collatable && c.collation.isNone) then throw (.sql "42P22")
  match DDLContract.SchemaCreate.applyCreate (ViewDefinitionContract.physical tables) ns (table id fields) (some s.temporarySchema) with
  | .ok (ts,after) => return ⟨if isTemp then .temporary else target.persistence, collations id fields ts,after⟩
  | .error .privilege => throw (.sql "42501")
  | .error .duplicate => throw (.sql "42P07")
  | .error _ => throw .outside

structure Certificate (p : Profile) (tables : Catalog) (ps : ParameterEnv) (ns : TableNamespace.State)
    (s : ViewDefinitionContract.State) (target : SelectIntoTarget) (q : Advanced.Query) where
  snapshot : ViewDefinitionContract.legal ns s tables = true
  leftSelect : hasSelect q = true
  fields : List OutputColumn
  source : Descriptor.Valid p (ViewDefinitionContract.queryCatalog ns s tables) ps q fields
  result : Created
  creation : create tables ns s target fields = .ok result
  after : TableNamespace.wellFormed result.after = true ∧ TableNamespace.compatible result.after result.tables = true
  environment : WellFormedEnvironment result.tables [] ∧ CollationEnvironment p result.tables

end SQLean.SelectIntoContract
