import SQLean.InitialCatalog.Spec
import SQLean.ForeignContract.Spec
import SQLean.SelectContract.LiteralInput
import SQLean.ForeignTableContract.Spec

/-! Foreign DDL in a newly initialized database. No extension has installed
a wrapper and there is no foreign server. Handler lookups, declaration errors
and parent binding can precede server lookup. -/
namespace SQLean.InitialCatalog.Foreign
open Advanced

def conditions := ["Current and session user sqlean_test is the bootstrap superuser in database postgres on a fresh PostgreSQL 16.15 cluster. The foreign wrapper, server and mapping catalogs are empty. No event triggers or extensions beyond plpgsql are installed."]

def initial : ForeignContract.State :=
  ⟨"sqlean_test","sqlean_test",roleNames,true,[],[],[]⟩

private def absentFunction (path : List Name) : Bool :=
  match RoutineLookup.namespaceOf path with
  | .ok (ns,n) => ns == some "public" || !routineNames.contains n
  | _ => false

/-- The stock validator has inputs (text[], oid). With no options there is
no option name or value to validate. Its installed identity is retained. -/
private def builtinValidator : List Name → Bool
  | ["postgresql_fdw_validator"] | ["pg_catalog","postgresql_fdw_validator"] => true
  | _ => false

private def wrapper (name : Name) (fs : List ForeignFunction) (opts : List ForeignOption) :
    Option (Except String ForeignContract.State) := do
  guard (ForeignContract.idOK name)
  if let f :: _ := fs then
    if let some path := f.function then
      if absentFunction path then return .error "42883"
      if f.validator && builtinValidator path && opts.isEmpty && fs.length == 1 then
        let w : ForeignContract.Wrapper := ⟨name,initial.actor,none,some ["pg_catalog","postgresql_fdw_validator"],[],true⟩
        return .ok {initial with wrappers := [w]}
  guard (fs.all (·.function.isNone) && (fs.map ForeignFunction.validator).Nodup)
  match ForeignContract.transition initial (.wrapper true name fs opts) with
  | .error .duplicate => return .error "42710"
  | .ok after => return .ok after
  | _ => none

/-- A guarded mapping removal is the only successful command here besides
wrapper creation. All other commands encounter a missing role, wrapper or
server before checking option edits. -/
def step (cmd : ForeignDDL) : Option (Except String ForeignContract.State) := do
  if let .wrapper true n fs opts := cmd then return ← wrapper n fs opts
  match ForeignContract.transition initial cmd with
  | .error .missing => return .error "42704"
  | .ok after => return .ok after
  | _ => none

structure Success (cmd : ForeignDDL) where
  after : ForeignContract.State
  beforeOK : ForeignContract.wellFormed initial
  applied : step cmd = some (.ok after)
  afterOK : ForeignContract.wellFormed after

inductive Decision (cmd : ForeignDDL) where
  | accepted (cert : Success cmd)
  | rejected (code : String) (proof : step cmd = some (.error code))

def decide? (cmd : ForeignDDL) : Option (Decision cmd) :=
  match h : step cmd with
  | none => none
  | some (.error c) => some (.rejected c h)
  | some (.ok s) =>
    if hi : ForeignContract.wellFormed initial then
      if ho : ForeignContract.wellFormed s then some (.accepted ⟨s,hi,h,ho⟩) else none
    else none

theorem guarded_mapping_unchanged (role : SchemaRole) (name : Name) :
    step (.mappingDrop role name true) = some (.ok initial) := by
  simp only [step, ForeignContract.transition]
  cases ForeignContract.bindRole initial role <;> rfl

private abbrev Fields := List (Name × TypeName)

private def baseType (t : DataType) : Bool :=
  match t.name,t.modifiers with
  | .int,[] | .smallInt,[] | .bigInt,[] | .text,[] | .bool,[] | .date,[] | .timestamp,[] |
    .timestampTZ,[] | .numeric,[] | .char,[] | .varchar,[] | .named none "timestamptz",[] => true
  | .varchar,[n] | .char,[n] => 0 < n && n ≤ 10485760
  | _,_ => false

private def integerLiteral : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def dateLiteral : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.date,[]⟩ => SelectContract.LiteralInput.classify .date s == .accepted
  | _ => false

private def checkExpr (fields : Fields) : Advanced.Expr → Bool
  | .inList (.column none n none) xs =>
    fields.contains (n,.int) && !xs.isEmpty && xs.all integerLiteral
  | .binary .ne (.column none n none) (.literal (.text _)) => fields.contains (n,.text)
  | .between (.column none n none) lo hi _ => fields.contains (n,.date) && dateLiteral lo && dateLiteral hi
  | _ => false

private def baseRule (fields : Fields) (r : TableRule) : Bool :=
  r.name.isNone && r.attributes.isEmpty &&
    match r.clause with
    | .check e => checkExpr fields e
    | _ => false

private def checkColumn (fields : Fields) (c : Column) (rs : List TableRule) : Bool :=
  match rs with
  | [] =>
    match c.defaultValue with
    | none => true
    | some (.literal (.text x)) => match c.type with
      | ⟨.char,[n]⟩ | ⟨.varchar,[n]⟩ => x.utf8ByteSize ≤ n
      | _ => false
    | _ => false
  | [r] =>
    c.defaultValue.isNone && (baseRule fields r ||
      match r.clause with
      | .generated (.binary .mul (.column none n none) x) true =>
        r.attributes.isEmpty && r.name.isNone && c.type.name == .int && n != c.name &&
          fields.contains (n,.int) && integerLiteral x
      | _ => false)
  | _ => false

private def missingParent (r : ForeignRelationName) : Option String := do
  guard (r.indirection.isEmpty && r.path.all TableNamespace.idOK)
  match r.path with
  | ["public",_] => return "42P01"
  | [n] | ["pg_catalog",n] =>
    guard (!relationNames.contains n)
    return "42P01"
  | [ns,_] => guard (unknownSchema ns); return "3F000"
  | _ => none

private def columnInfo : ForeignTableElement → Option (Name × DataType)
  | .field f => some (f.name,f.dataType)
  | .columnOptions c .. | .table (.column c _) => some (c.name,c.type)
  | _ => none

/-- Check the typed declaration before concluding that server lookup is
mandatory. Unanalyzed expressions, ambiguous names and unsupported typmods
stop the derivation. A missing parent is resolved before server lookup. -/
private def declaration (w : ForeignTableDefinition) : Option String := do
  guard (w.target.indirection.isEmpty && w.target.path.all TableNamespace.idOK)
  match w.target.path with
  | [_] | ["public",_] | ["pg_temp",_] => pure ()
  | [s,_] => guard (unknownSchema s); return "3F000"
  | _ => none
  let mut fields : Fields := []
  let mut serial := false
  for el in w.elements do
    if let some (n,t) := columnInfo el then
      guard (TableNamespace.idOK n && !(fields.map Prod.fst).contains n &&
        !["ctid","xmin","cmin","xmax","cmax","tableoid"].contains n && fields.length < 1600)
      if t == ⟨.named none "serial",[]⟩ then
        guard (!serial && w.origin == .ordinary [] && (el matches .field _))
        serial := true
      else if !baseType t then
        let .named ns name := t.name | none
        guard (TableNamespace.idOK name && !["serial2","serial4","serial8","smallserial","bigserial"].contains name &&
          !(← hasType? ns name))
        return "42704"
      fields := (n,t.name) :: fields
    match el with
    | .field f =>
      guard (f.defaultValue.isNone && (f.collation.isNone ||
        (f.collation == some ["C"] && [TypeName.text,.varchar,.char].contains f.dataType.name)))
    | .table (.key _) => return "0A000"
    | .table (.rule r) =>
      if r.clause matches .key .. | .references .. then return "0A000"
      guard (baseRule fields r)
    | .table (.column c rs) | .columnOptions c rs _ =>
      if c.primaryKey || c.unique || rs.any (fun r => r.clause matches .references .. | .key ..) then
        return "0A000"
      guard (checkColumn fields c rs)
    | _ => none
  match w.origin with
  | .ordinary [] => return "42704"
  | .ordinary [p] | .partition p _ => missingParent p
  | _ => none

/-- The compact grammar stores a signed integer as the default. Check
whether its int4 input can be assigned to this declared type. A text
target admits assignment through I/O. The cast from int4 to boolean is
explicit only. Unrepresented conversions remain outside this rule. -/
private def defaultAssignable (f : ForeignField DataType) : Option Bool := do
  let some v := f.defaultValue | return true
  guard (-2147483648 ≤ v && v ≤ 2147483647)
  match f.dataType.name with
  | .smallInt => guard (-32768 ≤ v && v ≤ 32767); return true
  | .int | .bigInt | .numeric | .text => return true
  | .date | .timestamp | .timestampTZ | .named none "timestamptz" | .bool => return false
  | _ => none

/-- The table descriptor is built before PostgreSQL opens the foreign
server. Column identity conflicts precede cookDefault, which can in turn
reject an assignment before lookup of the missing foreign server. -/
private def fieldFailure (w : ForeignTableDefinition) : Option String := do
  guard (w.target.indirection.isEmpty && w.target.path.all TableNamespace.idOK &&
    (w.target.path matches [_] | ["public",_]) && w.origin == .ordinary [] &&
    w.elements.length ≤ 1600)
  let fields ← w.elements.mapM fun e => do
    let .field f := e | none
    guard (TableNamespace.idOK f.name && baseType f.dataType && f.collation.isNone && f.options.isEmpty)
    return f
  let names := fields.map (·.name)
  if !names.Nodup || names.any (["ctid","xmin","cmin","xmax","cmax","tableoid"].contains ·) then return "42701"
  guard (fields.any (·.defaultValue.isSome))
  for f in fields do
    unless ← defaultAssignable f do return "42804"
  return "42704"

def tableFailure (cmd : ForeignTableContract.Cmd) : Option String := do
  guard (ForeignTableContract.actionError cmd == none)
  if cmd matches .importSchema .. then return "42704"
  let w ← ForeignTableContract.writtenDefinition cmd
  declaration w <|> fieldFailure w

inductive TableRejection (cmd : ForeignTableContract.Cmd) where
  | rejected (code : String) (proof : tableFailure cmd = some code)

def refuteTable? (cmd : ForeignTableContract.Cmd) : Option (TableRejection cmd) :=
  match h : tableFailure cmd with
  | some c => some (.rejected c h)
  | none => none

end SQLean.InitialCatalog.Foreign
