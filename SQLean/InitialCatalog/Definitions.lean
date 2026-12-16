import SQLean.InitialCatalog.Spec
import SQLean.InitialCatalog.Collations
import SQLean.WrittenDomainContract.Spec
import SQLean.EnumContract.Spec
import SQLean.SequenceContract.Spec

/-! Namespace, type and sequence projections for the initial database.
Only public is an ordinary user namespace. All successful object rows
retain the requested name, the creating role and the resolved field types.
The temporary schema is represented by its logical name. -/
namespace SQLean.InitialCatalog.Definitions
open Advanced

def conditions := ["Fresh PostgreSQL 16.15 database postgres, bootstrap role sqlean_test, default search path, empty public schema, no user objects, event triggers or customized default privileges.",
  "The logical name pg_temp denotes this backend's newly allocated temporary namespace. Stock scalar signatures, standard_conforming_strings on and the pinned UTF8 ICU and libc collation inventory are assumed."]

def conditionsFor (statement : Advanced.Statement) : List String :=
  if let .typeDefinition cmd := statement then
    if cmd.schema == some "pg_catalog" && (cmd.action matches .createComposite _) then
      conditions ++ ["allow_system_table_mods is off for creation of a composite relation in pg_catalog."]
    else conditions
  else conditions

private def supportedLocation (ns : Option Name) : Bool :=
  ns.all fun s => s == "public" || s == "pg_temp" || (TableNamespace.idOK s && unknownSchema s)

def stockScalars : List Name :=
  ["bool","int2","int4","int8","text","varchar","bpchar","char","oid","numeric","float4","float8",
   "timestamp","timestamptz","date","time","timetz","interval","money","inet","point","bit","varbit",
   "uuid","json","jsonb","bytea","xml","int4range","int8range","numrange","tsrange","tstzrange","daterange","int4multirange"]

private def baseRows (n : Name) : List WrittenDomainContract.CatalogType :=
  let coll := if ["text","varchar","bpchar"].contains n then some ⟨"pg_catalog","default"⟩ else none
  let a : TypeDefinitionContract.Id := ⟨"pg_catalog","_" ++ n⟩
  let kind := if n.endsWith "multirange" then "m" else if n.endsWith "range" then "r" else "b"
  [⟨⟨"pg_catalog",n⟩,kind,some a,coll,true⟩,⟨a,"b",none,coll,true⟩]

private def scalarCatalog := stockScalars.flatMap baseRows

/-- A fresh public domain can have the name of a pg_catalog type.
Project the built-in and its companion together so base lookup still
resolves pg_catalog first and public name checks stay schema-specific. -/
private def domainTypes (requested : List Name) :=
  let geometric := ["lseg","path","box","polygon","line","circle"]
  scalarCatalog ++ (geometric.filter fun n =>
    requested.contains n || requested.contains ("_" ++ n)).flatMap baseRows

private def expressionCalls : Nat → Advanced.Expr → List Name
  | fuel+1, .call [n] args => n :: args.flatMap (expressionCalls fuel)
  | fuel+1, .binary _ a b | fuel+1, .concat a b | fuel+1, .subscript a [.index b] =>
    expressionCalls fuel a ++ expressionCalls fuel b
  | fuel+1, .cast a _ => expressionCalls fuel a
  | _, _ => []

private def domainCalls : WrittenDomainClause → List Name
  | .rule r => match r.clause with
    | .check e | .defaultValue e => expressionCalls 128 e
    | _ => []
  | _ => []

private def domainClauseOK : WrittenDomainClause → Bool
  | .rule r => match r.clause with
    | .collate [n] | .collate ["pg_catalog",n] => TableNamespace.idOK n
    | .collate [ns,n] =>
      TableNamespace.idOK ns && TableNamespace.idOK n && (ns == "public" || unknownSchema ns)
    | .collate _ => false
    | _ => true
  | _ => true

/-- Close precisely the requested scalar names and unqualified calls.
A known but unprojected type is never treated as absent. -/
def domainState (d : WrittenDomain) : Option WrittenDomainContract.State := do
  let (ns,n) ← match d.path with
    | [n] => some (none,n)
    | [ns,n] => some (some ns,n)
    | _ => none
  let target := [n,"_" ++ n]
  let requested := match d.edit with
    | .create (.named t) _ => SelectContract.typeNameLabel t.base.name :: target
    | _ => target
  let projected := domainTypes requested
  guard (requested.all fun k => TableNamespace.idOK k &&
    (!catalogNames.contains k || projected.any (·.id.name == k)))
  let altering := (d.edit matches .alter (.nullability _)) && projected.any (·.id.name == n)
  guard (supportedLocation ns || (ns == some "pg_catalog" && (altering ||
    (d.edit matches .create (.named _) []) ||
    (!catalogNames.contains n && !catalogNames.contains ("_" ++ n) &&
      (d.edit matches .create (.named _) [.rule ⟨none,.defaultValue (.literal (.int _)),[]⟩])) ||
    (projected.any (·.id.name == n) && d.edit matches .create (.named _)
      [.rule ⟨none,.check (.isNull (.column none "value" none) true),[]⟩]))))
  let mut names := target
  let mut calls := []
  let mut collations := ["default","C","POSIX"]
  let supported := ["random","array_length","upper","area"]
  match d.edit with
  | .create (.named t) clauses =>
    let name := SelectContract.typeNameLabel t.base.name
    if let .named schema _ := t.base.name.scalarBase then
      guard (schema.all fun s => s == "pg_catalog" || s == "public" || unknownSchema s)
    guard (clauses.all domainClauseOK)
    let requested := clauses.filterMap fun
      | .rule ⟨_,.collate [x],_⟩ | .rule ⟨_,.collate ["pg_catalog",x],_⟩ => some x
      | _ => none
    collations := (collations ++ requested.filter collationNames.contains).eraseDups
    calls := ((clauses.flatMap domainCalls).filter fun f =>
      TableNamespace.idOK f && (!routineNames.contains f || supported.contains f) && !catalogNames.contains f).eraseDups
    names := name :: (names ++ calls)
  | .create .. => none
  | _ => guard (ns != some "pg_temp" && (altering || !catalogNames.contains n))
  let temp := ns == some "pg_temp"
  let spaces := schemas ++ if temp then ["pg_temp"] else []
  return {database := "postgres", actor := "sqlean_test", superuser := true, ownedRoles := roleNames
          schemas := spaces, usableSchemas := spaces, createSchemas := spaces
          creationSchema := some "public", searchPath := ["pg_catalog","public"]
          closedNames := (names ++ projected.map (·.id.name)).eraseDups
          temporarySchema := if temp then some "pg_temp" else none
          closedRoutines := calls, routines := (calls.filter supported.contains).map fun x => ⟨"pg_catalog",x⟩
          stockScalars := true, types := projected, domains := []
          collations := collations.map fun x => ⟨"pg_catalog",x⟩}

abbrev Outcome (α : Type) := Option (Except String α)

inductive Decision (eval : Outcome α) where
  | accept (row : α) (proof : eval = some (.ok row))
  | reject (code : String) (proof : eval = some (.error code))

def decide? (eval : Outcome α) : Option (Decision eval) :=
  match eval with
  | some (.ok row) => some (.accept row rfl)
  | some (.error code) => some (.reject code rfl)
  | none => none

theorem rejection_excludes_row {eval : Outcome α} {code : String}
    (h : eval = some (.error code)) (row : α) : eval ≠ some (.ok row) := by
  simp [h]

/-- Both failures precede evaluation of a domain value. A regclass input
must resolve at CREATE time. A cast used as a field source must have its
target type before any attempt to resolve the field. The domain and its
implicit array can themselves be visible when CHECK is transformed. -/
def domainLookup (d : WrittenDomain) : Option (Except String Unit) := do
  let n ← match d.path with | [n] | ["public",n] => some n | _ => none
  guard (TableNamespace.idOK n && TableNamespace.idOK ("_" ++ n))
  let .create (.named t) [.rule ⟨none,clause,[]⟩] := d.edit | none
  guard (!t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty &&
    t.base.name.inStockCatalog == .int)
  match clause with
  | .defaultValue (.call ["nextval"] [.literal (.text rel)]) =>
    guard (TableNamespace.idOK rel && rel.toList.head?.any (fun c => c.isLower || c == '_') &&
      rel.toList.all (fun c => c.isLower || c.isDigit || c == '_') && !relationNames.contains rel)
    return .error "42P01"
  | .check (.binary _ (.column none "value" none)
      (.fieldSelect (.cast (.literal (.text _)) ⟨.named none ty,[]⟩) _)) =>
    guard (TableNamespace.idOK ty && ty != n && !ty.startsWith "_" && !catalogNames.contains ty)
    return .error "42704"
  | _ => none

def composite (cmd : TypeDefinition) : Option (Except String TypeDefinitionContract.Composite) := do
  -- For ordinary named geometric field types, attribute resolution
  -- succeeds before heap_create enforces allow_system_table_mods.
  if cmd.schema == some "pg_catalog" then
    guard (TableNamespace.idOK cmd.name && TableNamespace.idOK ("_" ++ cmd.name) &&
      !catalogNames.contains cmd.name && !catalogNames.contains ("_" ++ cmd.name) &&
      !relationNames.contains cmd.name)
    let .createComposite [(field,⟨.named ns typ,[]⟩)] := cmd.action | none
    guard (DDLContract.userColumn field && ns.all (· == "pg_catalog") &&
      ["lseg","path","box","polygon","line","circle","point"].contains typ)
    return .error "42501"
  guard (TableNamespace.idOK cmd.name && supportedLocation cmd.schema)
  if cmd.schema.any unknownSchema then return .error "3F000"
  match cmd.action with
  | .alterComposite .. =>
    guard (cmd.schema != some "pg_temp" && (cmd.schema.isSome || !relationNames.contains cmd.name))
    return .error "42P01"
  | .storage .. =>
    guard (cmd.schema != some "pg_temp" && (cmd.schema.isSome || !catalogNames.contains cmd.name))
    return .error "42704"
  | .createComposite fields =>
    guard (cmd.name.utf8ByteSize ≤ 62 && fields.length ≤ 1600 && (fields.map Prod.fst).Nodup)
    let mut slots := []
    for (n,t) in fields do
      guard (TableNamespace.idOK n)
      let raw := SelectContract.typeNameLabel t.name
      if let .named ns _ := t.name.scalarBase then
        guard (ns.all fun s => s == "public" || s == "pg_catalog")
        if ns == some "public" || !catalogNames.contains raw then return .error "42704"
        if raw == "unknown" && !t.name.isArray && t.modifiers.isEmpty && fields.length == 1 then
          return .error "42P16"
      guard (stockScalars.contains raw || !t.name.isArray)
      let .ok typmod := WrittenDomainContract.readModifier t.name.scalarBase t.modifiers | none
      let name := if t.name.isArray then "_" ++ raw else raw
      let collation ← if ["tsvector","tsquery"].contains name && t.modifiers.isEmpty then
          -- Stock text-search values have typcollation = 0.
          some none
        else if ["pg_class","pg_type","pg_proc"].contains name && t.modifiers.isEmpty then
          -- The stock row type may be a field type. OF instead requires
          -- a relation with relkind RELKIND_COMPOSITE_TYPE.
          some none
        else (scalarCatalog.find? (·.id.name == name)).map fun bound => bound.collation.map (·.name)
      let attr : TypeDefinitionContract.Attribute := ⟨n,⟨name,typmod,collation⟩⟩
      slots := some attr :: slots
    return .ok ⟨⟨cmd.schema.getD "public",cmd.name⟩,"sqlean_test",slots.reverse,true⟩
  | _ => none

def enumFailure (cmd : EnumDDL) : Option String := do
  guard (cmd.database.all (· == "postgres") && supportedLocation cmd.schema && TableNamespace.idOK cmd.name)
  if cmd.schema.any unknownSchema then return "3F000"
  match cmd.edit with
  | .create _ => none
  | _ =>
    guard (cmd.schema != some "pg_temp" && (cmd.schema.isSome || !catalogNames.contains cmd.name))
    return "42704"

def enumRejection? (cmd : EnumDDL) : Option { code : String // enumFailure cmd = some code } :=
  match enumFailure cmd with
  | some code => some ⟨code,rfl⟩
  | none => none

private def ownedFailure (id : NominalContract.Identity) (owner : SequenceColumn) : Option String := do
  guard (TableNamespace.idOK owner.table.name && TableNamespace.idOK owner.column)
  let n := owner.table.name
  let ns := owner.table.schema
  -- The sequence has already been installed when OWNED BY resolves its relation.
  if n == id.name && (ns == some id.schema || (ns.isNone &&
      (id.schema == "pg_temp" || !relationNames.contains n))) then return "42809"
  guard (ns.all fun s => s == "pg_catalog" || s == "public")
  if ns == some "public" || !relationNames.contains n then return "42P01"
  -- pg_class and its OID index have different relkinds and therefore
  -- reach different checks before the requested column is resolved.
  if n == "pg_class_oid_index" then return "42809"
  if ["pg_class","pg_type","pg_proc"].contains n then return "55000"
  none

def sequence (cmd : SequenceDDL) : Option (Except String SequenceContract.Row) := do
  let ns := cmd.target.schema
  guard (cmd.create && TableNamespace.idOK cmd.target.name && supportedLocation ns)
  guard (cmd.persistence != .temporary || ns.all (· == "pg_temp"))
  -- Only IF NOT EXISTS looks up the target before processing parameters.
  if cmd.conditional && ns.any unknownSchema then return .error "3F000"
  let temp := cmd.persistence == .temporary || ns == some "pg_temp"
  guard (!temp || cmd.persistence != .unlogged)
  let opts := cmd.options
  if let [.asNamed [n]] := opts then
    guard (TableNamespace.idOK n)
    if !catalogNames.contains n then return .error "42704"
    if n == "text" then return .error "22023"
  if opts matches [.ownedName [_]] then
    if ns.any unknownSchema then return .error "3F000"
    return .error "42601"
  guard (opts.all SequenceContract.regularOption)
  unless (opts.map SequenceContract.optionKey).Nodup do
    guard (opts.all SequenceContract.numberInRange)
    return .error "42601"
  if !opts.all SequenceContract.numberInRange then
    guard (opts.length == 1)
    return .error "22003"
  let params := SequenceContract.parameters none opts
  if !params.legal then return .error "22023"
  if ns.any unknownSchema then return .error "3F000"
  let id : NominalContract.Identity := ⟨if temp then "pg_temp" else "public",cmd.target.name⟩
  if let some (some owner) := SequenceContract.ownedOption opts then return .error (← ownedFailure id owner)
  return .ok ⟨id,"sqlean_test",params,none,false,if temp then .temporary else cmd.persistence⟩

end SQLean.InitialCatalog.Definitions
