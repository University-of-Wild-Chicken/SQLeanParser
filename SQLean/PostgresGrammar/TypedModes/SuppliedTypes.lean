import SQLean.PostgresGrammar.TypedModes.Initial

/-! Namespace search for raw TypeName fragments. An empty table list is
insufficient evidence of an absent type. A complete list of schema names
and a complete inventory of types within one schema are separate facts. -/
namespace SQLean.PostgresGrammar.TypedModes.SuppliedTypes
open Advanced

inductive Result where
  | rejected (state : String)
  | stock (oid : Nat) (setOf : Bool)
  | enumType (id : NominalContract.Identity) (array setOf : Bool)
  deriving Repr

def qualified (q : List Name) (t : ObjectTypeName) : Bool :=
  q.length > 1 && (t.base.name matches .named (some _) _)

/-- These formation errors precede all potentially user-defined lookups.
Grammar-selected BIT and NUMERIC refer directly to pg_catalog. -/
def formation : RoutineTargetType → Bool
  | .modified t args ns =>
    qualified ns t || (ns.isEmpty && [TypeName.bit,.varbit,.numeric].contains t.base.name &&
      (args.head? matches some .setToDefault))
  | _ => false

def consistent (s : NominalContract.Snapshot) (schemas : Option (List Name)) : Bool :=
  s.database.all NominalContract.nameOK &&
  schemas.all (fun names =>
    names.eraseDups == names && names.all NominalContract.nameOK &&
    (s.searchPath ++ s.closedNamespaces ++ s.enums.map (·.id.schema) ++
      s.relations.map (·.schema) ++ s.otherTypes.map (·.schema)).all names.contains)

/-- Search stops at any earlier incompletely described namespace or
opaque type. The stock pg_catalog inventory supplements declared objects.
User-created enum array names and row types must be included in the
supplied inventory when relevant to lookup. -/
def search (s : NominalContract.Snapshot) (t : ObjectTypeName)
    (n : Name) (args : List Advanced.Expr) : List Name → Option Result
  | [] => some (.rejected "42704")
  | ns :: rest => do
    guard (s.closedNamespaces.contains ns)
    let id : NominalContract.Identity := ⟨ns,n⟩
    guard (!s.otherTypes.contains id && !s.relations.contains id)
    let stock := ns == "pg_catalog" && InitialCatalog.catalogNames.contains n
    if s.enums.any (·.id == id) then
      guard (!stock)
      if !args.isEmpty || !t.base.modifiers.isEmpty then return .rejected "42601"
      return .enumType id (t.arrayKeyword || !t.bounds.isEmpty) t.setOf
    if stock then
      guard (args.isEmpty && t.base.modifiers.isEmpty && t.bounds.isEmpty && !t.arrayKeyword)
      return .stock (← Initial.kind? n) t.setOf
    guard (ns != "information_schema" || !InitialCatalog.informationSchemaNames.contains n)
    search s t n args rest

def named (s : NominalContract.Snapshot) (schemas : Option (List Name)) (t : ObjectTypeName)
    (qualifiers : List Name) (args : List Advanced.Expr) : Option Result := do
  let (ns,n) ← lookupSpelling? t.base.name
  guard (Initial.nameOK n && ns.all Initial.nameOK && qualifiers.all Initial.nameOK)
  if let [db] := qualifiers then
    guard ns.isSome
    if db != (← s.database) then return .rejected "0A000"
  else guard qualifiers.isEmpty
  if let some schema := ns then
    guard (schema != "pg_temp" && !schema.startsWith "pg_temp_" && !schema.startsWith "pg_toast_temp_")
    if schemas.any (fun names => !names.contains schema) then return .rejected "3F000"
  search s t n args (ns.map List.singleton |>.getD s.searchPath)

def lookup (s : NominalContract.Snapshot) (schemas : Option (List Name)) :
    RoutineTargetType → Option Result
  | .named t => named s schemas t [] []
  | .modified t args ns => named s schemas t ns args
  | _ => none

inductive Resolution (ctx : Context) (t : RoutineTargetType) : Result → Prop where
  | malformed (shape : formation t = true) : Resolution ctx t (.rejected "42601")
  | supplied (catalog : ctx.typeCatalog = some s) (tables : ctx.catalog.any List.isEmpty = true)
      (explicit : ctx.initialTypes = false)
      (valid : NominalContract.WellFormed s)
      (schemas : consistent s ctx.typeNamespaces = true)
      (resolved : lookup s ctx.typeNamespaces t = some out) : Resolution ctx t out

def decide? (ctx : Context) (t : RoutineTargetType) :
    Option {out // Resolution ctx t out} := do
  if malformed : formation t = true then return ⟨_,.malformed malformed⟩
  match h : ctx.typeCatalog with
  | some s =>
    if facts : ctx.catalog.any List.isEmpty = true ∧ ctx.initialTypes = false ∧
        NominalContract.WellFormed s ∧ consistent s ctx.typeNamespaces = true then
      match result : lookup s ctx.typeNamespaces t with
      | some _ => return ⟨_,.supplied h facts.1 facts.2.1 facts.2.2.1 facts.2.2.2 result⟩
      | _ => none
    else none
  | _ => none

end SQLean.PostgresGrammar.TypedModes.SuppliedTypes
