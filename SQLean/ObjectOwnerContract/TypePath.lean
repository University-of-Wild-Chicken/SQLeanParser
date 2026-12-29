import SQLean.PostgresGrammar.TypedModes.NamespaceTypes
import SQLean.PostgresGrammar.TypedModes.OwnerTypes
import SQLean.CatalogObjectContract.Lookup
import SQLean.DDLContract.SchemaCreate

/-! A complete list of names and a partial list of object identities
can jointly settle one lookup. The inferred fact is local to the path
and to this statement. No closure key is written back to the caller. -/
namespace SQLean.ObjectOwnerContract.TypePath
open Advanced PostgresGrammar.TypedModes

structure Inventory where
  names : TableNamespace.State
  owners : State

def inventory? (source : String) : Option Inventory := do
  let fields ← (Lean.Json.parse source >>= Lean.Json.getObj?).toOption
  guard (fields.contains "tableNamespace")
  let some names ← (DDLContract.SchemaCreate.decode source).toOption | none
  let owners ← CatalogObjectContract.Lookup.typeOwner?
    (Lean.Json.obj (fields.erase "tableNamespace")).compress
  guard (TableNamespace.wellFormed names && names.searchPath == owners.searchPath)
  return ⟨names,owners⟩

def rows (s : State) (n ns : Name) : List Object :=
  s.objects.filter fun o => o.catalog == "pg_type" && o.schema == some ns && o.name == n

/-- A name-only hit blocks later namespaces even if the matching row
was omitted. A second row in the same namespace is inconsistent. -/
inductive Scan (i : Inventory) (n : Name) : List Name → Prop where
  | empty : Scan i n []
  | skip (vacant : NamespaceTypes.absent i.names n ns = true)
      (omitted : rows i.owners n ns = []) (tail : Scan i n rest) : Scan i n (ns :: rest)
  | stop (known : i.names.types.contains (ns,n) = true)
      (one : rows i.owners n ns = [o]) : Scan i n (ns :: rest)

def scan? (i : Inventory) (n : Name) : (path : List Name) → Option (PLift (Scan i n path))
  | [] => some ⟨.empty⟩
  | ns :: rest => do
    match eq : rows i.owners n ns with
    | [] =>
      if vacant : NamespaceTypes.absent i.names n ns then
        let ⟨tail⟩ ← scan? i n rest
        return ⟨.skip vacant eq tail⟩
      none
    | [_] =>
      if present : i.names.types.contains (ns,n) then return ⟨.stop present eq⟩
      none
    | _ => none

/-- A full catalog may add unobserved pg_type rows. Known rows are
unique on (namespace, name) and omitted names stay absent. -/
structure Extends (i : Inventory) (s : State) : Prop where
  path : s.searchPath = i.owners.searchPath
  database : s.database = i.owners.database
  usable : s.usableSchemas = i.owners.usableSchemas
  complete : ∀ ns n, NamespaceTypes.absent i.names n ns = true → rows s n ns = []
  unique : ∀ ns n o, i.names.types.contains (ns,n) = true →
    rows i.owners n ns = [o] → rows s n ns = [o]

def first (s : State) (n : Name) (scopes : List Name) :=
  (scopes.map (rows s n)).find? (!·.isEmpty)

theorem Scan.stable (cert : Scan i n scopes) (h : Extends i s) :
    first s n scopes = first i.owners n scopes := by
  induction cert with
  | empty => rfl
  | skip vacant omitted _ ih => simpa [first,omitted,h.complete _ _ vacant] using ih
  | stop known one => simp [first,one,h.unique _ _ _ known one]

/-- Only the lookup issued for this spelling will use this projection. -/
def project (i : Inventory) (n : Name) : State :=
  {i.owners with closedNames? := some (("pg_type",n) :: (i.owners.closedNames?.getD []).erase ("pg_type",n))}

inductive Route (i : Inventory) (n : Name) : List Name → List Name → Prop where
  | plain : Route i n [n] i.owners.searchPath
  | qualified (usable : i.owners.usableSchemas.contains ns = true) : Route i n [ns,n] [ns]
  | localDb (usable : i.owners.usableSchemas.contains ns = true) :
      Route i n [i.owners.database,ns,n] [ns]

private def selected (s : State) (path : List Name) :=
  lookup s "pg_type" true path (fun _ => true)

private def single : Option (List Object) → Option Object
  | some [o] => some o
  | _ => none

private theorem select_eq (s : State) (n : Name) (scopes : List Name) :
    (do
      let [o] ← ((scopes.map some).map fun ns => s.objects.filter fun o =>
        o.catalog == "pg_type" && o.schema == ns && o.name == n && true).find? (!·.isEmpty) | none
      some o) = single (first s n scopes) := by
  simp only [List.map_map,Function.comp_def,Bool.and_true]
  unfold first rows
  generalize List.find? _ _ = v
  cases v with
  | none => rfl
  | some l => cases l with
    | nil => rfl
    | cons _ xs => cases xs <;> rfl

theorem Route.selected_eq (r : Route i n path scopes)
    (search : s.searchPath = i.owners.searchPath) (db : s.database = i.owners.database)
    (ok : s.usableSchemas = i.owners.usableSchemas) :
    selected s path = single (first s n scopes) := by
  cases r with
  | plain => rw [← search]; exact select_eq s _ _
  | qualified usable =>
    have yn := ok.symm ▸ usable
    simp only [selected,lookup,yn,Bool.true_and,guard,ite_true,
      Option.pure_def]
    exact select_eq s n [_]
  | localDb usable =>
    have yn := ok.symm ▸ usable
    simp only [selected,lookup,db,beq_self_eq_true,yn,Bool.true_and,guard,ite_true,
      Option.pure_def]
    exact select_eq s n [_]

structure Bound (i : Inventory) (path : List Name) where
  name : Name
  scopes : List Name
  route : Route i name path scopes
  scanned : Scan i name scopes
  consistent : legal (project i name) = true

/-- The projected address (or absence) is invariant under all agreeing
completions, even when a later shadowed row is missing. -/
theorem Bound.stable (r : Bound i path) (h : Extends i s) :
    lookup s "pg_type" true path (fun _ => true) =
    lookup (project i r.name) "pg_type" true path (fun _ => true) := by
  exact (r.route.selected_eq h.path h.database h.usable).trans
    ((congrArg single (r.scanned.stable h)).trans
      (r.route.selected_eq (s := project i r.name) rfl rfl rfl).symm)

private theorem Route.checked (r : Route i n path scopes)
    (search : s.searchPath = i.owners.searchPath) (db : s.database = i.owners.database)
    (ok : s.usableSchemas = i.owners.usableSchemas) :
    checkedScopes s true path = .ok (scopes.map some,n) := by
  cases r with
  | plain => simp [checkedScopes, search, pure, Except.pure]
  | qualified usable => simp [checkedScopes, ok, List.contains_iff_mem.mp usable, pure, Except.pure]
  | localDb usable => simp [checkedScopes, db, ok, List.contains_iff_mem.mp usable, pure, Except.pure]

/-- In a completed inventory the original closed lookup therefore
returns the same object or the same missing-type diagnostic. -/
theorem Bound.lookup_agrees (r : Bound i path) (h : Extends i s)
    (full : closed s "pg_type" r.name = true) :
    closedObject s "pg_type" true path = closedObject (project i r.name) "pg_type" true path := by
  have registered : closed (project i r.name) "pg_type" r.name = true := by simp [closed, project]
  simp [closedObject, r.route.checked h.path h.database h.usable,
    r.route.checked (s := project i r.name) rfl rfl rfl, full, registered, r.stable h, bind, Except.bind]

private def certify? (i : Inventory) (n : Name) (scopes : List Name)
    (route : Route i n path scopes) : Option (Bound i path) := do
  guard (TableNamespace.idOK n && scopes.all i.names.searchPath.contains)
  let ⟨proof⟩ ← scan? i n scopes
  if ok : legal (project i n) then return ⟨n,scopes,route,proof,ok⟩
  none

def bind? (i : Inventory) : (path : List Name) → Option (Bound i path)
  | [n] => certify? i n _ .plain
  | [ns,n] => do
    if h : i.owners.usableSchemas.contains ns then return ← certify? i n _ (.qualified h)
    none
  | [db,ns,n] => do
    if h : db = i.owners.database then
      if ok : i.owners.usableSchemas.contains ns then
        return ← h.symm ▸ certify? i n _ (.localDb ok)
    none
  | _ => none

def forType? (i : Inventory) (p : OwnerTypes.Plan) : Option State := do
  let b ← bind? i (← OwnerTypes.path? p)
  return project i b.name

def forCommand? (source : String) (cmd : AlterOwner) : Option State := do
  let .typeName _ path := cmd.target | none
  let i ← inventory? source
  let b ← bind? i path
  let s := project i b.name
  if let some o := selected s path then
    guard (o.oid ≥ 16384 && ["c","d","e","r","m"].contains o.kind &&
      o.schema.all (fun ns => !ns.startsWith "pg_" && ns != "information_schema"))
    if ["d","e"].contains o.kind then
      let a ← OwnerTypes.array? s o
      guard (a.owner == o.owner && i.names.types.contains (a.schema.getD "",a.name))
  return s

/-- Project just this path into the existing address checker. The
comment is a description patch. It cannot close names in future queries. -/
def commentInput (s : State) : String :=
  (Lean.Json.mkObj [("tables",.arr #[]),("objectOwners",Lean.toJson s)]).compress

def commentPath? (cmd : CatalogObjectCommand) : Option (List Name) := do
  let .comment (.typeName _ (.named t)) _ := cmd | none
  let .named ns n := t.base.name | none
  guard (t.base.modifierValues.isEmpty && !t.setOf)
  return ns.toList ++ [n]

structure Comment (source : String) (cmd : CatalogObjectCommand) where
  inventory : Inventory
  supplied : inventory? source = some inventory
  path : List Name
  spelling : commentPath? cmd = some path
  bound : Bound inventory path
  checked : CatalogObjectContract.Lookup.Checked (commentInput (project inventory bound.name)) cmd

def comment? (source : String) (cmd : CatalogObjectCommand) : Option (Comment source cmd) := do
  let ⟨path,sp⟩ ← (commentPath? cmd).attach
  let ⟨inv,h⟩ ← (inventory? source).attach
  let b ← bind? inv path
  let s := project inv b.name
  if let some o := selected s path then
    guard (["d","e","r","m","c"].contains o.kind && !o.implicitArray)
  let c ← CatalogObjectContract.Lookup.inspect? (commentInput s) cmd
  return ⟨inv,h,path,sp,b,c⟩

def conditions := [
  "The namespace list covers every type on the effective search path, including pg_catalog. The owner inventory refers to the same session and its registered rows, array links, roles and ACLs are accurate.",
  "Only the first visible type is resolved. Later schemas need no object identities for this name."]

end SQLean.ObjectOwnerContract.TypePath
