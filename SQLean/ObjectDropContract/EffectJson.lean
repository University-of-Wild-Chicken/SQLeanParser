import SQLean.ObjectDropContract.Effect
import SQLean.ObjectDropContract.Checker
import SQLean.ObjectDropContract.NominalJson
import SQLean.InitialCatalog.Objects

namespace SQLean.ObjectDropContract.Effect
open Advanced SelectContract
open Lean (Json toJson)

/-- An ordered request preserves qualification and duplicates. Only the
example graph below normalizes the paths to concrete object identities. -/
structure Request where
  catalog : String
  paths : List (List Name)
  namespaced : Bool
  domain : Bool := false
  deriving Repr

private def userSchema (s : Name) : Bool :=
  TableNamespace.idOK s && !s.startsWith "pg_" && s != "information_schema"

private def typePath? : RoutineTargetType → Option (List Name)
  | .named t => do
    guard (!t.setOf && t.base.modifiers.isEmpty)
    let .named ns n := t.lookupType.name | none
    guard (TableNamespace.idOK n)
    match ns with
    | none => guard (!InitialCatalog.catalogNames.contains n)
    | some s => guard (userSchema s)
    return ns.toList ++ [n]
  | _ => none

private def ordinaryName (k : LabelNamedKind) (namespaced : Bool) : List Name → Bool
  | [n] => InitialCatalog.Objects.freshName k n && (k != .schema || userSchema n)
  | [s,n] => namespaced && userSchema s && TableNamespace.idOK n
  | _ => false

def request? (cmd : ObjectRemoval) : Option Request := do
  match cmd.targets with
  | .types domain refs => return ⟨"pg_type", ← refs.mapM typePath?, true, domain⟩
  | .extensions ns =>
    let ps := ns.map List.singleton
    guard (ps.all (ordinaryName .extension false))
    return ⟨"pg_extension", ps, false, false⟩
  | .named k ps =>
    let namespaced ← k.dropScope?
    guard (ps.all (ordinaryName k namespaced))
    return ⟨SecurityLabelContract.catalogOf k, ps, namespaced, false⟩
  | .relations .. | .attached .. => none

private def role (n : Name) (admin : Bool) : ObjectOwnerContract.Role :=
  ⟨n,admin,false,false,false,[],[]⟩

/-- Project only the required names and isolated dependency components.
The catalogs are witnesses for the proof, never a default input state. -/
private def witness (r : Request) (authorized : Bool) : State :=
  let identities := (r.paths.map fun p =>
    (if r.namespaced then some (p.reverse[1]?.getD "public") else none,
     p.getLast?.getD "")).eraseDups
  let spaces := (identities.filterMap Prod.fst).eraseDups
  let kind := if r.catalog == "pg_collation" then "c"
    else if r.catalog == "pg_type" then (if r.domain then "d" else "e") else ""
  let roots : List Object := identities.mapIdx fun i key =>
    { (default : Object) with
      catalog := r.catalog, oid := 16384 + i, schema := key.1,
      name := key.2, owner := "owner", kind }
  let schemas : List Object := spaces.mapIdx fun i n =>
    { (default : Object) with
      catalog := "pg_namespace", oid := 16384 + roots.length + i,
      name := n, owner := "owner" }
  let objects := roots ++ schemas
  let keys := (objects.map fun o => (o.catalog, o.name)).eraseDups
  let actor := if authorized then "owner" else "guest"
  let owners : ObjectOwnerContract.State :=
    {database := "postgres", actor, sessionUser := actor, roles := [role "owner" true,role "guest" false],
     searchPath := spaces.filter (· == "public"), usableSchemas := spaces, objects,
     closedNames? := some keys}
  {graph := {names := ⟨owners,[],[],[]⟩, temporarySchema := none, closed := roots.map RoutineDropContract.objAddr,
             columns := [], additional := [], dependencies := [], pinned := []},
   closedNames := keys, databaseEncoding := some 6,
   collationEncodings := if r.catalog == "pg_collation" then roots.map (fun o => (o.oid,6)) else []}

structure Checked (cmd : ObjectRemoval) where
  request : Request
  exactRequest : request? cmd = some request
  plan : Plan cmd

/-- A certificate for a live deletion and a legal counterexample to
unconditional deletion. In particular, IF EXISTS never bypasses authorization. -/
def check? (cmd : ObjectRemoval) : Option (Checked cmd) := do
  let ⟨r,exactRequest⟩ ← (request? cmd).attach
  let yes := witness r true
  let no := witness r false
  let .ok cert := ObjectDropContract.check (some yes) cmd | none
  if ordinary : concurrent? cmd = none then
    if live : cert.output.targets.reduceOption ≠ [] then
      if legalNo : legal no then
        match denied : transition no cmd with
        | .error (.sql "42501") =>
          return ⟨r,exactRequest,⟨ordinary,⟨yes,cert,live⟩,⟨no,"42501",legalNo,denied⟩⟩⟩
        | _ => none
      else none
    else none
  else none

def conditions := [
  "Writable PostgreSQL 16.15 with stable search path, schema visibility, ownership and complete dependency information for the affected objects. No intervening event triggers or concurrent catalog changes.",
  "Resolve each name and check authority in the original state. IF EXISTS skips only missing targets. When every target is absent the catalog stays unchanged.",
  "A live deletion requires an unpinned closed component, permitted ownership and dependency edges under RESTRICT or CASCADE, and a legal successor. The caller must provide the actual inventory before applying this effect."]

def Checked.json (e : Checked cmd) : Json :=
  Json.mkObj [("kind","conditional-object-removal"),("catalog",toJson e.request.catalog),
    ("paths",toJson e.request.paths),("domain",toJson e.request.domain),
    ("ifExists",toJson cmd.ifExists),("cascade",toJson cmd.cascade),
    ("whenAbsent",toJson (if cmd.ifExists then "skip" else "excluded")),
    ("whenPresent","resolve-authorize-delete"),("allSkipped","unchanged"),
    ("dependencies",toJson (if cmd.cascade then "cascade" else "restrict")),
    ("survivors","preserve-order-and-revalidate")]

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return obj.get? "tables" == some (Json.arr #[]) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def Evidence (cmd : ObjectRemoval) (tabs : Catalog) :
    Option NominalContract.Snapshot → Option State → Type
  | _, some s => Certificate (some s) cmd
  | some inventory, none => Subtype (fun _ : Nominal.Decision inventory tabs cmd => cmd.ifExists = true)
  | none, none => Checked cmd

def missingType : Diagnostic :=
  ⟨"postgresql.42704","The requested type is absent from the closed type inventory"⟩

def check (cmd : ObjectRemoval) (tabs : Catalog) (fuel : Nat) (standalone : Bool) :
    (snap : Option NominalContract.Snapshot) → (st : Option State) → Except Failure (Evidence cmd tabs snap st)
  | _, some s => ObjectDropContract.check (some s) cmd fuel
  | some inventory, none => do
    if fuel == 0 then throw exhausted
    if standalone then
      if let some proof := Nominal.inspectSnapshot? inventory tabs cmd then
        if guarded : cmd.ifExists then return ⟨proof,guarded⟩
        throw (.invalid missingType)
    let unexpected ← ObjectDropContract.check none cmd fuel
    nomatch unexpected.supplied
  | none, none => do
    if fuel == 0 then throw exhausted
    if standalone && tabs.isEmpty then
      if let some proof := check? cmd then return proof
    let unexpected ← ObjectDropContract.check none cmd fuel
    nomatch unexpected.supplied

end SQLean.ObjectDropContract.Effect
