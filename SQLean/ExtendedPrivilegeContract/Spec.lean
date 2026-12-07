import SQLean.RoutineDropContract.Spec
import SQLean.DefaultPrivilegeContract.Spec
import SQLean.GucContract.Spec

namespace SQLean.ExtendedPrivilegeContract
open Advanced
abbrev Issue := RenameContract.Issue
abbrev Result := RenameContract.Result
abbrev Grant := ObjectOwnerContract.Grant
abbrev Object := ObjectOwnerContract.Object
abbrev Catalog := RoutineDropContract.State

def profileName := "sqlean-pg16-routine-lo-parameter-privileges-v0.1"

structure ParameterAcl where
  name : Name
  acl : List Grant
  deriving Repr, BEq, Inhabited

structure State where
  bootstrap : Name
  knownParameters : List Name
  parameterAliases : List (Name × Name)
  parameterAcls : List ParameterAcl
  closedRoutineNames : List Name
  completeRoutineSchemas : List Name
  closedLargeObjects : List Nat
  deriving Repr, BEq, Inhabited

def legal (s : State) (c : Catalog) :=
  let roles := c.names.owners.roles.map (·.name)
  RoutineDropContract.legal c && roles.contains s.bootstrap && s.knownParameters.Nodup &&
  (s.parameterAliases.map Prod.fst).Nodup && s.parameterAliases.all (fun (_,v) => s.knownParameters.contains v) &&
  (s.parameterAcls.map ParameterAcl.name).Nodup && s.closedRoutineNames.Nodup && s.completeRoutineSchemas.Nodup &&
  s.closedLargeObjects.Nodup && s.parameterAcls.all (fun p =>
    p.name == p.name.toLower && (p.acl.map (fun g => (g.grantor,g.grantee,g.privilege))).Nodup &&
    p.acl.all (fun g => roles.contains g.grantor && g.grantee.all roles.contains &&
      ["SET","ALTER SYSTEM"].contains g.privilege && (!g.grantable || g.grantee.isSome)))

private def need (b : Bool) (code : String) : Result Unit := unless b do throw (.sql code)
private def inside (b : Bool) : Result Unit := unless b do throw .outside

def mask : ExtendedPrivilegeTargets → List Name
  | .routines .. | .routinesInSchemas .. => ["EXECUTE"]
  | .largeObjects _ => ["SELECT","UPDATE"]
  | .parameters _ => ["SET","ALTER SYSTEM"]

def requested (c : ExtendedPrivileges) : Result (List Name) := do
  let allowed := mask c.targets
  match c.privileges with
  | .all columns => need columns.isEmpty "0LP01"; return allowed
  | .listed xs =>
    let mut out := []
    for x in xs do
      need x.columns.isEmpty "0LP01"
      -- C's strcmp is case-sensitive, including explicitly quoted privilege names.
      need (["select","insert","update","delete","truncate","references","trigger","execute","usage",
             "create","temporary","temp","connect","set","alter system","rule"].contains x.name) "42601"
      if x.name != "rule" then
        let n := x.name.toUpper
        need (allowed.contains n) "0LP01"
        out := out ++ [n]
    return out.eraseDups

def role (c : Catalog) : SchemaRole → Result (Option Name)
  | .publicRole => pure none
  | .currentRole | .currentUser => pure (some c.names.owners.actor)
  | .sessionUser => pure (some c.names.owners.sessionUser)
  | .named n => do need (c.names.owners.roles.any (·.name == n)) "42704"; return some n

def oid (text : String) : Result Nat := do
  -- Bison reduces NumericOnly with the scanner's numeric spelling. OID input
  -- accepts decimal signed int32 negatives and the complete unsigned range.
  let some z := text.toInt? | throw (.sql "22P02")
  inside (text == toString z || text == "-0")
  need (z >= -(2^31) && z < 2^32) "22003"
  return (z % (2^32)).toNat

inductive Subject where
  | object (catalog : Name) (oid : Nat)
  | parameter (name : Name)
  deriving BEq, Repr, Inhabited

def subjects (s : State) (c : Catalog) (cmd : ExtendedPrivileges) : Result (List Subject) := do
  let objs := c.names.owners.objects
  match cmd.targets with
  | .routines k ids =>
    need (ids.all (·.indirection.isEmpty)) "42601"
    ids.mapM fun t => do
      inside (t.path.getLast?.any s.closedRoutineNames.contains)
      let o ← RoutineDropContract.lookupRoutine c k t
      return .object "pg_proc" o.oid
  | .routinesInSchemas k ns =>
    for n in ns do
      need (objs.any (fun o => o.catalog == "pg_namespace" && o.name == n)) "3F000"
      need (c.names.owners.usableSchemas.contains n) "42501"
      inside (s.completeRoutineSchemas.contains n)
    return (objs.filter (fun o => o.catalog == "pg_proc" && o.schema.any ns.contains &&
      (k == .routine || (k == .procedure) == (o.kind == "p")))).map (fun o => .object "pg_proc" o.oid)
  | .largeObjects ids =>
    ids.mapM fun raw => do
      let n ← oid raw
      inside (s.closedLargeObjects.contains n)
      need (objs.any (fun o => o.catalog == "pg_largeobject" && o.oid == n)) "42704"
      return .object "pg_largeobject" n
  | .parameters ps =>
    let mut out := []
    for path in ps do
      let raw := String.intercalate "." path
      inside (raw.toList.all (·.toNat < 128))
      let n := (s.parameterAliases.lookup raw.toLower).getD raw.toLower
      if s.parameterAcls.any (·.name == n) then out := out ++ [.parameter n]
      else if cmd.edit matches .grant _ then
        need (s.knownParameters.contains n || GucContract.customName n) "42602"
        out := out ++ [.parameter n]
    return out

def baseline (owner : Name) (t : ExtendedPrivilegeTargets) : List Grant :=
  (mask t).map (fun n => ⟨owner,some owner,n,false⟩) ++
    (if t matches .routines .. | .routinesInSchemas .. then [⟨owner,none,"EXECUTE",false⟩] else [])

def editAcl (c : Catalog) (owner : Name) (acl : List Grant) (edit : PrivilegeEdit)
    (ns : List Name) (recipients : List (Option Name)) : Result (List Grant) := do
  let user := c.names.owners.actor
  inside (owner == user || c.names.owners.roles.any (fun r => r.name == user && r.superuser))
  -- Restrict to direct grants. A delegated grantor may retain parallel paths,
  -- and REVOKE CASCADE must then walk its outgoing grant-option dependencies.
  inside (acl.all (·.grantor == owner))
  need (edit != .grant true || !recipients.contains none) "0LP01"
  let xs := acl.map (fun g => DefaultPrivilegeContract.Right.mk g.grantee g.privilege g.grantable)
  let ys := recipients.foldl (fun rights r => ns.foldl (fun a n => DefaultPrivilegeContract.applyRight edit a r n) rights) xs
  return ys.map (fun g => ⟨owner,g.grantee,g.privilege,g.grantable⟩)

def apply (s : State) (c : Catalog) (cmd : ExtendedPrivileges) : Result (State × Catalog) := do
  if let some issuer := cmd.grantor then
    let r ← role c issuer
    need (r.isSome) "0A000"
    need (r == some c.names.owners.actor) "0A000"
  let ids ← subjects s c cmd
  let recipients ← cmd.grantees.mapM (role c)
  let rights ← requested cmd
  let mut objects := c.names.owners.objects
  let mut params := s.parameterAcls
  for id in ids do
    match id with
    | .object cat n =>
      let some old := objects.find? (fun o => o.catalog == cat && o.oid == n) | throw .outside
      let next ← editAcl c old.owner (old.acl.getD (baseline old.owner cmd.targets)) cmd.edit rights recipients
      objects := objects.map (fun row => if row.catalog == cat && row.oid == n then {row with acl := some next} else row)
    | .parameter name =>
      let init := baseline s.bootstrap cmd.targets
      let prior := params.find? (·.name == name)
      let next ← editAcl c s.bootstrap ((prior.map ParameterAcl.acl).getD init) cmd.edit rights recipients
      if DefaultPrivilegeContract.sameSet next init then params := params.filter (·.name != name)
      else if prior.isSome then params := params.map fun x => if x.name == name then ⟨name,next⟩ else x
      else params := params ++ [⟨name,next⟩]
  return ({s with parameterAcls := params}, {c with names := {c.names with owners := {c.names.owners with objects}}})

structure Certificate (context : Option State) (objects : Option Catalog) (cmd : ExtendedPrivileges) where
  before : State
  catalog : Catalog
  supplied : context = some before ∧ objects = some catalog
  input : legal before catalog = true
  after : State
  afterCatalog : Catalog
  step : apply before catalog cmd = .ok (after,afterCatalog)
  output : legal after afterCatalog = true

theorem sqlstate_excludes_certificate (s : State) (c : Catalog) (cmd : ExtendedPrivileges) (code : String)
    (err : apply s c cmd = .error (.sql code)) (cert : Certificate (some s) (some c) cmd) : False := by
  have hs := Option.some.inj cert.supplied.1
  have hc := Option.some.inj cert.supplied.2
  have pairs : (s,c) = (cert.before,cert.catalog) := Prod.ext hs hc
  have equal := congrArg (fun sc : State × Catalog => apply sc.1 sc.2 cmd) pairs
  have impossible := err.symm.trans (equal.trans cert.step)
  contradiction

end SQLean.ExtendedPrivilegeContract
