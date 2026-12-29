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
  s.closedLargeObjects.Nodup && s.closedLargeObjects.all (· < 2^32) &&
  s.parameterAcls.all (fun p =>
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
  | .named n => do
    if c.names.owners.roles.any (·.name == n) then return some n
    inside (RenameContract.covered c.names "pg_authid" n)
    throw (.sql "42704")

private def oidDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 16

/-- PostgreSQL 16.15 on the pinned 64-bit runtime. Integer tokens have already
been rendered in decimal. For float tokens oidin consumes an unsigned long in
base zero, tests overflow before trailing junk, then checks whether an unsigned
OID or a sign-extended signed int32 could have produced the result. -/
def oid (text : String) : Result Nat := do
  let neg := text.startsWith "-"
  let s := if neg || text.startsWith "+" then (text.drop 1).toString else text
  let (base,body) := if s.toLower.startsWith "0x" then (16,s.toList.drop 2)
    else if s.toLower.startsWith "0b" then (2,s.toList.drop 2)
    else if s.startsWith "0" then (8,s.toList)
    else (10,s.toList)
  let (digits,tail) := body.span (fun c => oidDigit c < base)
  let limit := 2^64
  let value := digits.foldl (fun n c => min limit (n * base + oidDigit c)) 0
  need (value < limit) "22003"
  need (!digits.isEmpty && tail.isEmpty) "22P02"
  let n := if neg && value != 0 then limit - value else value
  need (n < 2^32 || n ≥ limit - 2^31) "22003"
  return n % 2^32

/-- The issuer is checked before the target list. SESSION_USER can differ
from CURRENT_USER after SET ROLE. The first target's existence can also
change the result before a later numeric token is inspected. -/
def firstOidError (cmd : ExtendedPrivileges) : Option String := do
  match cmd.grantor with
  | none | some .currentUser | some .currentRole => pure ()
  | _ => none
  let .largeObjects (raw :: _) := cmd.targets | none
  let .error (.sql code) := oid raw | none
  return code

inductive Subject where
  | object (catalog : Name) (oid : Nat)
  | parameter (name : Name)
  deriving BEq, Repr, Inhabited

/-- Resolution precedes role and privilege checks. REVOKE silently ignores
an absent parameter ACL. GRANT may install a new ACL for a recognized
parameter or a syntactically valid custom name. -/
def parameterTarget (s : State) (edit : PrivilegeEdit) (path : List Name) : Result (Option Subject) := do
  let raw := String.intercalate "." path
  inside (raw.toList.all (·.toNat < 128))
  let n := (s.parameterAliases.lookup raw.toLower).getD raw.toLower
  if s.parameterAcls.any (·.name == n) then return some (.parameter n)
  if edit matches .grant _ then
    need (s.knownParameters.contains n || GucContract.customName n) "42602"
    return some (.parameter n)
  return none

/-- An absent parameter ACL defaults to rights for the bootstrap role.
A stored ACL granting only to that same role gives no other actor rights
without inheritance. Leave delegated grants and other recipients open. -/
def lacksParameterRights (s : State) (c : Catalog) (name : Name) : Bool :=
  c.names.owners.actor != s.bootstrap &&
    c.names.owners.roles.any (fun r => r.name == c.names.owners.actor && !r.superuser) &&
    c.names.owners.roles.any (fun r => r.name == s.bootstrap && !r.inherited) &&
    s.parameterAcls.all (fun p => p.name != name ||
      p.acl.all (fun g => g.grantor == s.bootstrap && g.grantee == some s.bootstrap))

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
      unless objs.any (fun o => o.catalog == "pg_namespace" && o.name == n) do
        inside (RenameContract.covered c.names "pg_namespace" n)
        throw (.sql "3F000")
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
    return (← ps.mapM (parameterTarget s cmd.edit)).filterMap id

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

/-- Resolve in PostgreSQL order. An invalid mask need not be the first error. -/
def bindTargets (s : State) (c : Catalog) (cmd : ExtendedPrivileges) :
    Result (List Subject × List (Option Name)) := do
  if let some issuer := cmd.grantor then
    let r ← role c issuer
    need (r.isSome) "42704"
    need (r == some c.names.owners.actor) "0A000"
  let ids ← subjects s c cmd
  let recipients ← cmd.grantees.mapM (role c)
  return (ids,recipients)

/-- Fold a per-owner ACL edit over the resolved objects. Each step reads
the preceding result, including when a target is named more than once. -/
def updateTargets (s : State) (c : Catalog) (cmd : ExtendedPrivileges) (ids : List Subject)
    (rights : List Name) (write : Name → List Grant → Result (List Grant)) :
    Result (State × Catalog) := do
  let mut objects := c.names.owners.objects
  let mut params := s.parameterAcls
  for id in ids do
    match id with
    | .object cat n =>
      let some old := objects.find? (fun o => o.catalog == cat && o.oid == n) | throw .outside
      let next ← write old.owner (old.acl.getD (baseline old.owner cmd.targets))
      objects := objects.map (fun row => if row.catalog == cat && row.oid == n then {row with acl := some next} else row)
    | .parameter name =>
      if !rights.isEmpty then need (!lacksParameterRights s c name) "42501"
      let init := baseline s.bootstrap cmd.targets
      let prior := params.find? (·.name == name)
      let next ← write s.bootstrap ((prior.map ParameterAcl.acl).getD init)
      if DefaultPrivilegeContract.sameSet next init then params := params.filter (·.name != name)
      else if prior.isSome then params := params.map fun x => if x.name == name then ⟨name,next⟩ else x
      else params := params ++ [⟨name,next⟩]
  return ({s with parameterAcls := params}, {c with names := {c.names with owners := {c.names.owners with objects}}})

def apply (s : State) (c : Catalog) (cmd : ExtendedPrivileges) : Result (State × Catalog) := do
  let (ids,recipients) ← bindTargets s c cmd
  let rights ← requested cmd
  updateTargets s c cmd ids rights fun owner acl => editAcl c owner acl cmd.edit rights recipients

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

theorem firstOidError_excludes_certificate (cmd : ExtendedPrivileges)
    (err : firstOidError cmd = some code) (cert : Certificate (some s) (some c) cmd) : False := by
  apply sqlstate_excludes_certificate s c cmd code _ cert
  rcases cmd with ⟨edit,rights,targets,users,issuer⟩
  cases issuer <;> (try rename_i r; cases r) <;> simp [firstOidError] at err
  all_goals
    cases targets <;> try contradiction
    rename_i raw
    cases raw with
    | nil => simp at err
    | cons x xs =>
      cases h : oid x with
      | ok n => simp [h] at err
      | error e =>
        cases e with
        | outside => simp [h] at err
        | sql state =>
          simp [h] at err
          subst state
          simp [apply,bindTargets,subjects,role,need,List.mapM_cons,h] <;> rfl

theorem first_parameter_excludes_certificate
    (err : parameterTarget s edit path = .error (.sql code))
    (cert : Certificate (some s) (some c)
      ⟨edit,rights,.parameters (path :: rest),recipients,none⟩) : False := by
  apply sqlstate_excludes_certificate s c _ code _ cert
  simp [apply,bindTargets,subjects,List.mapM_cons,err] <;> rfl

end SQLean.ExtendedPrivilegeContract
