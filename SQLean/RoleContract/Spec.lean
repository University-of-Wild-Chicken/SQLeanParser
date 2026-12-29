import SQLean.RoleContract.Settings
import SQLean.RoleContract.MembershipGraph
import SQLean.RoleSyntax
import SQLean.SchemaContract.Spec

namespace SQLean.RoleContract
open Advanced
def profileName := "sqlean-pg16-role-ddl-v0.1"

/-- The caller supplies effective ADMIN on the target and whether it is free of
all shared dependencies and memberships. A false dropClear records no such assurance. -/
structure Entry where
  name : Name
  flags : List RoleFlag
  admin : Bool
  dropClear : Bool
  passwordFree : Bool
  connectionLimit : Option Int := none
  /-- Unobserved, SQL NULL, or a UTC timestamp (including infinities). -/
  validUntil : Option (Option String) := none
  deriving Repr, BEq, DecidableEq

structure Catalog where
  bootstrap : Name
  entries : List Entry
  memberships : Option MembershipGraph := none
  settings : Option Settings := none
  /-- Effective session createrole_self_grant INHERIT and SET flags. -/
  selfGrant : Option (Bool × Bool) := none
  deriving Repr, BEq, DecidableEq

structure State where
  schema : SchemaContract.Context
  roles : Catalog
  deriving Repr, BEq, DecidableEq

def State.lookup (s : State) (name : Name) := s.roles.entries.find? (·.name == name)

def projected (s : State) (actor : Entry) (g : MembershipGraph) : State :=
  let super := actor.flags.contains .superuser
  let inheritRoles := g.closure actor.name (·.inheritRole)
  let setRoles := g.closure actor.name (·.setRole)
  let canSet := fun role => super || setRoles.contains role
  let settable := s.schema.settableRoles.filter canSet ++ s.schema.roles.filter (fun n => canSet n && !s.schema.settableRoles.contains n)
  let create := super || g.publicDatabaseCreate || g.databaseCreateGrantees.any inheritRoles.contains
  let entries := s.roles.entries.map fun e => {e with admin := super || g.admin actor.name e.name, dropClear := g.clear e.name}
  {schema := {s.schema with databaseCreate := create, settableRoles := settable},
   roles := {s.roles with entries := entries, memberships := some g}}

def graphMatches (s : State) (g : MembershipGraph) : Bool := Id.run do
  let some actor := s.lookup s.schema.currentUser | return false
  let effective := projected s actor g
  return g.wellFormed s.schema.roles && effective.roles.entries == s.roles.entries &&
    effective.schema.databaseCreate == s.schema.databaseCreate &&
    s.schema.settableRoles.all effective.schema.settableRoles.contains &&
    effective.schema.settableRoles.all s.schema.settableRoles.contains &&
    !g.objectClear.contains g.databaseOwner && !g.objectClear.any g.databaseCreateGrantees.contains

def State.wellFormed (s : State) : Bool :=
  s.roles.settings.all (·.wellFormed s.schema.roles) && s.roles.memberships.all (graphMatches s) && s.schema.wellFormed && s.schema.roles.contains s.roles.bootstrap &&
    (s.roles.entries.map (·.name)).Nodup &&
    s.roles.entries.all (fun e => s.schema.roles.contains e.name && decide e.flags.Nodup && e.connectionLimit.all (fun n => -1 ≤ n && n ≤ 2147483647))

def ordinary (name : Name) := SchemaContract.ordinaryRole name && !name.startsWith "pg_"

def writtenReserved : SchemaRole → Bool
  | .named n => n.startsWith "pg_"
  | _ => false

def targetName (s : State) : SchemaRole → Option Name
  | .named name => some name
  | .currentRole | .currentUser => some s.schema.currentUser
  | .sessionUser => some s.schema.sessionUser
  | .publicRole => none

def applied (initial : List RoleFlag) (opts : RoleOptions) : List RoleFlag :=
  RoleFlag.all.filter fun f => (opts.lookup f).getD (initial.contains f)

def initialFlags (a : RoleAlias) : List RoleFlag := if a == .user then [.inheritRole,.login] else [.inheritRole]

def createdEntry (alias : RoleAlias) (name : Name) (opts : RoleOptions) : Entry :=
  {name, flags := applied (initialFlags alias) opts, admin := true, dropClear := true, passwordFree := true}

def created (s : State) (e : Entry) : State :=
  {schema := {s.schema with roles := s.schema.roles ++ [e.name], settableRoles := s.schema.settableRoles ++ [e.name]},
   roles := {s.roles with entries := s.roles.entries ++ [e], memberships := s.roles.memberships.map fun g => {g with objectClear := g.objectClear ++ [e.name]}}}

def altered (s : State) (e : Entry) (opts : RoleOptions) : State :=
  {s with roles := {s.roles with entries := s.roles.entries.map fun r =>
    if r.name == e.name then {e with flags := applied e.flags opts} else r}}

def renamed (s : State) (old newName : Name) : State :=
  let change := fun (n : Name) => if n == old then newName else n
  let schema := {s.schema with
    roles := s.schema.roles.map change
    settableRoles := s.schema.settableRoles.map change
    namespaces := s.schema.namespaces.map fun ns => {ns with owner := change ns.owner}}
  {schema := schema,
   roles := {bootstrap := change s.roles.bootstrap
             entries := s.roles.entries.map (fun e => {e with name := change e.name})
             memberships := s.roles.memberships.map (·.renamed change)
             settings := s.roles.settings.map (·.renamed change), selfGrant := s.roles.selfGrant}}

def dropped (s : State) (name : Name) : State :=
  {schema := {s.schema with roles := s.schema.roles.erase name, settableRoles := s.schema.settableRoles.filter (· != name)},
   roles := {s.roles with entries := s.roles.entries.filter (·.name != name), memberships := s.roles.memberships.map (·.remove name), settings := s.roles.settings.map (·.dropRole name)}}

def manager (actor target : Entry) : Bool := actor.flags.contains .superuser ||
  (actor.flags.contains .createrole && target.admin && !target.flags.contains .superuser)

def alterPrivileges (actor target : Entry) (opts : RoleOptions) : Bool :=
  manager actor target && (actor.flags.contains .superuser || opts.all fun (flag,_) =>
    match flag with
    | .superuser => false
    | .createdb | .replication | .bypassrls => actor.flags.contains flag
    | _ => true)

def ownsDatabase (s : State) (name : Name) :=
  (s.roles.settings.bind (·.databaseInfo)).any (fun db => db.entries.any (·.owner == name))

def inactiveRole (s : State) (name : Name) := name != s.schema.currentUser && name != s.schema.sessionUser
def flagsUnique (opts : RoleOptions) := (opts.map Prod.fst).Nodup

def issuer (s : State) (g : MembershipGraph) (actor : Entry) (cmd : MembershipCommand) : Option Name :=
  match cmd.grantor with
  | some named => targetName s named
  | none =>
    if actor.flags.contains .superuser then some s.roles.bootstrap
    else if g.directAdmin actor.name cmd.role then some actor.name
    else match (g.closure actor.name (·.inheritRole)).filter (g.directAdmin · cmd.role) with
      | [one] => some one
      | _ => none

def membershipAuthority (actor target : Entry) :=
  actor.flags.contains .superuser || (!target.flags.contains .superuser && target.admin)

def issuerAuthorized (s : State) (g : MembershipGraph) (actor : Entry) (cmd : MembershipCommand) (name : Name) : Bool :=
  (actor.flags.contains .superuser || (g.closure actor.name (·.inheritRole)).contains name) &&
    match cmd.edit with
    | .grant _ => name == s.roles.bootstrap || g.directAdmin name cmd.role
    | .revoke .. => true

/-- For a grant of ADMIN by an ordinary issuer, a direct ADMIN edge issued by
the bootstrap role survives removal of the grantee's incoming grants. This
is a sufficient witness for PostgreSQL's circular grant-chain guard. -/
def supportedGrant (s : State) (g : MembershipGraph) (cmd : MembershipCommand) (member issuer : Name) : Bool :=
  match cmd.edit with
  | .revoke .. => true
  | .grant opts =>
    let admin := (opts.reverse.lookup .admin).getD false
    !admin || issuer == s.roles.bootstrap ||
      (member != s.roles.bootstrap && member != issuer && g.edges.any (fun e =>
        e.role == cmd.role && e.member == issuer && e.grantor == s.roles.bootstrap && e.admin))

def restrictOK (g : MembershipGraph) (cmd : MembershipCommand) (member issuer : Name) : Bool :=
  match cmd.edit with
  | .grant _ | .revoke _ true => true
  | .revoke flag false =>
    let key := (cmd.role,member,issuer)
    let removed := if flag.isNone && (g.find key).isSome then 1 else 0
    (g.afterRevoke key flag).edges.length + removed == g.edges.length

/-- Reserved role spelling prevents user creation and rename. The stock
roles below may still be members or granted roles. pg_database_owner has
an implicit member and neither direction admits an explicit grant. -/
def membershipParticipant (n : Name) : Bool :=
  ordinary n || ["pg_checkpoint", "pg_create_subscription", "pg_execute_server_program",
    "pg_monitor", "pg_read_all_data", "pg_read_all_settings", "pg_read_all_stats",
    "pg_read_server_files", "pg_signal_backend", "pg_stat_scan_tables",
    "pg_use_reserved_connections", "pg_write_all_data", "pg_write_server_files"].contains n

theorem participant_of_ordinary (h : ordinary n = true) : membershipParticipant n = true := by
  simp [membershipParticipant,h]

structure MembershipValid (s : State) (actor : Entry) (cmd : MembershipCommand)
    (g : MembershipGraph) (target member : Entry) (grantor : Name) : Prop where
  catalog : s.roles.memberships = some g
  targetBound : s.lookup cmd.role = some target
  memberBound : targetName s cmd.member = some member.name
  memberKnown : s.lookup member.name = some member
  eligibleTarget : membershipParticipant cmd.role = true
  eligibleMember : membershipParticipant member.name = true
  canManage : membershipAuthority actor target = true
  issuerBound : issuer s g actor cmd = some grantor
  issuerExists : grantor ∈ s.schema.roles
  canIssue : issuerAuthorized s g actor cmd grantor = true
  acyclic : (cmd.edit matches .grant _) → member.name ∉ g.closure cmd.role (fun _ => true)
  grantChain : supportedGrant s g cmd member.name grantor = true
  dependents : restrictOK g cmd member.name grantor = true

def groupCommand (role : Name) (add : Bool) (member : SchemaRole) : MembershipCommand :=
  ⟨role,member,none,if add then .grant [] else .revoke none false⟩

/-- ALTER GROUP authorizes one grantor before processing the member list. -/
inductive GroupChanges (actor : Entry) (role grantor : Name) (add : Bool) :
    State → List SchemaRole → State → Prop where
  | nil : GroupChanges actor role grantor add s [] s
  | cons (step : MembershipValid s actor (groupCommand role add ref) graph target member grantor)
      (tail : GroupChanges actor role grantor add
        (projected s actor (graph.updated role member.name grantor (member.flags.contains .inheritRole)
          (groupCommand role add ref).edit)) refs after) :
      GroupChanges actor role grantor add s (ref :: refs) after

/-- PG chooses a grantor per granted role, then applies the membership edit
to every named recipient. A commit requires every role in the list to succeed. -/
inductive MemberChanges (actor : Entry) (role issuer : Name) (grantor : Option SchemaRole) (edit : MembershipEdit) :
    State → List SchemaRole → State → Prop where
  | nil : MemberChanges actor role issuer grantor edit s [] s
  | cons (step : MembershipValid s actor ⟨role,ref,grantor,edit⟩ graph target member issuer)
      (tail : MemberChanges actor role issuer grantor edit
        (projected s actor (graph.updated role member.name issuer (member.flags.contains .inheritRole) edit)) refs after) :
      MemberChanges actor role issuer grantor edit s (ref :: refs) after

inductive GrantedRoles (actor : Entry) (m : MembershipList) (edit : MembershipEdit) :
    State → List MembershipTarget → State → Prop where
  | nil : GrantedRoles actor m edit s [] s
  | cons {batchIssuer : Name} (group : MemberChanges actor role batchIssuer m.grantor edit s m.members mid)
      (tail : GrantedRoles actor m edit mid targets after) :
      GrantedRoles actor m edit s (⟨role,[]⟩ :: targets) after

def databaseRoleOwner? (s : State) (name : Name) : Option Name := do
  let cfg ← s.roles.settings
  let db ← cfg.databaseInfo
  guard (s.roles.memberships.all fun g =>
    db.entries.any (fun row => row.name == db.current && row.owner == g.databaseOwner))
  let row ← db.entries.find? (·.name == name)
  return row.owner

/-- Ownership does not require CREATEDB. Distinguish inherited USAGE
from SET ROLE and ADMIN. No graph is needed for a direct owner. -/
def databaseRoleAccess? (s : State) (name : Name) : Option Bool := do
  let owner ← databaseRoleOwner? s name
  if s.schema.currentUser == owner then return true
  let graph ← s.roles.memberships
  return (graph.closure s.schema.currentUser (·.inheritRole)).contains owner

inductive SettingScope (s : State) (actor : Entry) :
    Option Name → Option SchemaRole → Option Name → Prop where
  | all (super : actor.flags.contains .superuser = true) : SettingScope s actor db none none
  | database (owns : databaseRoleAccess? s name = some true) :
      SettingScope s actor (some name) none none
  | named (bound : targetName s target = some n) (known : s.lookup n = some e)
      (normal : ordinary n = true) (auth : n = s.schema.currentUser ∨ manager actor e = true) :
      SettingScope s actor db (some target) (some n)
  /-- PostgreSQL protects the written pg_ spelling, not an implicit
  reference to the current role when it happens to be predefined. -/
  | current (plain : writtenReserved target = false)
      (bound : targetName s target = some s.schema.currentUser)
      (known : s.lookup s.schema.currentUser = some actor) :
      SettingScope s actor db (some target) (some s.schema.currentUser)

private def reservedRef : SchemaRole → Bool
  | .named n => n == "none"
  | _ => false

private def invalidId : SchemaRole → Bool
  | .named n => n == "none" || n == "public"
  | _ => true

/-- Raw grammar actions use source order; RoleId is reduced before its options. -/
def roleAction (cmd : RoleDDL) : Option String := Id.run do
  match cmd.edit with
  | .declaration create target attrs =>
    if (create && invalidId target) || reservedRef target then return some "42939"
    for opt in attrs do
      match opt with
      | .unknown _ => return some "42601"
      | .password .unencrypted _ => return some "0A000"
      | .members _ rs => if rs.any reservedRef then return some "42939"
      | _ => pure ()
  | .settings c =>
    if c.target.any reservedRef then return some "42939"
    return settingAction c.edit
  | .renameSpec old fresh => if invalidId old || invalidId fresh then return some "42939"
  | .dropList refs _ => if refs.any reservedRef then return some "42939"
  | _ => pure ()
  return none

inductive AttributeIssue where | outside | sql (state : String) deriving Repr, BEq
abbrev AttrResult := Except AttributeIssue
private def requireAttr (v : Bool) (code : String) : AttrResult Unit := unless v do throw (.sql code)
private def knowAttr (v : Bool) : AttrResult Unit := unless v do throw .outside

private def optionKey : RoleAttribute → Option String
  | .flag f _ => some f.label | .password .. => some "password" | .connectionLimit _ => some "connlimit"
  | .validUntil _ => some "validUntil" | .sysid _ => none | .unknown _ => none
  | .members .admin _ => some "admins" | .members .inGroup _ | .members .inRole _ => some "parents"
  | .members _ _ => some "members"

private def twoDigits (s : String) := s.length == 2 && s.toList.all Char.isDigit

/-- UTC Gregorian ISO date and timestamp inputs, plus the two infinities. -/
private def expiry (raw : String) : AttrResult String := do
  let value := raw.trimAscii.toString.toLower
  if ["infinity","+infinity","-infinity"].contains value then return if value == "+infinity" then "infinity" else value
  -- Zone-free timestamps depend on TimeZone. Accept only explicit UTC,
  -- plus the absolute PostgreSQL epoch spelling and known invalid bare identifiers.
  if value == "epoch" then return "1970-01-01 00:00:00+00"
  if value.contains '_' && value.toList.all (fun c => c.isAlpha || c.isDigit || c == '_') then throw (.sql "22007")
  let normalized := value.replace "t" " "
  let [day,clock] := normalized.splitOn " " | throw .outside
  let [year,month,date] := day.splitOn "-" | throw .outside
  knowAttr (year.length == 4 && year.toList.all Char.isDigit && twoDigits month && twoDigits date)
  let y := year.toNat?.getD 0
  let m := month.toNat?.getD 0
  let d := date.toNat?.getD 0
  knowAttr (y > 0)
  let leap := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  let last := if m == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains m then 30 else 31
  requireAttr (1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ last) "22008"
  let some zone := ["+00:00","+0000","+00","z"].find? (fun z => clock.endsWith z) | throw .outside
  let base := (clock.dropEnd zone.length).toString
  let [h,min,sec] := base.splitOn ":" | throw .outside
  knowAttr ([h,min,sec].all twoDigits)
  -- PostgreSQL also normalizes 24:00:00 and leap seconds.
  knowAttr (h.toNat?.getD 24 < 24 && min.toNat?.getD 60 < 60 && sec.toNat?.getD 60 < 60)
  return day ++ " " ++ base ++ "+00"

private def entryFor (s : State) (n : Name) : AttrResult Entry := do
  requireAttr (s.schema.roles.contains n) "42704"
  let some e := s.lookup n | throw .outside
  return e

private def roleFor (s : State) (r : SchemaRole) : AttrResult Entry := do
  let some name := targetName s r | throw (.sql "42704")
  entryFor s name

private def withEntry (s : State) (e : Entry) : State :=
  {s with roles := {s.roles with entries := s.roles.entries.map (fun old => if old.name == e.name then e else old)}}

private def grantInDefinition (s : State) (actor : Entry) (role member : Name) (admin : Bool) : AttrResult State := do
  let some g := s.roles.memberships | throw .outside
  let t ← entryFor s role
  let m ← entryFor s member
  requireAttr (membershipAuthority actor t) "42501"
  let cmd : MembershipCommand := ⟨role,.named member,none,.grant (if admin then [(.admin,true)] else [])⟩
  let some issuer := issuer s g actor cmd | throw .outside
  knowAttr (issuerAuthorized s g actor cmd issuer && supportedGrant s g cmd member issuer && SchemaContract.ordinaryRole role && SchemaContract.ordinaryRole member)
  -- PostgreSQL 16.15 reports these explicit membership attempts with
  -- errcode_internal_error. The database owner's membership is implicit.
  requireAttr (role != "pg_database_owner" && member != "pg_database_owner") "XX000"
  requireAttr (!(g.closure role (fun _ => true)).contains member) "0LP01"
  return projected s actor (g.updated role member issuer (m.flags.contains .inheritRole) cmd.edit)

private def createMemberships (s : State) (actor : Entry) (name : Name) (parents : List SchemaRole) : AttrResult State := do
  let mut out := s
  for p in parents do out ← grantInDefinition out actor (← roleFor out p).name name false
  if !actor.flags.contains .superuser then
    let some g := out.roles.memberships | throw .outside
    let some (inh,settable) := s.roles.selfGrant | throw .outside
    let g := g.updated name actor.name s.roles.bootstrap false (.grant [(.admin,true),(.inheritRole,false),(.setRole,false)])
    let g := if inh || settable then g.updated name actor.name actor.name false (.grant [(.admin,false),(.inheritRole,inh),(.setRole,settable)]) else g
    out := projected out actor g
  return out

/-- Repeated attributes fail before the connection limit is checked,
including when a bad limit occurred earlier in the written list. -/
def attributeError (attrs : List RoleAttribute) : Option String :=
  if !(attrs.filterMap optionKey).Nodup then some "42601"
  else if attrs.any (fun | .connectionLimit n => n < -1 | _ => false) then some "22023"
  else none

private def expiration (attrs : List RoleAttribute) : Option String :=
  attrs.findSome? fun | .validUntil v => some v | _ => none

private def recipients (attrs : List RoleAttribute) : Option (List SchemaRole) :=
  attrs.findSome? fun | .members .role ns | .members .user ns => some ns | _ => none

private def administrators (attrs : List RoleAttribute) : List SchemaRole :=
  (attrs.findSome? fun | .members .admin ns => some ns | _ => none).getD []

private def authorizedEntry (s : State) (actor : Entry) (alias : RoleAlias) (create : Bool) (name : Name)
    (attrs : List RoleAttribute) : AttrResult Entry := do
  let flags := attrs.filterMap fun | .flag f b => some (f,b) | _ => none
  let conn := attrs.findSome? fun | .connectionLimit n => some n | _ => none
  let expires := expiration attrs
  let pwd := attrs.findSome? fun | .password _ v => some v | _ => none
  let members := recipients attrs
  let isSuper := actor.flags.contains .superuser
  if create then do
    requireAttr (isSuper || actor.flags.contains .createrole) "42501"
    requireAttr (isSuper || (!(applied [] flags).contains .superuser &&
      [RoleFlag.createdb,.replication,.bypassrls].all (fun f => !(applied [] flags).contains f || actor.flags.contains f))) "42501"
    requireAttr (ordinary name) "42939"
    requireAttr (!s.schema.roles.contains name) "42710"
    pure {createdEntry alias name flags with connectionLimit := some (-1), validUntil := some none}
  else do
    -- declarationStep already rejected any written pg_ prefix. An
    -- implicit self reference may resolve to a predefined name.
    requireAttr (ordinary name || actor.name == name) "42939"
    let e ← entryFor s name
    requireAttr (isSuper || !e.flags.contains .superuser) "42501"
    if !flags.isEmpty || conn.isSome || expires.isSome then requireAttr (alterPrivileges actor e flags) "42501"
    if pwd.isSome then requireAttr (actor.name == name || manager actor e) "42501"
    if members.isSome then requireAttr (membershipAuthority actor e) "42501"
    requireAttr (e.name != s.roles.bootstrap || flags.lookup .superuser != some false) "0A000"
    knowAttr (e.name != s.schema.currentUser || (flags.lookup .superuser).getD (e.flags.contains .superuser) == e.flags.contains .superuser)
    pure {e with flags := applied e.flags flags}

private def expireEntry (entry : Entry) (attrs : List RoleAttribute) : AttrResult Entry := do
  let some text := expiration attrs | return entry
  return {entry with validUntil := some (some (← expiry text))}

/-- The projection tracks password absence only. A supplied verifier might
encode the empty password, which requires separate evidence. -/
def passwordKnown (value : Option String) : Bool :=
  !value.any (fun v => v.startsWith "SCRAM-SHA-256$" || (v.startsWith "md5" && v.length == 35))

def clearsPassword (value : Option String) : Bool := (value.getD "").isEmpty

private def applyOptions (entry : Entry) (attrs : List RoleAttribute) : AttrResult Entry := do
  let mut entry := entry
  let conn := attrs.findSome? fun | .connectionLimit n => some n | _ => none
  let pwd := attrs.findSome? fun | .password _ v => some v | _ => none
  if let some n := conn then entry := {entry with connectionLimit := some n}
  if let some value := pwd then
    knowAttr (passwordKnown value)
    entry := {entry with passwordFree := clearsPassword value}
  return entry

private def grantRecipients (actor : Entry) (role : Name) (admin : Bool) (s : State) :
    List SchemaRole → AttrResult State
  | [] => .ok s
  | ref :: rest => do
    let member ← roleFor s ref
    let next ← grantInDefinition s actor role member.name admin
    grantRecipients actor role admin next rest

private def attributedStep (s : State) (actor : Entry) (alias : RoleAlias) (create : Bool) (ref : SchemaRole)
    (attrs : List RoleAttribute) : AttrResult State := do
  let parents := attrs.findSome? (fun | .members .inRole ns | .members .inGroup ns => some ns | _ => none)
  let some name := targetName s ref | throw (.sql (if create then "42939" else "42704"))
  let initial ← authorizedEntry s actor alias create name attrs
  let entry ← expireEntry initial attrs
  let final ← applyOptions entry attrs
  let setup := if create then createMemberships (created s final) actor name (parents.getD [])
    else pure (withEntry s final)
  let prepared ← setup
  let members ← grantRecipients actor name false prepared ((recipients attrs).getD [])
  grantRecipients actor name true members (administrators attrs)

/-- Without attributes, PostgreSQL checks the written role name, looks
up the target, and protects superusers. No ACL, membership, password or
setting changes are requested. An implicit CURRENT_ROLE can itself be a
predefined role even though its explicit pg_ spelling is reserved. -/
def lookupStep (s : State) (actor : Entry) (ref : SchemaRole) : AttrResult State :=
  if writtenReserved ref then .error (.sql "42939")
  else match targetName s ref with
    | none => .error (.sql "42704")
    | some name =>
      if s.schema.roles.contains name then
        match s.lookup name with
        | none => .error .outside
        | some target =>
          if actor.flags.contains .superuser || !target.flags.contains .superuser then .ok s
          else .error (.sql "42501")
      else .error (.sql "42704")

def declarationStep (s : State) (actor : Entry) (alias : RoleAlias) (create : Bool) (ref : SchemaRole)
    (attrs : List RoleAttribute) : AttrResult State :=
  if !create && attrs.isEmpty then lookupStep s actor ref
  else if !create && writtenReserved ref then .error (.sql "42939")
  else match attributeError attrs with
    | some code => .error (.sql code)
    | none => attributedStep s actor alias create ref attrs

def dropGroup (s : State) (actor : Entry) (targets : List SchemaRole) (guarded : Bool) : AttrResult State := do
  requireAttr (actor.flags.contains .superuser || actor.flags.contains .createrole) "42501"
  let mut checked := s
  let mut names := []
  for ref in targets do
    let .named n := ref | throw (.sql "22023")
    if !s.schema.roles.contains n then requireAttr guarded "42704" else
      let e ← entryFor checked n
      requireAttr (inactiveRole s n) "55006"
      requireAttr (manager actor e) "42501"
      if let some g := checked.roles.memberships then
        checked := projected checked actor {g with edges := g.edges.filter (fun edge => edge.role != n && edge.member != n)}
      if !names.contains n then names := n :: names
  let mut out := checked
  for n in names.reverse do
    let e ← entryFor out n
    requireAttr (!(s.schema.namespaces.map (·.owner)).contains n && !ownsDatabase s n) "2BP01"
    knowAttr (ordinary n && n != s.roles.bootstrap)
    if let some g := out.roles.memberships then
      requireAttr (!g.edges.any (fun edge => edge.grantor == n)) "2BP01"
      knowAttr (g.objectClear.contains n)
    else knowAttr e.dropClear
    out := dropped out n
  if let some g := out.roles.memberships then out := projected out actor g
  return out

def tracksRoleAttributes (s : State) : Bool :=
  s.roles.selfGrant.isSome || s.roles.entries.any (fun e => e.connectionLimit.isSome || e.validUntil.isSome)

inductive Transition (s : State) (actor : Entry) : RoleDDL → State → Prop where
  | createDetailed (detailed : tracksRoleAttributes s = true) (raw : roleAction ⟨alias,.declaration true (.named n) (opts.map (fun (f,b) => .flag f b))⟩ = none)
      (step : declarationStep s actor alias true (.named n) (opts.map (fun (f,b) => .flag f b)) = .ok out) :
      Transition s actor ⟨alias,.create n opts⟩ out
  | dropDetailed (completeGraph : s.roles.memberships.isSome = true) (step : dropGroup s actor [.named n] guarded = .ok out) :
      Transition s actor ⟨alias,.drop n guarded⟩ out
  | declaration (raw : roleAction ⟨alias,.declaration create ref attrs⟩ = none)
      (step : declarationStep s actor alias create ref attrs = .ok out) :
      Transition s actor ⟨alias,.declaration create ref attrs⟩ out
  | dropList (raw : roleAction ⟨alias,.dropList refs guarded⟩ = none)
      (step : dropGroup s actor refs guarded = .ok out) : Transition s actor ⟨alias,.dropList refs guarded⟩ out

  | settings (raw : roleAction ⟨alias,.settings cmd⟩ = none) (aliasOK : alias ≠ .group) (registered : s.roles.settings = some cfg)
      (db : cmd.database.all cfg.databases.contains = true)
      (authority : SettingScope s actor cmd.database cmd.target role)
      (change : SettingsUpdate cfg role cmd.database (actor.flags.contains .superuser) cmd.edit output) :
      Transition s actor ⟨alias,.settings cmd⟩ {s with roles := {s.roles with settings := some output}}
  | groupMembers (allowed : writtenReserved ref = false) (bound : targetName s ref = some name) (nonempty : members ≠ [])
      (changes : GroupChanges actor name grantor add s members after) :
      Transition s actor ⟨.group,.groupMembers ref add members⟩ after
  | membershipList (options : m.options.resolve = some edit)
      (members : m.members ≠ []) (targets : m.targets ≠ [])
      (change : GrantedRoles actor m edit s m.targets after) : Transition s actor ⟨.role,.membershipList m⟩ after
  | membership (derivation : MembershipValid s actor cmd g target member grantor) :
      Transition s actor ⟨.role,.membership cmd⟩
        (projected s actor (g.updated cmd.role member.name grantor (member.flags.contains .inheritRole) cmd.edit))
  | create (legacy : tracksRoleAttributes s = false) (authority : actor.flags.contains .superuser = true) (nameOK : ordinary name = true)
      (absent : name ∉ s.schema.roles) (unique : flagsUnique opts) :
      Transition s actor ⟨alias,.create name opts⟩ (created s (createdEntry alias name opts))
  | alter (aliasOK : alias ≠ .group) (bound : targetName s target = some name) (known : s.lookup name = some e)
      (nameOK : ordinary e.name = true) (nonempty : opts ≠ []) (unique : flagsUnique opts)
      (permission : alterPrivileges actor e opts = true)
      (bootstrap : e.name ≠ s.roles.bootstrap ∨ opts.lookup .superuser ≠ some false)
      (preserved : e.name ≠ s.schema.currentUser ∨ (opts.lookup .superuser).getD (e.flags.contains .superuser) = e.flags.contains .superuser) :
      Transition s actor ⟨alias,.alter target opts⟩ (altered s e opts)
  | rename (known : s.lookup old = some e) (permission : manager actor e = true) (oldOK : ordinary old = true)
      (newOK : ordinary newName = true) (absent : newName ∉ s.schema.roles) (inactive : inactiveRole s old = true)
      (credential : e.passwordFree = true) :
      Transition s actor ⟨alias,.rename old newName⟩ (renamed s old newName)
  | drop (known : s.lookup name = some e) (permission : manager actor e = true) (nameOK : ordinary name = true)
      (inactive : inactiveRole s name = true) (regular : name ≠ s.roles.bootstrap)
      (clear : e.dropClear = true) (noOwnedSchema : name ∉ s.schema.namespaces.map (·.owner)) (noDatabase : ownsDatabase s name = false) :
      Transition s actor ⟨alias,.drop name conditional⟩ (dropped s name)
  | missing (authority : actor.flags.contains .superuser || actor.flags.contains .createrole)
      (absent : name ∉ s.schema.roles) (nameOK : SchemaContract.ordinaryRole name = true) :
      Transition s actor ⟨alias,.drop name true⟩ s

/-- A failing PostgreSQL role grammar action precludes every catalog successor. -/
theorem action_no_transition {s : State} {actor : Entry} {cmd : RoleDDL} {out : State}
    (rejected : (roleAction cmd).isSome = true) : ¬ Transition s actor cmd out := by
  intro step
  cases step <;> simp_all [roleAction]

structure Certificate (schemas : Option SchemaContract.Context) (catalog : Option Catalog) (cmd : RoleDDL) where
  before : State
  schemasDeclared : schemas = some before.schema
  rolesDeclared : catalog = some before.roles
  validInput : before.wellFormed = true
  actor : Entry
  actorBound : before.lookup before.schema.currentUser = some actor
  output : State
  validOutput : output.wellFormed = true
  transition : Transition before actor cmd output

/-- An implicit first target fails before name lookup, even for IF EXISTS.
Permissions can change the first error but cannot permit the transition. -/
def specialDrop : SchemaRole → Bool
  | .currentRole | .currentUser | .sessionUser => true
  | _ => false

theorem reject_special (s : State) (a : Entry) (head : SchemaRole) (rest : List SchemaRole)
    (guarded : Bool) (h : specialDrop head = true) :
    dropGroup s a (head :: rest) guarded = .error (.sql
      (if a.flags.contains .superuser || a.flags.contains .createrole then "22023" else "42501")) := by
  cases head <;> simp only [specialDrop] at h <;> try contradiction
  all_goals
    cases h₁ : a.flags.contains .superuser <;> cases h₂ : a.flags.contains .createrole <;>
      simp [dropGroup,requireAttr,h₁,h₂] <;> rfl

/-- The membership relation has no constructor for a column list at
any position in a grant or revocation. -/
theorem granted_no_columns (h : GrantedRoles actor m edit s targets out) :
    targets.all (fun t => t.columns.isEmpty) = true := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- Every reachable set contains its root, including for an empty graph. -/
theorem MembershipGraph.refl (g : MembershipGraph) (name : Name) (via : Membership → Bool) :
    name ∈ g.closure name via := by
  have walk (extend : List Name → List Name)
      (keep : ∀ seen, name ∈ seen → name ∈ extend seen) (n : Nat) (seen : List Name)
      (initial : name ∈ seen) : name ∈ MembershipGraph.closure.walk extend n seen := by
    induction n generalizing seen with
    | zero => exact initial
    | succ n ih =>
      rw [MembershipGraph.closure.walk]
      split
      · exact initial
      · exact ih _ (keep _ initial)
  unfold MembershipGraph.closure
  apply walk
  · intro seen h
    simp [h]
  · simp

/-- CURRENT_USER and CURRENT_ROLE always designate the same principal.
SESSION_USER can differ after SET ROLE. -/
private def normalizedRole : SchemaRole → SchemaRole
  | .currentRole => .currentUser
  | r => r

private def sameRole (a b : SchemaRole) := decide (normalizedRole a = normalizedRole b)
private def repeats (a : SchemaRole) (members : List SchemaRole) := members.any (sameRole a)
private def isGrant : Option MembershipEdit → Bool
  | some (.grant _) => true
  | _ => false

private theorem equalTargets (s : State) (h : sameRole a b = true) :
    targetName s a = targetName s b := by
  have eq (r : SchemaRole) : targetName s r = targetName s (normalizedRole r) := by cases r <;> rfl
  rw [eq a,eq b,of_decide_eq_true h]

private theorem not_self (v : MembershipValid s actor cmd graph target member grantor)
    (add : isGrant (some cmd.edit) = true) (same : sameRole (.named cmd.role) cmd.member = true) : False := by
  have eq := (equalTargets s same).trans v.memberBound
  have identical : cmd.role = member.name := Option.some.inj eq
  apply v.acyclic
  · cases e : cmd.edit <;> simp [e,isGrant] at add ⊢
  · rw [← identical]
    exact graph.refl _ _

private theorem groups_not_self (bound : targetName s ref = some role)
    (steps : GroupChanges actor role grantor true s members out)
    (bad : repeats ref members = true) : False := by
  induction steps with
  | nil => contradiction
  | @cons state recipient graph _ member _ _ step _ ih =>
    simp only [repeats,List.any_cons,Bool.or_eq_true] at bad
    rcases bad with h | h
    · have eq := step.memberBound
      have identical := Option.some.inj (bound.symm.trans ((equalTargets _ h).trans eq))
      apply step.acyclic rfl
      change member.name ∈ graph.closure role _
      rw [← identical]
      exact graph.refl _ _
    · apply ih _ h
      cases ref <;> exact bound

private theorem members_not_self (steps : MemberChanges actor role issuedBy grantor edit s refs out)
    (add : isGrant (some edit) = true) (bad : repeats (.named role) refs = true) : False := by
  induction steps with
  | nil => contradiction
  | cons step _ ih =>
    simp only [repeats,List.any_cons,Bool.or_eq_true] at bad
    exact bad.elim (not_self step add) ih

private theorem grants_not_self (steps : GrantedRoles actor m edit s targets out)
    (add : isGrant (some edit) = true)
    (bad : targets.any (fun t => repeats (.named t.name) m.members) = true) : False := by
  induction steps with
  | nil => contradiction
  | cons group _ ih =>
    simp only [List.any_cons,Bool.or_eq_true] at bad
    exact bad.elim (members_not_self group add) ih

private theorem bind_success {x : AttrResult α} {f : α → AttrResult β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem recipient_name (h : roleFor s r = .ok e) : targetName s r = some e.name := by
  unfold roleFor at h
  split at h
  · next n bound =>
      unfold entryFor at h
      obtain ⟨_,_,next⟩ := bind_success h
      split at next
      · next entry found =>
          have eq : entry = e := Except.ok.inj next
          have name : entry.name = n := eq_of_beq (List.find?_some (p := fun x : Entry => x.name == n) found)
          rw [← eq,name,bound]
      · contradiction
  · contradiction

private theorem definitionGrant (step : grantInDefinition s actor name member admin = .ok next)
    (ref : SchemaRole) : name ≠ member ∧ targetName next ref = targetName s ref := by
  unfold grantInDefinition at step
  split at step <;> try contradiction
  next graph h =>
    obtain ⟨_,_,step⟩ := bind_success step
    obtain ⟨_,_,step⟩ := bind_success step
    obtain ⟨_,_,step⟩ := bind_success step
    cases admin <;> simp only [Bool.false_eq_true, ↓reduceIte] at step <;> split at step <;> try contradiction
    all_goals
      obtain ⟨_,_,step⟩ := bind_success step
      obtain ⟨_,_,step⟩ := bind_success step
      obtain ⟨_,cycle,last⟩ := bind_success step
      constructor
      · rintro rfl
        simp [requireAttr,graph.refl] at cycle
      · cases Except.ok.inj last
        cases ref <;> rfl

private theorem recipients_not_self (bound : targetName s ref = some name)
    (step : grantRecipients actor name admin s members = .ok result)
    (bad : repeats ref members = true) : False := by
  induction members generalizing s with
  | nil => contradiction
  | cons head rest ih =>
    rw [grantRecipients] at step
    obtain ⟨member,resolve,step⟩ := bind_success step
    obtain ⟨next,granted,tail⟩ := bind_success step
    obtain ⟨different,same⟩ := definitionGrant granted ref
    simp only [repeats,List.any_cons,Bool.or_eq_true] at bad
    rcases bad with first | later
    · exact different (Option.some.inj (bound.symm.trans ((equalTargets s first).trans (recipient_name resolve))))
    · exact ih (same.trans bound) tail later

private def badExpiration (attrs : List RoleAttribute) : Bool :=
  (expiration attrs).any fun text => expiry text matches .error (.sql _)

private def selfDeclaration (create : Bool) (ref : SchemaRole) (attrs : List RoleAttribute) :=
  ((!create || (ref matches .named _)) && repeats ref ((recipients attrs).getD [])) ||
    ((ref matches .named _) && repeats ref (administrators attrs))

private theorem declaration_possible
    (step : declarationStep s actor alias create ref attrs = .ok out)
    (bad : (badExpiration attrs || selfDeclaration create ref attrs) = true) : False := by
  unfold declarationStep at step
  split at step
  · next empty =>
      have e := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).2
      subst attrs
      simp [badExpiration,expiration,selfDeclaration,repeats,recipients,administrators] at bad
  split at step <;> try contradiction
  split at step <;> try contradiction
  unfold attributedStep at step
  split at step <;> try contradiction
  next name bound =>
    obtain ⟨initial,_,step⟩ := bind_success step
    obtain ⟨entry,expired,step⟩ := bind_success step
    obtain ⟨final,_,step⟩ := bind_success step
    obtain ⟨prepared,setup,step⟩ := bind_success step
    obtain ⟨_,granted,last⟩ := bind_success step
    rcases Bool.or_eq_true_iff.mp bad with bad | bad
    · unfold badExpiration at bad
      cases e : expiration attrs with
      | none => simp [e] at bad
      | some raw =>
        cases k : expiry raw with
        | ok value => simp [e,k] at bad
        | error issue => simp [expireEntry,e,k,bind,Except.bind] at expired
    rcases Bool.or_eq_true_iff.mp bad with bad | bad
    · obtain ⟨source,collision⟩ := Bool.and_eq_true_iff.mp bad
      apply recipients_not_self _ granted collision
      cases create
      · have same : withEntry s final = prepared := Except.ok.inj setup
        rw [← same]
        cases ref <;> exact bound
      · cases ref <;> first | exact bound | contradiction
    · obtain ⟨named,collision⟩ := Bool.and_eq_true_iff.mp bad
      apply recipients_not_self _ last collision
      cases ref <;> first | exact bound | contradiction


def excludesChange : RoleEdit → Bool
  | .dropList (r :: _) _ => specialDrop r
  | .membershipList m => !(m.targets.all fun t => t.columns.isEmpty) ||
      (isGrant m.options.resolve && m.targets.any fun t => repeats (.named t.name) m.members)
  | .membership m => isGrant (some m.edit) && sameRole (.named m.role) m.member
  | .groupMembers ref add members => add && repeats ref members
  | .declaration create ref attrs => badExpiration attrs || selfDeclaration create ref attrs
  | _ => false

theorem excludes_transition {cmd : RoleDDL} (h : excludesChange cmd.edit = true)
    (s : State) (actor : Entry) (out : State) : ¬ Transition s actor cmd out := by
  intro t
  cases t <;> simp only [excludesChange] at h <;> try contradiction
  case dropList alias refs guarded raw step =>
    cases refs with
    | nil => contradiction
    | cons head rest =>
      rw [reject_special s actor head rest guarded h] at step
      contradiction
  case membershipList m edit options _ _ change =>
    simp only [granted_no_columns change, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact grants_not_self change (by simpa [options] using h.1) h.2
  case membership m step =>
    exact not_self step (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
  case groupMembers ref add members _ bound _ steps =>
    obtain ⟨rfl,collision⟩ := Bool.and_eq_true_iff.mp h
    exact groups_not_self bound steps collision
  case declaration alias create ref attrs _ step =>
    exact declaration_possible step h

/-- Carry the impossibility proof into the partial-catalog decision. -/
def exclusion? (cmd : RoleDDL) :
    Option (PLift (∀ s actor out, ¬ Transition s actor cmd out)) :=
  if h : excludesChange cmd.edit = true then some ⟨excludes_transition h⟩ else none

/-! Full-catalog witnesses for the partial role checker. The single
attribute forms preserve the rest of the role row and graph. -/
namespace OwnerSteps

def limit (s : State) (e : Entry) (n : Int) :=
  withEntry s {e with flags := applied e.flags [],connectionLimit := some n}

def password (s : State) (e : Entry) (free : Bool) :=
  withEntry s {e with flags := applied e.flags [],passwordFree := free}

def clear (s : State) (e : Entry) := password s e true

theorem setLimit (super : actor.flags.contains .superuser = true)
    (plain : writtenReserved ref = false) (bound : targetName s ref = some name)
    (ok : ordinary name = true) (present : name ∈ s.schema.roles) (known : s.lookup name = some e)
    (lower : -1 ≤ n) :
    declarationStep s actor alias false ref [.connectionLimit n] = .ok (limit s e n) := by
  simp [declarationStep,plain,attributeError,optionKey,(show ¬ n < -1 by omega),attributedStep,bound,authorizedEntry,
    ok,entryFor,present,known,super,requireAttr,knowAttr,expiration,recipients,alterPrivileges,
    manager,expireEntry,applyOptions,grantRecipients,administrators,limit]
  rfl

theorem setPassword (safe : passwordKnown value = true)
    (super : actor.flags.contains .superuser = true)
    (plain : writtenReserved ref = false) (bound : targetName s ref = some name)
    (ok : ordinary name = true) (present : name ∈ s.schema.roles) (known : s.lookup name = some e) :
    declarationStep s actor alias false ref [.password style value] = .ok (password s e (clearsPassword value)) := by
  simp [declarationStep,plain,attributeError,optionKey,attributedStep,bound,authorizedEntry,
    ok,entryFor,present,known,super,requireAttr,knowAttr,expiration,recipients,manager,
    expireEntry,applyOptions,grantRecipients,administrators,password,safe]
  rfl

theorem selfPassword (safe : passwordKnown value = true)
    (plain : writtenReserved ref = false)
    (bound : targetName s ref = some s.schema.currentUser)
    (present : s.schema.currentUser ∈ s.schema.roles)
    (known : s.lookup s.schema.currentUser = some actor) :
    declarationStep s actor alias false ref [.password style value] = .ok (password s actor (clearsPassword value)) := by
  have self := eq_of_beq (List.find?_some (p := fun x : Entry => x.name == s.schema.currentUser) known)
  cases sup : actor.flags.contains .superuser <;>
    simp [declarationStep,plain,attributeError,optionKey,attributedStep,bound,authorizedEntry,
      self,entryFor,present,known,sup,requireAttr,knowAttr,expiration,recipients,
      expireEntry,applyOptions,grantRecipients,administrators,password,safe] <;> rfl

theorem clearPassword (super : actor.flags.contains .superuser = true)
    (plain : writtenReserved ref = false) (bound : targetName s ref = some name)
    (ok : ordinary name = true) (present : name ∈ s.schema.roles) (known : s.lookup name = some e) :
    declarationStep s actor alias false ref [.password style none] = .ok (clear s e) := by
  exact setPassword (value := none) rfl super plain bound ok present known

theorem clearSelf (plain : writtenReserved ref = false)
    (bound : targetName s ref = some s.schema.currentUser)
    (present : s.schema.currentUser ∈ s.schema.roles)
    (known : s.lookup s.schema.currentUser = some actor) :
    declarationStep s actor alias false ref [.password style none] = .ok (clear s actor) := by
  exact selfPassword (value := none) rfl plain bound present known

theorem denyOwnLimit (plain : writtenReserved ref = false)
    (bound : targetName s ref = some s.schema.currentUser)
    (present : s.schema.currentUser ∈ s.schema.roles)
    (known : s.lookup s.schema.currentUser = some actor)
    (low : actor.flags.contains .superuser = false) (noAdmin : actor.admin = false)
    (lower : -1 ≤ n) :
    declarationStep s actor alias false ref [.connectionLimit n] = .error (.sql "42501") := by
  have self := eq_of_beq (List.find?_some (p := fun x : Entry => x.name == s.schema.currentUser) known)
  simp [declarationStep,plain,attributeError,optionKey,(show ¬ n < -1 by omega),
    attributedStep,bound,authorizedEntry,self,entryFor,present,known,low,noAdmin,
    requireAttr,expiration,recipients,alterPrivileges,manager]
  rfl

def add (s : State) (alias : RoleAlias) (name : Name) :=
  let fresh := createdEntry alias name []
  created s (if tracksRoleAttributes s then {fresh with connectionLimit := some (-1),validUntil := some none}
    else fresh)

theorem create (super : actor.flags.contains .superuser = true)
    (ok : ordinary name = true) (absent : name ∉ s.schema.roles) :
    Transition s actor ⟨alias,.create name []⟩ (add s alias name) := by
  cases detailed : tracksRoleAttributes s with
  | false =>
    simp only [add,detailed,Bool.false_eq_true,ite_false]
    exact .create detailed super ok absent (by simp [flagsUnique])
  | true =>
    have reserved : name ≠ "none" ∧ name ≠ "public" := by
      simp [ordinary,SchemaContract.ordinaryRole] at ok
      grind
    refine .createDetailed detailed ?_ ?_
    · simp [roleAction,invalidId,reservedRef,reserved]
    · simp [declarationStep,attributeError,attributedStep,authorizedEntry,
        ok,absent,super,requireAttr,expiration,recipients,expireEntry,applyOptions,
        grantRecipients,administrators,createMemberships,add,detailed,targetName]
      rfl

theorem absentDrop (super : actor.flags.contains .superuser = true)
    (absent : name ∉ s.schema.roles) (unknown : s.lookup name = none) :
    ¬ Transition s actor ⟨alias,.drop name false⟩ out := by
  intro step
  cases step with
  | drop known _ _ _ _ _ _ _ => simp [unknown] at known
  | dropDetailed _ result =>
    simp [dropGroup,requireAttr,super,absent] at result
    contradiction

theorem duplicate (super : actor.flags.contains .superuser = true)
    (ok : ordinary name = true) (present : name ∈ s.schema.roles) :
    ¬ Transition s actor ⟨alias,.create name []⟩ out := by
  intro step
  cases step with
  | create _ _ _ absent _ => exact absent present
  | createDetailed _ _ result =>
    simp [declarationStep,attributeError,attributedStep,authorizedEntry,
      ok,present,super,requireAttr,targetName] at result
    contradiction

theorem activeDrop (super : actor.flags.contains .superuser = true)
    (present : name ∈ s.schema.roles) (known : s.lookup name = some e)
    (active : inactiveRole s name = false) :
    ¬ Transition s actor ⟨alias,.drop name conditional⟩ out := by
  intro step
  cases step with
  | drop _ _ _ inactive _ _ _ _ => simp [active] at inactive
  | missing _ absent _ => exact absent present
  | dropDetailed _ result =>
    simp [dropGroup,requireAttr,super,present,entryFor,known,active] at result
    contradiction

end OwnerSteps
/-! Boolean-only CREATE ROLE commands. The grammar stores flags separately
from declarations with member lists or other attributes. Reduce the detailed
declaration judgment to its exact actor, name and membership conditions. -/
namespace FlagCreation

def attributes (opts : RoleOptions) := opts.map (fun (f,b) => RoleAttribute.flag f b)

def authorized (actor : Entry) (opts : RoleOptions) : Bool :=
  let requested := applied [] opts
  (actor.flags.contains .superuser || actor.flags.contains .createrole) &&
  (actor.flags.contains .superuser || (!requested.contains .superuser &&
    [RoleFlag.createdb,.replication,.bypassrls].all fun f =>
      !requested.contains f || actor.flags.contains f))

def fresh (alias : RoleAlias) (n : Name) (opts : RoleOptions) :=
  {createdEntry alias n opts with connectionLimit := some (-1), validUntil := some none}

/-- The non-superuser creator receives ADMIN from the bootstrap role
without INHERIT or SET. Any requested self-grant has its own grantor. -/
def automatic (createdState : State) (actor : Entry) (n : Name) : Option State := do
  if actor.flags.contains .superuser then return createdState
  let graph ← createdState.roles.memberships
  let (inh,settable) ← createdState.roles.selfGrant
  let admin := graph.updated n actor.name createdState.roles.bootstrap false
    (.grant [(.admin,true),(.inheritRole,false),(.setRole,false)])
  let grants := if inh || settable then admin.updated n actor.name actor.name false
    (.grant [(.admin,false),(.inheritRole,inh),(.setRole,settable)]) else admin
  return projected createdState actor grants

private theorem auto_eq (s : State) (actor : Entry) (n : Name) :
    (createMemberships s actor n []).toOption = automatic s actor n := by
  cases super : actor.flags.contains .superuser with
  | true => simp [createMemberships,automatic,super]; rfl
  | false =>
    cases g : s.roles.memberships <;> cases grant : s.roles.selfGrant <;>
      simp [createMemberships,automatic,super,g,grant] <;> rfl

private theorem skip (opts : RoleOptions) (f : RoleAttribute → Option α)
    (only : ∀ k b, f (.flag k b) = none) : (attributes opts).findSome? f = none := by
  induction opts with
  | nil => rfl
  | cons opt _ ih => simp [attributes,only] at ih ⊢; exact ih

private theorem flags (opts : RoleOptions) :
    (attributes opts).filterMap (fun | .flag k b => some (k,b) | _ => none) = opts := by
  induction opts with
  | nil => rfl
  | cons opt xs ih => simp [attributes] at ih ⊢; exact ih

theorem declaration (s : State) (actor : Entry) (alias : RoleAlias) (n : Name)
    (opts : RoleOptions) (attrs : attributeError (attributes opts) = none) :
    (declarationStep s actor alias true (.named n) (attributes opts)).toOption =
    if authorized actor opts && ordinary n && !s.schema.roles.contains n then
      automatic (created s (fresh alias n opts)) actor n else none := by
  have noneExpiry : expiration (attributes opts) = none := skip opts _ (by intros; rfl)
  have noRecipients : recipients (attributes opts) = none := skip opts _ (by intros; rfl)
  have noAdmins : administrators (attributes opts) = [] := by
    unfold administrators
    rw [skip opts _ (by intros; rfl)]; rfl
  simp [declarationStep,attrs,attributedStep,targetName,authorizedEntry,flags,expireEntry,
    noneExpiry,applyOptions,noRecipients,noAdmins,grantRecipients,authorized]
  repeat rw [skip opts _ (by intros; rfl)]
  rw [← auto_eq]
  simp [fresh,requireAttr]
  repeat' first | rfl | (split <;> rename_i h <;> simp only [h,true_and])
  by_cases present : n ∈ s.schema.roles <;> simp [present] <;> try rfl
  generalize createMemberships _ _ _ _ = r
  cases r <;> rfl
end FlagCreation

/-- Name absence excludes an unguarded drop even before the caller
discloses the actor's CREATEROLE privilege. Earlier errors may differ. -/
theorem missing_drop (wf : State.wellFormed s = true) (missing : n ∉ s.schema.roles) :
    ¬ Transition s actor ⟨alias,.drop n false⟩ out := by
  intro valid
  cases valid with
  | drop known =>
    have member := List.mem_of_find?_eq_some known
    have same := List.find?_some known
    simp only [Bool.and_eq_true, State.wellFormed] at wf
    have props := List.all_eq_true.mp wf.2 _ member
    simp at props same
    exact missing (same ▸ props.1.1)
  | dropDetailed _ step =>
    cases perm : actor.flags.contains .superuser || actor.flags.contains .createrole <;>
      simp [dropGroup,requireAttr,missing,perm] at step <;> contradiction

private theorem sameRoles (xs ys : List Name) (f : Name → Bool)
    (left : xs.all (xs.filter f ++ ys.filter (fun n => f n && !xs.contains n)).contains = true)
    (right : (xs.filter f ++ ys.filter (fun n => f n && !xs.contains n)).all xs.contains = true) :
    xs.filter f ++ ys.filter (fun n => f n && !xs.contains n) = xs := by
  have first : xs.filter f = xs := by
    rw [List.filter_eq_self]
    intro n mem
    have seen := List.contains_iff_mem.mp (List.all_eq_true.mp left n mem)
    rcases List.mem_append.mp seen with original | added
    · exact (List.mem_filter.mp original).2
    · exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp added).2).1
  have second : ys.filter (fun n => f n && !xs.contains n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n mem
    have seen := List.all_eq_true.mp right n (List.mem_append_right _ mem)
    have no := (List.mem_filter.mp mem).2
    simp only [seen,Bool.not_true,Bool.and_false] at no
    contradiction
  rw [first,second,List.append_nil]

-- Limit the equality instances to the graph projection proof so the
-- normal form for flag membership in downstream modules is unchanged.
section

local instance : LawfulBEq Advanced.RoleFlag where
  eq_of_beq := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction
  rfl := by intro x; cases x <;> rfl

private theorem entryEquality (a b : Entry) : (a == b) = true ↔ a = b := by
  obtain ⟨a,b₁,c,d,e,f,g⟩ := a
  obtain ⟨u,v,w,x,y,z,t⟩ := b
  change (a == u && (b₁ == v && (c == w && (d == x && (e == y && (f == z && g == t)))))) = true ↔ _
  simp

local instance : LawfulBEq Entry where
  eq_of_beq := (entryEquality _ _).mp
  rfl := (entryEquality _ _).mpr rfl

theorem projected_exact {s : State} {actor : Entry} {g : MembershipGraph}
    (wf : s.wellFormed = true) (bound : s.lookup s.schema.currentUser = some actor)
    (graphOf : s.roles.memberships = some g) : projected s actor g = s := by
  simp only [State.wellFormed,Bool.and_eq_true,graphOf,Option.all_some] at wf
  have graph : graphMatches s g = true := wf.1.1.1.1.2
  simp only [graphMatches,bound,Id.run,pure,Bool.and_eq_true] at graph
  obtain ⟨⟨⟨⟨⟨⟨_,entries⟩,create⟩,left⟩,right⟩,_⟩,_⟩ := graph
  have names : (projected s actor g).schema.settableRoles = s.schema.settableRoles := by
    unfold projected at left right ⊢
    exact sameRoles _ _ _ left right
  have rows := eq_of_beq entries
  have data := eq_of_beq create
  simp only [projected] at names rows data ⊢
  simp only [names,rows,data,← graphOf]

end

/-! Single-role removal first detaches incident membership edges. The
remaining grantors, role dependencies and settings are checked against
the resulting graph. Projecting it again refreshes effective privileges. -/
namespace Removal

def authority (actor : Entry) := actor.flags.contains .superuser || actor.flags.contains .createrole

def detach (g : MembershipGraph) (n : Name) :=
  {g with edges := g.edges.filter (fun edge => edge.role != n && edge.member != n)}

def unencumbered (s : State) (n : Name) :=
  !(s.schema.namespaces.map (·.owner)).contains n && !ownsDatabase s n

def releasable (g : MembershipGraph) (n : Name) :=
  !(detach g n).edges.any (fun edge => edge.grantor == n) && g.objectClear.contains n

def after (s : State) (a : Entry) (g : MembershipGraph) (n : Name) :=
  projected (dropped (projected s a (detach g n)) n) a ((detach g n).remove n)

/-- The second lookup observes a refreshed role, with the same name. -/
private theorem lookupAgain (mem : n ∈ s.schema.roles) (known : s.lookup n = some target)
    (a : Entry) (g : MembershipGraph) :
    ∃ e, entryFor (projected s a g) n = .ok e := by
  have refreshed : ∃ e, (projected s a g).lookup n = some e := by
    simp only [State.lookup,projected,List.find?_map,Function.comp_def] at known ⊢
    rw [known]
    exact ⟨_,rfl⟩
  obtain ⟨e,seen⟩ := refreshed
  exact ⟨e,by simp [entryFor,requireAttr,show n ∈ (projected s a g).schema.roles from mem,seen]; rfl⟩

private theorem required (cond : Bool) (code : String) (f : Unit → AttrResult α) (out : α) :
    (requireAttr cond code >>= f) = .ok out ↔ cond = true ∧ f () = .ok out := by
  cases cond
  · exact iff_of_false (fun h => by contradiction) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl,h⟩, fun h => h.2⟩

private theorem knownValue (cond : Bool) (f : Unit → AttrResult α) (out : α) :
    (knowAttr cond >>= f) = .ok out ↔ cond = true ∧ f () = .ok out := by
  cases cond
  · exact iff_of_false (fun h => by contradiction) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl,h⟩, fun h => h.2⟩

private theorem okThen (x : α) (f : α → AttrResult β) : (Except.ok x >>= f) = f x := rfl

private theorem mapKnown (cond : Bool) (f : Unit → α) (out : α) :
    f <$> knowAttr cond = .ok out ↔ cond = true ∧ out = f () := by
  cases cond
  · exact iff_of_false (fun h => by contradiction) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl,(Except.ok.inj h).symm⟩,fun h => by rw [h.2]; rfl⟩

private theorem projectedGraph (s : State) (a : Entry) (g : MembershipGraph) :
    (projected s a g).roles.memberships = some g := rfl

private theorem droppedGraph (s : State) (n : Name) :
    (dropped s n).roles.memberships = s.roles.memberships.map (·.remove n) := rfl

theorem detailed_missing (graph : s.roles.memberships = some g) (missing : n ∉ s.schema.roles) :
    dropGroup s a [.named n] guarded = .ok out ↔
      authority a = true ∧ guarded = true ∧ out = projected s a g := by
  cases perm : authority a <;> cases guarded <;>
    unfold authority at perm <;> simp [dropGroup,requireAttr,graph,missing,perm] <;>
    first | (intro h; contradiction) | (change Except.ok _ = Except.ok out ↔ _; simp [eq_comm])

theorem detailed_found (graph : s.roles.memberships = some g) (mem : n ∈ s.schema.roles)
    (known : s.lookup n = some e) :
    dropGroup s a [.named n] guarded = .ok out ↔
      authority a = true ∧ inactiveRole s n = true ∧ manager a e = true ∧
      unencumbered s n = true ∧ ordinary n = true ∧ n ≠ s.roles.bootstrap ∧
      releasable g n = true ∧ out = after s a g n := by
  have first : entryFor s n = .ok e := by simp [entryFor,requireAttr,mem,known]; rfl
  obtain ⟨refreshed,second⟩ := lookupAgain mem known a (detach g n)
  simp only [detach] at second
  simp [dropGroup,mem,first,graph,second,okThen,required,knownValue,mapKnown,projectedGraph,droppedGraph,
    authority,unencumbered,releasable,detach,after,and_assoc]

theorem detailed_unknown (graph : s.roles.memberships = some g) (mem : n ∈ s.schema.roles)
    (unknown : s.lookup n = none) : dropGroup s a [.named n] guarded ≠ .ok out := by
  have first : entryFor s n = .error .outside := by simp [entryFor,requireAttr,mem,unknown]; rfl
  cases perm : authority a <;> unfold authority at perm <;>
    simp [dropGroup,requireAttr,mem,first,graph,perm] <;> intro h <;> contradiction

end Removal

end SQLean.RoleContract
