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

structure MembershipValid (s : State) (actor : Entry) (cmd : MembershipCommand)
    (g : MembershipGraph) (target member : Entry) (grantor : Name) : Prop where
  catalog : s.roles.memberships = some g
  targetBound : s.lookup cmd.role = some target
  memberBound : targetName s cmd.member = some member.name
  memberKnown : s.lookup member.name = some member
  ordinaryTarget : ordinary cmd.role = true
  ordinaryMember : ordinary member.name = true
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

inductive SettingScope (s : State) (actor : Entry) : Option SchemaRole → Option Name → Prop where
  | all (super : actor.flags.contains .superuser = true) : SettingScope s actor none none
  | named (bound : targetName s target = some n) (known : s.lookup n = some e)
      (normal : ordinary n = true) (auth : n = s.schema.currentUser ∨ manager actor e = true) :
      SettingScope s actor (some target) (some n)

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

private def attributedStep (s : State) (actor : Entry) (alias : RoleAlias) (create : Bool) (ref : SchemaRole)
    (attrs : List RoleAttribute) : AttrResult State := do
  let flags := attrs.filterMap fun | .flag f b => some (f,b) | _ => none
  let conn := attrs.findSome? fun | .connectionLimit n => some n | _ => none
  let expires :=  attrs.findSome? fun | .validUntil v => some v | _ => none
  let pwd := attrs.findSome? fun | .password _ v => some v | _ => none
  let parents := attrs.findSome? (fun | .members .inRole ns | .members .inGroup ns => some ns | _ => none)
  let members := attrs.findSome? (fun | .members .role ns | .members .user ns => some ns | _ => none)
  let admins := attrs.findSome? (fun | .members .admin ns => some ns | _ => none)
  let some name := targetName s ref | throw (.sql (if create then "42939" else "42704"))
  let isSuper := actor.flags.contains .superuser
  let mut entry : Entry ← if create then do
    requireAttr (isSuper || actor.flags.contains .createrole) "42501"
    requireAttr (isSuper || (!(applied [] flags).contains .superuser &&
      [RoleFlag.createdb,.replication,.bypassrls].all (fun f => !(applied [] flags).contains f || actor.flags.contains f))) "42501"
    requireAttr (ordinary name) "42939"
    requireAttr (!s.schema.roles.contains name) "42710"
    pure {createdEntry alias name flags with connectionLimit := some (-1), validUntil := some none}
    else do
      requireAttr (ordinary name) "42939"
      let e ← entryFor s name
      requireAttr (isSuper || !e.flags.contains .superuser) "42501"
      if !flags.isEmpty || conn.isSome || expires.isSome then requireAttr (alterPrivileges actor e flags) "42501"
      if pwd.isSome then requireAttr (actor.name == name || manager actor e) "42501"
      if members.isSome then requireAttr (membershipAuthority actor e) "42501"
      requireAttr (e.name != s.roles.bootstrap || flags.lookup .superuser != some false) "0A000"
      knowAttr (e.name != s.schema.currentUser || (flags.lookup .superuser).getD (e.flags.contains .superuser) == e.flags.contains .superuser)
      pure {e with flags := applied e.flags flags}
  if let some text := expires then entry := {entry with validUntil := some (some (← expiry text))}
  if let some n := conn then entry := {entry with connectionLimit := some n}
  if let some value := pwd then
    let clear := (value.getD "").isEmpty
    -- A supplied verifier might encode the empty password. Its cryptographic comparison requires separate evidence.
    knowAttr (!value.any (fun v => v.startsWith "SCRAM-SHA-256$" || (v.startsWith "md5" && v.length == 35)))
    entry := {entry with passwordFree := clear}
  let mut out := if create then created s entry else withEntry s entry
  if create then out ← createMemberships out actor name (parents.getD [])
  for r in members.getD [] do out ← grantInDefinition out actor name (← roleFor out r).name false
  for r in admins.getD [] do out ← grantInDefinition out actor name (← roleFor out r).name true
  return out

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
      (authority : SettingScope s actor cmd.target role)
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

end SQLean.RoleContract
