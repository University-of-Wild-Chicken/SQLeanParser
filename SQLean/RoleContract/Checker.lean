import SQLean.RoleContract.Spec
import SQLean.GucContract.Checker
import SQLean.SelectContract.ExpressionChecker

namespace SQLean.RoleContract
open Advanced SelectContract

private def needs (p : Prop) [Decidable p] (failure : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error failure

private def denied := invalid "role.privilege" "The current role lacks the required role attribute or ADMIN option"
private def unknown := unsupported "role.catalog" "The role and privilege snapshot must include the current and target role"
private def unknownRole (s : State) (name : Name) :=
  if s.schema.roles.contains name then unknown else invalid "postgresql.42704" "The target role does not exist"
private def missingPublic := invalid "postgresql.42704" "PUBLIC does not identify an existing role"
private def systemName (s : State) (name : Name) :=
  -- A caller may know the role exists but supply no attributes for it.
  if s.schema.roles.contains name && (s.lookup name).isNone then unknown
  else invalid "postgresql.42939" "PostgreSQL reserves role names beginning with pg_"
private def reserved := invalid "role.reserved" "PostgreSQL reserves this role name"
private def dup := invalid "role.duplicate" "The requested role name already exists"
private def active := invalid "role.in_use" "Cannot drop or rename the current or session role"
private def repeated := invalid "postgresql.42601" "Conflicting or redundant role attributes"

private structure CheckedMembership (s : State) (actor : Entry) (cmd : MembershipCommand) where
  graph : MembershipGraph
  target : Entry
  member : Entry
  grantor : Name
  valid : MembershipValid s actor cmd graph target member grantor

private def membership (s : State) (actor : Entry) (cmd : MembershipCommand) :
    Except Failure (CheckedMembership s actor cmd) := do
  match graph : s.roles.memberships with
  | none => throw (unsupported "membership.graph" "Supply the complete pg_auth_members graph and database CREATE privileges")
  | some g =>
    match targetBound : s.lookup cmd.role, resolved : targetName s cmd.member with
    | none, _ => throw (unknownRole s cmd.role)
    | _, none => throw missingPublic
    | some target, some name =>
      match memberKnown : s.lookup name with
      | none => throw (unknownRole s name)
      | some member =>
        let ⟨eq⟩ ← needs (member.name = name) unknown
        let ⟨tOK⟩ ← needs (membershipParticipant cmd.role = true) (unsupported "membership.system" "Unsupported membership target")
        let ⟨mOK⟩ ← needs (membershipParticipant member.name = true) (unsupported "membership.system" "Unsupported membership recipient")
        let ⟨auth⟩ ← needs (membershipAuthority actor target = true) denied
        match bound : issuer s g actor cmd with
        | none => throw (unsupported "membership.issuer" "Supply an unambiguous inherited or explicit grantor")
        | some name =>
          let ⟨known⟩ ← needs (name ∈ s.schema.roles) (invalid "membership.issuer" "The grantor does not exist")
          let ⟨ok⟩ ← needs (issuerAuthorized s g actor cmd name = true) denied
          let ⟨cycle⟩ ← needs ((cmd.edit matches .grant _) → member.name ∉ g.closure cmd.role (fun _ => true))
            (invalid "membership.cycle" "The membership would create a cycle")
          let ⟨chain⟩ ← needs (supportedGrant s g cmd member.name name = true)
            (unsupported "membership.grant_chain" "This ADMIN grant requires a deeper independent issuer chain")
          let ⟨deps⟩ ← needs (restrictOK g cmd member.name name = true)
            (invalid "membership.dependencies" "RESTRICT prevents removal of dependent grants")
          return ⟨g,target,member,name,⟨graph,targetBound,eq ▸ resolved,eq ▸ memberKnown,tOK,mOK,auth,bound,known,ok,cycle,chain,deps⟩⟩

/-- ALTER GROUP resolves every member against the input catalog before
changing an edge. Projecting the graph can change a role's administrative
privileges, but cannot create a missing role or change the active users. -/
theorem GroupChanges.resolved (steps : GroupChanges actor role grantor add s members out)
    (member : SchemaRole) (present : member ∈ members) :
    ∃ name, targetName s member = some name ∧ (s.lookup name).isSome = true := by
  induction steps with
  | nil => contradiction
  | @cons state ref graph target entry rest after step _ ih =>
    rcases List.mem_cons.mp present with same | later
    · subst member
      exact ⟨entry.name,step.memberBound,by rw [step.memberKnown]; rfl⟩
    · obtain ⟨name,bound,known⟩ := ih later
      refine ⟨name,?_,?_⟩
      · cases member <;> exact bound
      · simpa only [State.lookup,projected,List.find?_map,Function.comp_def,Option.isSome_map] using known

private def groupChanges (actor : Entry) (role issuer : Name) (add : Bool) (s : State) :
    (refs : List SchemaRole) → Except Failure {out // GroupChanges actor role issuer add s refs out}
  | [] => pure ⟨s,.nil⟩
  | ref :: rest => do
    let cmd := groupCommand role add ref
    let proof ← membership s actor cmd
    let ⟨fixed⟩ ← needs (proof.grantor = issuer)
      (unsupported "membership.batch_issuer" "All members need the same group grantor")
    let next := projected s actor (proof.graph.updated role proof.member.name issuer
      (proof.member.flags.contains .inheritRole) cmd.edit)
    let tail ← groupChanges actor role issuer add next rest
    return ⟨tail.val,.cons (fixed ▸ proof.valid) tail.property⟩

private def memberChanges (actor : Entry) (role issuer : Name) (grantor : Option SchemaRole) (edit : MembershipEdit)
    (s : State) : (refs : List SchemaRole) → Except Failure {out // MemberChanges actor role issuer grantor edit s refs out}
  | [] => pure ⟨s,.nil⟩
  | ref :: rest => do
    let proof ← membership s actor ⟨role,ref,grantor,edit⟩
    let ⟨fixed⟩ ← needs (proof.grantor = issuer)
      (unsupported "membership.batch_issuer" "Each member of a granted role needs the same grantor")
    let next := projected s actor (proof.graph.updated role proof.member.name issuer (proof.member.flags.contains .inheritRole) edit)
    let tail ← memberChanges actor role issuer grantor edit next rest
    return ⟨tail.val,.cons (fixed ▸ proof.valid) tail.property⟩

private def grantedRoles (actor : Entry) (m : MembershipList) (edit : MembershipEdit) (s : State) :
    (targets : List MembershipTarget) → Except Failure {out // GrantedRoles actor m edit s targets out}
  | [] => pure ⟨s,.nil⟩
  | ⟨_,_::_⟩ :: _ => throw (invalid "postgresql.0LP01" "Column names cannot be included in a role membership")
  | ⟨n,[]⟩ :: rest => do
    match members : m.members with
    | [] => throw (invalid "membership.members" "Expected at least one role member")
    | first :: refs =>
      let head ← membership s actor ⟨n,first,m.grantor,edit⟩
      let next := projected s actor (head.graph.updated n head.member.name head.grantor (head.member.flags.contains .inheritRole) edit)
      let group ← memberChanges actor n head.grantor m.grantor edit next refs
      let tail ← grantedRoles actor m edit group.val rest
      return ⟨tail.val,.cons (members ▸ MemberChanges.cons head.valid group.property) tail.property⟩

private def resetKey (n : Name) : Except Failure (PLift (resettable n = true)) :=
  needs (resettable n = true) (unsupported "guc_name" "The setting needs a persistent reset contract")

private def booleanKey (n : Name) : Except Failure (PLift (booleanName n = true)) :=
  needs (booleanName n = true) (unsupported "guc_name" "The setting is outside the registered Boolean USERSET settings")

def settingsEdit (cfg : Settings) (role db : Option Name) (super : Bool) :
    (edit : PersistentEdit) → Except Failure {out // SettingsUpdate cfg role db super edit out}
  | .configuration (.special .implicit (.timeZone (.value v))) => do
    match h : numericLiteral "timezone" (zoneText v) with
    | some true => return ⟨_,.zone h⟩
    | some false => throw (invalid "postgresql.22023" "Invalid time zone offset")
    | none => throw (unsupported "role.parameter" "Time zone name or offset requires additional evidence")
  | .configuration (.special .implicit (.timeZone .defaultZone)) => .ok ⟨_,.zoneDefault⟩
  | .configuration (.special .implicit (.timeZone .localZone)) => .ok ⟨_,.zoneLocal⟩
  | .configuration (.special .implicit (.names (some v))) => do
    match h : ClientEncoding.check v with
    | .ok _ => return ⟨_,.names h⟩
    | .error code => throw (invalid ("postgresql." ++ code) "Client encoding negotiation failed")
  | .configuration cmd => do
    match h : persistentValue cfg role db super cmd with
    | .ok (_,_) => return ⟨_,.configuration h⟩
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL rejects this persistent parameter edit")
    | .error .outside => throw (unsupported "role.parameter" "Additional parameter catalog or value-hook evidence is required")
  | .resetAll => do
    let ⟨ok⟩ ← needs (super = true ∨ allUserSet cfg role db = true)
      (unsupported "role.reset_all" "An ordinary user's RESET ALL must account for contexts of all stored settings")
    return ⟨_,.resetAll ok⟩
  | .reset n => do
    let ⟨k⟩ ← resetKey n
    return ⟨_,.reset k⟩
  | .set n none => do
    let ⟨k⟩ ← resetKey n
    return ⟨_,.defaultValue k⟩
  | .set n (some v) => do
    if key : encodingKey n then
      match h : ClientEncoding.check v with
      | .ok _ => return ⟨_,.encoding key h⟩
      | .error code => throw (invalid ("postgresql." ++ code) "Client encoding negotiation failed")
    if h : appName n = true then return ⟨_,.application h⟩
    match h : numericLiteral n v with
    | some true => return ⟨_,.numeric h⟩
    | some false => throw (invalid "postgresql.22023" "Invalid value for a numeric configuration parameter")
    | none => pure ()
    match h : enumLiteral n v with
    | some true => return ⟨_,.enumeration h⟩
    | some false => throw (invalid "postgresql.22023" "Invalid value for an enumerated configuration parameter")
    | none => pure ()
    let ⟨k⟩ ← booleanKey n
    if h : GucContract.accepts v true then return ⟨_,.literal k h⟩
    if h : GucContract.accepts v false then return ⟨_,.literal k h⟩
    throw (invalid "postgresql.22023" "Invalid value for a Boolean configuration parameter")
  | .fromCurrent n => do
    let k ← GucContract.key n
    match h : cfg.current with
    | none => throw (unsupported "role.current_guc" "FROM CURRENT requires the session's actual effective Boolean values")
    | some _ => return ⟨_,.fromCurrent k.property h⟩

private def settingScope (s : State) (actor : Entry) (db : Option Name) : (t : Option SchemaRole) →
    Except Failure {role // SettingScope s actor db t role}
  | none => do
    if super : actor.flags.contains .superuser = true then return ⟨none,.all super⟩
    match boundDb : db with
    | none => throw denied
    | some name =>
      if !(s.roles.settings.any (·.databases.contains name)) then
        throw (invalid "postgresql.3D000" "The database does not exist")
      match access : databaseRoleAccess? s name with
      | none => throw (unsupported "role.database_owner" "Supply the database owner and effective memberships")
      | some false => throw (invalid "postgresql.42501" "The current role does not own the database")
      | some true => return ⟨none,boundDb.symm ▸ SettingScope.database access⟩
  | some target => do
    match bound : targetName s target with
    | none => throw missingPublic
    | some name =>
      if plain : writtenReserved target = false then
        if self : name = s.schema.currentUser then
          if known : s.lookup s.schema.currentUser = some actor then
            return ⟨some s.schema.currentUser,.current plain (bound.trans (congrArg some self)) known⟩
      if name.startsWith "pg_" then throw (systemName s name)
      match known : s.lookup name with
      | none => throw (unknownRole s name)
      | some e =>
        let ⟨ok⟩ ← needs (ordinary name = true) (unsupported "role.system" "An ordinary target role is required")
        let ⟨allowed⟩ ← needs (name = s.schema.currentUser ∨ manager actor e = true) denied
        return ⟨some name, .named bound known ok allowed⟩

private def checkEdit (s : State) (actor : Entry) : (cmd : RoleDDL) → Except Failure {out // Transition s actor cmd out}
  | ⟨alias,.declaration create ref attrs⟩ => do
    let raw ← needs (roleAction ⟨alias,.declaration create ref attrs⟩ = none) (invalid "role.action" "Invalid written role attribute")
    match step : declarationStep s actor alias create ref attrs with
    | .ok out => return ⟨out,.declaration raw.down step⟩
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Role attribute or catalog precondition failed")
    | .error .outside => throw (unsupported "role.attributes" "The authorization, credential classification or timestamp needs more evidence")
  | ⟨alias,.dropList refs guarded⟩ => do
    let raw ← needs (roleAction ⟨alias,.dropList refs guarded⟩ = none) (invalid "role.action" "Invalid written role list")
    match step : dropGroup s actor refs guarded with
    | .ok out => return ⟨out,.dropList raw.down step⟩
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Role name, permission or dependency precondition failed")
    | .error .outside => throw (unsupported "role.dependencies" "The role and shared dependency inventory must cover this deletion")
  | ⟨_,.renameSpec ..⟩ => throw (invalid "postgresql.42939" "Special role specifiers cannot be used as ordinary role names")
  | ⟨alias,.settings cmd⟩ => do
    let ⟨raw⟩ ← needs (roleAction ⟨alias,.settings cmd⟩ = none) (invalid "postgresql.42601" "Malformed role setting")
    let ⟨a⟩ ← needs (alias ≠ .group) (unsupported "role.group" "ALTER GROUP has no SET clause")
    match declared : s.roles.settings with
    | none => throw (unsupported "role.settings" "Supply roleCatalog.settings with persistent role/database configuration")
    | some cfg =>
      let scope ← settingScope s actor cmd.database cmd.target
      let ⟨db⟩ ← needs (cmd.database.all cfg.databases.contains = true) (invalid "postgresql.3D000" "The database does not exist")
      let change ← settingsEdit cfg scope.val cmd.database (actor.flags.contains .superuser) cmd.edit
      return ⟨_,.settings raw a declared db scope.property change.property⟩
  | ⟨.group,.groupMembers ref add members⟩ => do
    -- ALTER GROUP applies the written-name restriction before membership lookup.
    let ⟨allowed⟩ ← needs (writtenReserved ref = false) (match ref with
      | .named n => systemName s n
      | _ => reserved)
    match h : targetName s ref with
    | none => throw missingPublic
    | some n =>
      match hm : members with
      | [] => throw (invalid "group.members" "Expected a nonempty member list")
      | first :: rest =>
        -- AlterRole checks authority on the group before resolving the
        -- whole member list. A missing recipient precedes any cycle.
        if s.roles.memberships.isSome then
          let some target := s.lookup n | throw (unknownRole s n)
          unless membershipAuthority actor target do throw denied
          for member in first :: rest do
            let some name := targetName s member | throw missingPublic
            unless s.schema.roles.contains name do throw (unknownRole s name)
        let cmd := groupCommand n add first
        let head ← membership s actor cmd
        let next := projected s actor (head.graph.updated n head.member.name head.grantor
          (head.member.flags.contains .inheritRole) cmd.edit)
        let tail ← groupChanges actor n head.grantor add next rest
        return ⟨tail.val,.groupMembers allowed h (by simp [hm]) (hm ▸ GroupChanges.cons head.valid tail.property)⟩
  | ⟨_,.groupMembers ..⟩ => throw (unsupported "group.alias" "Group member lists require ALTER GROUP")
  | ⟨.role,.membershipList m⟩ => do
    match h : m.options.resolve with
    | none => throw (invalid "postgresql.42601" "Unrecognized role membership option")
    | some edit =>
      let ⟨members⟩ ← needs (m.members ≠ []) (invalid "membership.members" "Expected role members")
      let ⟨targets⟩ ← needs (m.targets ≠ []) (invalid "membership.targets" "Expected granted roles")
      -- GrantRole resolves the grantor and all recipients before the target list.
      for ref in m.grantor.toList ++ m.members do
        let some n := targetName s ref | throw missingPublic
        unless s.schema.roles.contains n do throw (invalid "postgresql.42704" "The referenced role does not exist")
      let result ← grantedRoles actor m edit s m.targets
      return ⟨result.val,.membershipList h members targets result.property⟩
  | ⟨_,.membershipList _⟩ => throw (unsupported "membership.alias" "GRANT and REVOKE have no USER or GROUP alias")
  | ⟨.role,.membership cmd⟩ => do
    let result ← membership s actor cmd
    return ⟨_,.membership result.valid⟩
  | ⟨_,.membership _⟩ => throw (unsupported "membership.alias" "GRANT and REVOKE have no USER or GROUP alias")
  | ⟨alias,.create name opts⟩ => do
    if detailed : tracksRoleAttributes s then
      let attrs := opts.map (fun (f,b) => RoleAttribute.flag f b)
      let ⟨raw⟩ ← needs (roleAction ⟨alias,.declaration true (.named name) attrs⟩ = none)
        (invalid "postgresql.42939" "Reserved role name")
      match h : declarationStep s actor alias true (.named name) attrs with
      | .ok out => return ⟨out,.createDetailed detailed raw h⟩
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Role creation failed")
      | .error .outside => throw (unsupported "role.attributes" "Creating the role needs additional catalog information")
    let ⟨legacy⟩ ← needs (tracksRoleAttributes s = false) unknown
    let ⟨distinct⟩ ← needs ((opts.map Prod.fst).Nodup) repeated
    let ⟨ok⟩ ← needs (ordinary name = true) reserved
    let ⟨unused⟩ ← needs (name ∉ s.schema.roles) dup
    if authority : actor.flags.contains .superuser = true then
      return ⟨_, .create legacy authority ok unused distinct⟩
    else if actor.flags.contains .createrole then
      let enabled := applied [] opts
      if enabled.contains .superuser ||
          [RoleFlag.createdb, .replication, .bypassrls].any (fun f => enabled.contains f && !actor.flags.contains f) then
        throw denied
      throw (unsupported "role.implicit_membership" "Non-superuser creation grants the creator ADMIN and depends on createrole_self_grant")
    else throw denied
  | ⟨alias,.alter target opts⟩ => do
    let ⟨aliasOK⟩ ← needs (alias ≠ .group) (unsupported "role.group" "ALTER GROUP supports rename and membership forms")
    if let .named n := target then
      if n.startsWith "pg_" then throw (systemName s n)
    let ⟨nonempty⟩ ← needs (opts ≠ []) (unsupported "role.options" "Supply a Boolean role attribute")
    let ⟨distinct⟩ ← needs ((opts.map Prod.fst).Nodup) repeated
    match bound : targetName s target with
    | none => throw missingPublic
    | some name =>
      match known : s.lookup name with
      | none => throw (unknownRole s name)
      | some e =>
        let ⟨ok⟩ ← needs (ordinary e.name = true) reserved
        let ⟨allowed⟩ ← needs (alterPrivileges actor e opts = true) denied
        let ⟨boot⟩ ← needs (e.name ≠ s.roles.bootstrap ∨ opts.lookup .superuser ≠ some false)
          (invalid "postgresql.0A000" "The bootstrap role must remain SUPERUSER")
        let ⟨keep⟩ ← needs (e.name ≠ s.schema.currentUser ∨ (opts.lookup .superuser).getD (e.flags.contains .superuser) = e.flags.contains .superuser)
          (unsupported "role.current_superuser" "Changing current-user superuser status requires recomputing effective database permissions")
        return ⟨_, .alter aliasOK bound known ok nonempty distinct allowed boot keep⟩
  | ⟨_,.rename name newName⟩ => do
    match known : s.lookup name with
    | none => throw (unknownRole s name)
    | some e =>
      let ⟨allowed⟩ ← needs (manager actor e = true) denied
      let ⟨oldOK⟩ ← needs (ordinary name = true) reserved
      let ⟨newOK⟩ ← needs (ordinary newName = true) reserved
      let ⟨unused⟩ ← needs (newName ∉ s.schema.roles) dup
      let ⟨free⟩ ← needs (inactiveRole s name = true) active
      let ⟨pwd⟩ ← needs (e.passwordFree = true) (unsupported "role.credential" "Renaming a role can clear a name-salted MD5 password")
      return ⟨_, .rename known allowed oldOK newOK unused free pwd⟩
  | ⟨_,.drop name cond⟩ => do
    if graph : s.roles.memberships.isSome then
      match h : dropGroup s actor [.named name] cond with
      | .ok out => return ⟨out,.dropDetailed graph h⟩
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Role removal failed")
      | .error .outside => throw (unsupported "role.dependencies" "Dropping this role requires its shared dependency inventory")
    let ⟨authority⟩ ← needs ((actor.flags.contains .superuser || actor.flags.contains .createrole) = true) denied
    if absent : name ∉ s.schema.roles then
      let ⟨ok⟩ ← needs (SchemaContract.ordinaryRole name = true) reserved
      if h : cond = true then return ⟨s,h ▸ .missing authority absent ok⟩ else throw (unknownRole s name)
    match known : s.lookup name with
    | none => throw unknown
    | some e =>
      let ⟨ok⟩ ← needs (ordinary name = true) (unsupported "role.system" "Dropping predefined roles requires their cluster catalog state")
      let ⟨allowed⟩ ← needs (manager actor e = true) denied
      let ⟨free⟩ ← needs (inactiveRole s name = true) active
      let ⟨regular⟩ ← needs (name ≠ s.roles.bootstrap) (unsupported "role.bootstrap" "Dropping the bootstrap role is outside the profile")
      let ⟨noSchema⟩ ← needs (name ∉ s.schema.namespaces.map (·.owner)) (invalid "role.owner" "The role owns a schema")
      let ⟨noDb⟩ ← needs (ownsDatabase s name = false) (invalid "role.database_owner" "The role owns a database")
      let ⟨clear⟩ ← needs (e.dropClear = true) (unsupported "role.dependencies" "DROP requires a role free of shared dependencies and memberships")
      return ⟨_, .drop known allowed ok free regular clear noSchema noDb⟩

def check (schemas : Option SchemaContract.Context) (catalog : Option Catalog) (cmd : RoleDDL) (fuel : Nat := 1024) :
    Except Failure (Certificate schemas catalog cmd) := do
  if fuel == 0 then throw exhausted
  if let some code := roleAction cmd then
    throw (invalid ("postgresql." ++ code) "PostgreSQL rejects the written role name or option during raw parse actions")
  if let .membershipList m := cmd.edit then
    if m.options.resolve.isNone then throw (invalid "postgresql.42601" "Unrecognized role membership option")
  match h : schemas, k : catalog with
  | some schema, some roles =>
    let s : State := ⟨schema,roles⟩
    let ⟨wf⟩ ← needs (s.wellFormed = true) (unsupported "role.catalog" "Malformed role or schema snapshot")
    match found : s.lookup schema.currentUser with
    | none => throw unknown
    | some actor =>
      let ⟨output, derivation⟩ ← checkEdit s actor cmd
      let ⟨wf'⟩ ← needs (output.wellFormed = true) (unsupported "role.successor" "Malformed successor role catalog")
      return ⟨s,h,k,wf,actor,found,output,wf',derivation⟩
  | _, _ => throw unknown

end SQLean.RoleContract
