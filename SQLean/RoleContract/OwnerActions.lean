import SQLean.RoleContract.Owners

/-! Role changes whose effects can be described without knowing the
original setting values, flag list or membership graph. Supply the same
owner projections as for role lookup. -/
namespace SQLean.RoleContract.OwnerActions
open Advanced Owners GucContract

def actorFlag (o : Inventory) := (facts o).superuser.lookup o.actor
def actorSuper (o : Inventory) := actorFlag o == some true

/-- The settings and membership inventories can be arbitrary complete
catalogs. Database existence must agree at the connected database and
at observed or closed pg_database keys. -/
structure Completion (o : Inventory) (s : State) (actor : Entry) extends owner : Agrees o s actor where
  settings : Settings
  registered : s.roles.settings = some settings
  graph : MembershipGraph
  memberships : s.roles.memberships = some graph
  wellFormed : s.wellFormed = true
  -- A session observation can carry role facts but no database name.
  -- Real object inventories always supply a nonempty database.
  connected : o.database ≠ "" → o.database ∈ settings.databases
  present : ∀ n, o.objects.any (fun r => r.catalog == "pg_database" && r.name == n) = true →
    n ∈ settings.databases
  missing : ∀ n, ObjectOwnerContract.closed o "pg_database" n = true →
    o.objects.any (fun r => r.catalog == "pg_database" && r.name == n) = false →
    n ∉ settings.databases

theorem Completion.bootstrap (h : Completion o s actor) :
    s.roles.bootstrap ∈ s.schema.roles := by
  have wf := h.wellFormed
  simp only [State.wellFormed,Bool.and_eq_true] at wf
  exact List.contains_iff_mem.mp wf.1.1.2

theorem Completion.absentEntry (h : Completion o s actor) (n : Name)
    (unknown : n ∉ s.schema.roles) : s.lookup n = none := by
  have wf := h.wellFormed
  simp only [State.wellFormed,Bool.and_eq_true] at wf
  apply List.find?_eq_none.mpr
  intro e mem
  have present := List.contains_iff_mem.mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp wf.2 e mem)).1).1
  simp
  exact fun eq => unknown (eq ▸ present)

theorem Completion.consistent (h : Completion o s actor) :
    h.graph.wellFormed s.schema.roles = true := by
  have wf := h.wellFormed
  simp only [State.wellFormed,Bool.and_eq_true,h.memberships,Option.all_some] at wf
  have graph : graphMatches s h.graph = true := wf.1.1.1.1.2
  unfold graphMatches at graph
  simp only [Id.run] at graph
  split at graph <;> try contradiction
  simp only [pure,Bool.and_eq_true] at graph
  exact graph.1.1.1.1.1.1

theorem Completion.exactGraph (h : Completion o s actor) : projected s actor h.graph = s :=
  projected_exact h.wellFormed (h.current.symm ▸ h.acting) h.memberships

theorem Completion.flag (h : Completion o s actor) (sup : actorFlag o = some b) :
    actor.flags.contains .superuser = b := by
  have found := h.known o.actor b sup
  obtain ⟨_,other,seen,yes⟩ := found
  change s.lookup (facts o).currentUser = some other at seen
  rw [h.acting] at seen
  cases seen
  exact yes

theorem Completion.superuser (h : Completion o s actor) (sup : actorSuper o = true) :
    actor.flags.contains .superuser = true := h.flag (eq_of_beq sup)

structure Target (o : Inventory) (ref : SchemaRole) where
  name : Name
  resolved : (facts o).target ref = some name
  normal : ordinary name = true
  flag : Bool
  seen : (facts o).superuser.lookup name = some flag

def resolve? (o : Inventory) (ref : SchemaRole) : Option (Target o ref) := do
  let ⟨name,resolved⟩ ← ((facts o).target ref).attach
  if normal : ordinary name then
    let ⟨b,seen⟩ ← ((facts o).superuser.lookup name).attach
    return ⟨name,resolved,normal,b,seen⟩
  none

theorem Target.bound (t : Target o ref) (h : Completion o s actor) :
    targetName s ref = some t.name := by
  rw [← t.resolved]
  cases ref <;> simp [targetName,facts,Session.Facts.target,h.current,h.session]

theorem Target.entry (t : Target o ref) (h : Completion o s actor) :
    ∃ e : Entry, s.lookup t.name = some e ∧ e.name = t.name := by
  obtain ⟨_,e,found,_⟩ := h.known _ _ t.seen
  exact ⟨e,found,eq_of_beq (List.find?_some (p := fun x : Entry => x.name == t.name) found)⟩

inductive Change where
  | write (name : Name) (value : Option String)
  | clearEncoding
  | clearAll
  deriving Repr, BEq, Lean.ToJson

def Change.apply (c : Change) (role db : Option Name) (cfg : Settings) : Settings :=
  match c with
  | .write key value => cfg.writeName role db key value
  | .clearEncoding => afterConfig cfg role db "client_encoding" none
  | .clearAll => cfg.put role db []

abbrev Setting (super : Bool) (edit : PersistentEdit) :=
  {c : Change // ∀ cfg role db, SettingsUpdate cfg role db super edit (c.apply role db cfg)}

def setting? (super : Bool) : (edit : PersistentEdit) → Option (Setting super edit)
  | .configuration (.special .implicit (.timeZone (.value v))) => do
    if ok : numericLiteral "timezone" (zoneText v) = some true then
      return ⟨.write "TimeZone" (some (zoneText v)),fun _ _ _ => .zone ok⟩
    none
  | .configuration (.special .implicit (.timeZone .defaultZone)) =>
    some ⟨.write "TimeZone" none,fun _ _ _ => .zoneDefault⟩
  | .configuration (.special .implicit (.timeZone .localZone)) =>
    some ⟨.write "TimeZone" none,fun _ _ _ => .zoneLocal⟩
  | .configuration (.special .implicit (.names (some v))) => do
    match h : ClientEncoding.check v with
    | .ok _ => return ⟨.write "client_encoding" (some v),fun _ _ _ => .names h⟩
    | .error _ => none
  | .configuration (.special .implicit (.names none)) =>
    some ⟨.clearEncoding,fun _ _ _ => .configuration rfl⟩
  | .resetAll => if h : super = true then some ⟨.clearAll,fun _ _ _ => .resetAll (.inl h)⟩ else none
  | .reset n => do
    if h : resettable n then return ⟨.write (storedName n) none,fun _ _ _ => .reset h⟩
    none
  | .set n none => do
    if h : resettable n then return ⟨.write (storedName n) none,fun _ _ _ => .defaultValue h⟩
    none
  | .set n (some val) => do
    if key : encodingKey n then
      match h : ClientEncoding.check val with
      | .ok _ => return ⟨.write "client_encoding" (some val),fun _ _ _ => .encoding key h⟩
      | .error _ => none
    if h : appName n then return ⟨.write "application_name" (some val),fun _ _ _ => .application h⟩
    if h : numericLiteral n val = some true then
      return ⟨.write (storedName n) (some val),fun _ _ _ => .numeric h⟩
    if h : enumLiteral n val = some true then
      return ⟨.write (storedName n) (some val),fun _ _ _ => .enumeration h⟩
    if h : booleanName n then
      if on : accepts val true then return ⟨.write n.toLower (some val),fun _ _ _ => .literal h on⟩
      if off : accepts val false then return ⟨.write n.toLower (some val),fun _ _ _ => .literal h off⟩
    none
  | _ => none

inductive Effect where
  | setting (role database : Option Name) (change : Change)
  | flags (name : Name) (options : RoleOptions)
  | limit (name : Name) (value : Int)
  | clearPassword (name : Name)
  | setPassword (name : Name)
  | create (alias : RoleAlias) (name : Name)
  | unchanged
  deriving Repr, BEq

def onEntry (s : State) (name : Name) (update : Entry → State) :=
  ((s.lookup name).map update).getD s

def Effect.apply (e : Effect) (s : State) : State :=
  match e with
  | .setting role db change =>
    {s with roles := {s.roles with settings := s.roles.settings.map (change.apply role db)}}
  | .flags name opts => onEntry s name (fun entry => altered s entry opts)
  | .limit name n => onEntry s name (fun entry => OwnerSteps.limit s entry n)
  | .clearPassword name => onEntry s name (OwnerSteps.clear s)
  | .setPassword name => onEntry s name (fun e => OwnerSteps.password s e false)
  | .create alias name => OwnerSteps.add s alias name
  | .unchanged => s

/-- Keep only the presence bit in the action. Replacing an existing
password may leave this projection unchanged. -/
def Effect.password (name : Name) (free : Bool) : Effect :=
  if free then .clearPassword name else .setPassword name

theorem Effect.apply_password (known : s.lookup name = some e) (free : Bool) :
    (Effect.password name free).apply s = OwnerSteps.password s e free := by
  cases free <;> simp [password,apply,onEntry,known,OwnerSteps.clear]

def Effect.json : Effect → Lean.Json
  | .setting role db change => Lean.Json.mkObj [("kind",Lean.toJson "settings"),("role",Lean.toJson role),
      ("database",Lean.toJson db),("change",Lean.toJson change)]
  | .flags name opts => Lean.Json.mkObj [("kind",Lean.toJson "flags"),("role",Lean.toJson name),
      ("flags",Lean.toJson (opts.map fun (k,v) => (k.label,v)))]
  | .limit name n => Lean.Json.mkObj [("kind",Lean.toJson "connectionLimit"),("role",Lean.toJson name),("limit",Lean.toJson n)]
  | .setPassword name => Lean.Json.mkObj [("kind",Lean.toJson "setPassword"),("role",Lean.toJson name)]
  | .clearPassword name => Lean.Json.mkObj [("kind",Lean.toJson "clearPassword"),("role",Lean.toJson name)]
  | .create alias name => Lean.Json.mkObj [("kind",Lean.toJson "create"),("role",Lean.toJson name),
      ("flags",Lean.toJson ((initialFlags alias).map RoleFlag.label))]
  | .unchanged => Lean.Json.mkObj [("kind",Lean.toJson "unchanged")]

inductive Answer where
  | update (effect : Effect)
  | reject (code : String)
  deriving BEq, Repr

def Sound (o : Inventory) (cmd : RoleDDL) (a : Answer) : Prop :=
  ∀ s actor, Completion o s actor → match a with
  | .update effect => Transition s actor cmd (effect.apply s)
  | .reject _ => ∀ out, ¬ Transition s actor cmd out

abbrev Checked (o : Inventory) (cmd : RoleDDL) := {a : Answer // Sound o cmd a}

def database? (o : Inventory) (db : Option Name) : Option Bool := do
  let some n := db | return true
  if o.database == "" then none
  if n == o.database || o.objects.any (fun r => r.catalog == "pg_database" && r.name == n) then return true
  guard (ObjectOwnerContract.closed o "pg_database" n)
  return false

theorem Completion.database (h : Completion o s actor) (known : database? o db = some b) :
    db.all h.settings.databases.contains = b := by
  cases db with
  | none => simpa [database?] using known
  | some n =>
    by_cases empty : o.database = ""
    · simp [database?,empty,guard] at known
    cases current : n == o.database
    · cases existsDb : o.objects.any (fun r => r.catalog == "pg_database" && r.name == n)
      · cases closed : ObjectOwnerContract.closed o "pg_database" n <;>
          simp [database?,current,existsDb,closed,guard,empty] at known
        · contradiction
        simp [h.missing n closed existsDb,known]
      · simp [database?,current,existsDb,empty] at known
        simp [h.present n existsDb,known]
    · simp [database?,current,empty] at known
      simp [eq_of_beq current,h.connected empty,known]

abbrev Scope (o : Inventory) (db : Option Name) (ref : Option SchemaRole) :=
  {r : Option Name // ∀ s actor, Completion o s actor → SettingScope s actor db ref r}

def scope? (o : Inventory) (db : Option Name) (super : Bool) (flag : actorFlag o = some super) :
    (ref : Option SchemaRole) → Option (Scope o db ref)
  | none => do
    if elevated : super then
      return ⟨none,fun _ _ h => .all ((h.flag flag).trans elevated)⟩
    none
  | some ref => do
    if plain : writtenReserved ref = false then
      if self : (facts o).target ref = some o.actor then
        return ⟨o.actor,by
          intro s actor h
          have bound : targetName s ref = some o.actor := by
            cases ref <;> simp [targetName,facts,Session.Facts.target,h.current,h.session] at self ⊢ <;> exact self
          have same : s.schema.currentUser = o.actor := h.current
          rw [← same] at bound ⊢
          exact .current plain bound (same.symm ▸ h.acting)⟩
    let t ← resolve? o ref
    if auth : t.name = o.actor ∨ super = true then
      return ⟨some t.name,by
        intro s actor h
        obtain ⟨e,known,_⟩ := t.entry h
        refine .named (t.bound h) known t.normal ?_
        rcases auth with same | elevated
        · exact .inl (same.trans h.current.symm)
        · exact .inr (by simp [manager,h.flag flag,elevated])⟩
    none

def settings? (o : Inventory) (alias : RoleAlias) (cmd : RoleSetting)
    (raw : roleAction ⟨alias,.settings cmd⟩ = none) :
    Option (Checked o ⟨alias,.settings cmd⟩) := do
  let ⟨super,flag⟩ ← (actorFlag o).attach
  if allowed : alias ≠ .group then
    if denied : super = false ∧ cmd.target = none ∧ cmd.database = none then
      return ⟨.reject "42501",by
        intro s actor h out step
        cases step with
        | settings _ _ _ _ scope _ =>
          rw [denied.2.1,denied.2.2] at scope
          cases scope with
          | all ok => simp [h.flag flag,denied.1] at ok⟩
    let role ← scope? o cmd.database super flag cmd.target
    match found : database? o cmd.database with
    | none => none
    | some false => return ⟨.reject "3D000",by
        intro s actor h out step
        cases step with
        | settings _ _ cfg existsDb _ _ =>
          rw [h.registered] at cfg
          cases cfg
          rw [h.database found] at existsDb
          contradiction⟩
    | some true =>
      if let some ⟨code,bad⟩ := (literalError? cmd.edit).attach then
        return ⟨.reject code,by
          intro s actor _ out step
          cases step with
          | settings _ _ _ _ _ update => exact literalError?.excludes bad update⟩
      let change ← setting? super cmd.edit
      return ⟨.update (.setting role.val cmd.database change.val),by
        intro s actor h
        simp only [Effect.apply,h.registered,Option.map_some]
        refine .settings raw allowed h.registered (h.database found) (role.property s actor h) ?_
        rw [h.flag flag]
        exact change.property _ _ _⟩
  none

def flags? (o : Inventory) (super : actorSuper o = true) (alias : RoleAlias)
    (ref : SchemaRole) (opts : RoleOptions) :
    Option (Checked o ⟨alias,.alter ref opts⟩) := do
  let t ← resolve? o ref
  if a : alias ≠ .group then
    if nonempty : opts ≠ [] then
      if unique : (opts.map Prod.fst).Nodup then
        if keep : opts.lookup .superuser = none then
          return ⟨.update (.flags t.name opts),by
            intro s actor h
            obtain ⟨e,known,eq⟩ := t.entry h
            simp only [Effect.apply,onEntry,known,Option.map_some,Option.getD_some]
            exact .alter a (t.bound h) known (by rw [eq]; exact t.normal) nonempty unique
              (by simp [alterPrivileges,manager,h.superuser super])
              (.inr (by simp [keep])) (.inr (by simp [keep]))⟩
  none

def attributes? (o : Inventory) (super : actorSuper o = true) (alias : RoleAlias) (ref : SchemaRole) :
    (attrs : List RoleAttribute) → roleAction ⟨alias,.declaration false ref attrs⟩ = none →
    Option (Checked o ⟨alias,.declaration false ref attrs⟩)
  | [.connectionLimit n], raw => do
    let t ← resolve? o ref
    if plain : writtenReserved ref = false then
      if lower : -1 ≤ n then
        guard (n ≤ 2147483647)
        return ⟨.update (.limit t.name n),by
          intro s actor h
          obtain ⟨e,known,_⟩ := t.entry h
          simp only [Effect.apply,onEntry,known,Option.map_some,Option.getD_some]
          exact .declaration raw (OwnerSteps.setLimit (h.superuser super) plain (t.bound h) t.normal
            (h.known _ _ t.seen).1 known lower)⟩
    none
  | [.password _ value], raw => do
    guard (alias ≠ .group)
    let t ← resolve? o ref
    if plain : writtenReserved ref = false then
      if safe : passwordKnown value then
        return ⟨.update (.password t.name (clearsPassword value)),by
          intro s actor h
          obtain ⟨e,known,_⟩ := t.entry h
          simp only [Effect.apply_password known]
          exact .declaration raw (OwnerSteps.setPassword safe (h.superuser super) plain (t.bound h) t.normal
            (h.known _ _ t.seen).1 known)⟩
    none
  | _,_ => none

theorem Completion.clearSelf (h : Completion o s actor) (name issuer : Name) :
    h.graph.find (name,name,issuer) = none := by
  apply List.find?_eq_none.mpr
  intro e mem
  have wf := h.consistent
  simp only [MembershipGraph.wellFormed,Bool.and_eq_true] at wf
  have no := List.all_eq_true.mp wf.2 e mem
  simp [Membership.key] at no ⊢
  grind

theorem Completion.selfRevoke (h : Completion o s actor) (name : Name) :
    h.graph.afterRevoke (name,name,s.roles.bootstrap) none = h.graph := by
  simp [MembershipGraph.afterRevoke,MembershipGraph.replace,h.clearSelf]

def group? (o : Inventory) (super : actorSuper o = true) (ref : SchemaRole) (add : Bool)
    (member : SchemaRole) :
    Option (Checked o ⟨.group,.groupMembers ref add [member]⟩) := do
  let t ← resolve? o ref
  let m ← resolve? o member
  if same : m.name = t.name then
    if plain : writtenReserved ref = false then
      match ha : add with
      | true =>
        return ⟨.reject "0LP01",by
          intro s actor h out step
          subst add
          cases step with
          | groupMembers _ known _ changes =>
            rw [t.bound h] at known
            cases known
            cases changes with
            | cons first _ =>
              have bound : targetName s member = _ := first.memberBound
              rw [m.bound h,same] at bound
              exact first.acyclic rfl (by rw [← Option.some.inj bound]; apply MembershipGraph.refl)⟩
      | false =>
        return ⟨.update .unchanged,by
          intro s actor h
          subst add
          obtain ⟨e,known,eq⟩ := t.entry h
          have sup := h.superuser super
          have ok : MembershipValid s actor (groupCommand t.name false member) h.graph e e s.roles.bootstrap := by
            refine ⟨h.memberships,known,?_,?_,participant_of_ordinary t.normal,?_,?_,?_,h.bootstrap,?_,?_,rfl,?_⟩
            · rw [eq]; exact (m.bound h).trans (congrArg some same)
            · rw [eq]; exact known
            · rw [eq]; exact participant_of_ordinary t.normal
            · simp [membershipAuthority,sup]
            · simp [issuer,groupCommand,sup]
            · simp [issuerAuthorized,groupCommand,sup]
            · intro bad; contradiction
            · simp [restrictOK,groupCommand,eq,h.clearSelf,h.selfRevoke]
          refine .groupMembers plain (t.bound h) (by simp) (.cons ok ?_)
          simp [groupCommand,MembershipGraph.updated,eq,h.selfRevoke,h.exactGraph]
          exact .nil⟩
  none

def action? (o : Inventory) (super : actorSuper o = true) :
    (cmd : RoleDDL) → roleAction cmd = none → Option (Checked o cmd)
  | ⟨alias,.alter ref opts⟩,_ => flags? o super alias ref opts
  | ⟨alias,.declaration false ref attrs⟩,raw => attributes? o super alias ref attrs raw
  | ⟨.group,.groupMembers ref add [member]⟩,_ => group? o super ref add member
  | ⟨alias,.create name []⟩,_ => do
    if ok : ordinary name then
      match present : (facts o).superuser.lookup name with
      | some _ =>
        return ⟨.reject "42710",fun _ _ h _ =>
          OwnerSteps.duplicate (h.superuser super) ok (h.known _ _ present).1⟩
      | none =>
        if closed : ObjectOwnerContract.closed o "pg_authid" name then
          return ⟨.update (.create alias name),fun _ _ h =>
            OwnerSteps.create (h.superuser super) ok (h.absent _ closed present)⟩
        none
    none
  | ⟨_,.dropList (head :: rest) guarded⟩,_ => do
    if special : specialDrop head then
      return ⟨.reject "22023",by
        intro s actor h out step
        cases step with
        | dropList _ ok =>
          have fail := reject_special s actor head rest guarded special
          simp only [h.superuser super,Bool.true_or,↓reduceIte] at fail
          rw [fail] at ok
          contradiction⟩
    none
  | ⟨alias,.drop name guarded⟩,_ => do
    if ok : ordinary name then
      match present : (facts o).superuser.lookup name with
      | some _ =>
        if active : name = o.actor ∨ name = o.sessionUser then
          return ⟨.reject "55006",by
            intro s actor h out
            obtain ⟨mem,e,known,_⟩ := h.known _ _ present
            refine OwnerSteps.activeDrop (h.superuser super) mem known ?_
            rcases active with eq | eq <;> simp [inactiveRole,h.current,h.session,facts,eq]⟩
        none
      | none =>
        if closed : ObjectOwnerContract.closed o "pg_authid" name then
          if skip : guarded then
            return ⟨.update .unchanged,by
              intro s actor h
              subst guarded
              exact .missing (by simp [h.superuser super]) (h.absent _ closed present)
                ((Bool.and_eq_true _ _).mp ok).1⟩
          else return ⟨.reject "42704",by
            intro s actor h out
            have required : guarded = false := by simpa using skip
            subst guarded
            exact OwnerSteps.absentDrop (h.superuser super) (h.absent _ closed present)
              (h.absentEntry _ (h.absent _ closed present))⟩
        none
    none
  | _,_ => none

/-- Effective ADMIN is never reflexive for a non-superuser. This
also holds for actors with CREATEROLE or SET privileges. The original
entry agrees with the projection from the full membership graph. -/
theorem Completion.noSelfAdmin (h : Completion o s actor)
    (low : actor.flags.contains .superuser = false) : actor.admin = false := by
  have known : s.lookup s.schema.currentUser = some actor := h.current.symm ▸ h.acting
  have mapped := congrArg (fun t => State.lookup t s.schema.currentUser) h.exactGraph
  simp only [State.lookup,projected,List.find?_map,Function.comp_def] at mapped
  unfold State.lookup at known
  rw [known] at mapped
  have eq := Option.some.inj mapped
  have admin := congrArg Entry.admin eq.symm
  simpa [low,MembershipGraph.admin] using admin

theorem Completion.selfTarget (h : Completion o s actor) (flag : actorFlag o = some b)
    (self : (facts o).target ref = some o.actor) :
    targetName s ref = some s.schema.currentUser ∧ s.schema.currentUser ∈ s.schema.roles ∧
    s.lookup s.schema.currentUser = some actor := by
  rw [h.current]
  refine ⟨?_,(h.known o.actor b flag).1,h.acting⟩
  change targetName s ref = some o.actor
  rw [← self]; cases ref <;> simp [targetName,Session.Facts.target,h.current,h.session,facts]

def ordinarySelf? (o : Inventory) (low : actorFlag o = some false) :
    (cmd : RoleDDL) → roleAction cmd = none → Option (Checked o cmd)
  | ⟨alias,.declaration false ref [.password _ value]⟩,raw => do
    guard (alias ≠ .group)
    if plain : writtenReserved ref = false then
      if self : (facts o).target ref = some o.actor then
        if safe : passwordKnown value then
          return ⟨.update (.password o.actor (clearsPassword value)),by
            intro s actor h
            obtain ⟨bound,present,known⟩ := h.selfTarget low self
            simp only [Effect.apply_password (show s.lookup o.actor = some actor from h.acting)]
            exact .declaration raw (OwnerSteps.selfPassword safe plain bound present known)⟩
    none
  | ⟨alias,.alter ref opts⟩,_ => do
    guard (alias ≠ .group && !opts.isEmpty && (opts.map Prod.fst).Nodup)
    guard (!writtenReserved ref)
    if self : (facts o).target ref = some o.actor then
      return ⟨.reject "42501",by
        intro s actor h out step
        have bound : targetName s ref = some o.actor := by
          rw [← self]; cases ref <;> simp [targetName,Session.Facts.target,h.current,h.session,facts]
        cases step with
        | alter _ named found _ _ _ auth =>
          rw [bound] at named
          cases named
          rw [show s.lookup o.actor = some actor from h.acting] at found
          cases found
          simp [alterPrivileges,manager,h.flag low,h.noSelfAdmin (h.flag low)] at auth⟩
    none
  | ⟨_,.declaration false ref [.connectionLimit n]⟩,_ => do
    if plain : writtenReserved ref = false then
      if self : (facts o).target ref = some o.actor then
        if lower : -1 ≤ n then
          guard (n ≤ 2147483647)
          return ⟨.reject "42501",by
            intro s actor h out step
            obtain ⟨bound,present,known⟩ := h.selfTarget low self
            cases step with
            | declaration _ ok =>
              rw [OwnerSteps.denyOwnLimit plain bound present known (h.flag low)
                (h.noSelfAdmin (h.flag low)) lower] at ok
              contradiction⟩
    none
  | _,_ => none

def decide? (o : Inventory) : (cmd : RoleDDL) → roleAction cmd = none → Option (Checked o cmd)
  | ⟨alias,.settings cmd⟩,raw => settings? o alias cmd raw
  | cmd,raw =>
    if super : actorSuper o then action? o super cmd raw
    else if low : actorFlag o = some false then ordinarySelf? o low cmd raw
    else none

def inventory? (source : String) : Option Inventory := do
  let o ← Owners.inventory? source
  -- A closed absence for the connected database admits no completion.
  guard (!ObjectOwnerContract.closed o "pg_database" o.database ||
    o.objects.any (fun r => r.catalog == "pg_database" && r.name == o.database))
  guard (ObjectOwnerContract.legal o && o.roles.all (fun r => SchemaContract.ordinaryRole r.name))
  return o

structure Certificate (source : String) (cmd : RoleDDL) where
  owners : Inventory
  supplied : inventory? source = some owners
  result : Checked owners cmd

def check? (source : String) (cmd : RoleDDL) : Option (Certificate source cmd) := do
  let ⟨o,supplied⟩ ← (inventory? source).attach
  let initial ← Prerequisites.check? ⟨none,none⟩ cmd
  return ⟨o,supplied,← decide? o cmd initial.raw⟩

def conditions := [
  "One legal ownership inventory reports actor, session user and role flags. Only closed pg_authid and pg_database names justify absence. Use a complete consistent role graph and settings catalog for the symbolic action. Locks, hooks, concurrent changes and commit are external."]

end SQLean.RoleContract.OwnerActions
