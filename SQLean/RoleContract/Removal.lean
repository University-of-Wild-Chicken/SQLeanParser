import SQLean.RoleContract.Spec

/-! Exact conditions and stored effects of a single DROP ROLE, USER or GROUP.
These conditions quantify over all well-formed completions. An omitted
dependency clearance is an open obligation, not evidence of a dependent. -/
namespace SQLean.RoleContract.Removal
open Advanced

structure Plan where
  alias : RoleAlias
  name : Name
  ifExists : Bool
  deriving Repr

def Plan.command (p : Plan) : RoleDDL := ⟨p.alias,.drop p.name p.ifExists⟩

def clearance (s : State) (e : Entry) (n : Name) : Bool :=
  match s.roles.memberships with
  | some g => releasable g n
  | none => e.dropClear

def allowed (s : State) (a e : Entry) (n : Name) :=
  inactiveRole s n && manager a e && unencumbered s n &&
    ordinary n && n != s.roles.bootstrap && clearance s e n

/-- IF EXISTS only discharges a missing name, after the authority check. -/
def Requirements (p : Plan) (s : State) (a : Entry) : Prop :=
  authority a = true ∧
  if p.name ∈ s.schema.roles then
    ∃ e, s.lookup p.name = some e ∧ allowed s a e p.name = true
  else p.ifExists = true

def successor (s : State) (a : Entry) (n : Name) : State :=
  match s.roles.memberships with
  | none => dropped s n
  | some g => after s a g n

def effect (p : Plan) (s : State) (a : Entry) : Option State := do
  guard (authority a)
  if p.name ∈ s.schema.roles then
    let e ← s.lookup p.name
    guard (allowed s a e p.name)
    return successor s a p.name
  else
    guard p.ifExists
    return s

theorem conditions (p : Plan) (s : State) (a : Entry) :
    (effect p s a).isSome = true ↔ Requirements p s a := by
  by_cases present : p.name ∈ s.schema.roles
  · cases found : s.lookup p.name <;> cases perm : authority a <;>
      simp [effect,Requirements,present,perm,found,guard]
    split <;> simp_all
  · cases perm : authority a <;> cases skip : p.ifExists <;>
      simp [effect,Requirements,present,perm,skip,guard]

private theorem presentOf {s : State} (wf : s.wellFormed = true) (known : s.lookup n = some e) :
    n ∈ s.schema.roles := by
  have member := List.mem_of_find?_eq_some known
  have same := List.find?_some known
  simp only [Bool.and_eq_true, State.wellFormed] at wf
  have props := List.all_eq_true.mp wf.2 _ member
  simp at props same
  exact same ▸ props.1.1

private theorem detached (free : g.clear n = true) :
    detach g n = g ∧ releasable g n = true := by
  have clean : ∀ e ∈ g.edges, e.role ≠ n ∧ e.member ≠ n ∧ e.grantor ≠ n := by
    simp [MembershipGraph.clear,MembershipGraph.attached] at free
    intro e mem
    have missing := free.2 e mem
    exact ⟨Ne.symm missing.1,Ne.symm missing.2.1,Ne.symm missing.2.2⟩
  have keep : detach g n = g := by
    have sel : g.edges.filter (fun e => e.role != n && e.member != n) = g.edges := by
      apply List.filter_eq_self.mpr
      intro e mem
      simp [(clean e mem).1,(clean e mem).2.1]
    simp [detach,sel]
  exact ⟨keep,by
    simp [releasable,keep]
    exact ⟨fun e mem => (clean e mem).2.2,List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp free).1⟩⟩

private theorem legacy {s : State} {e : Entry} (wf : s.wellFormed = true) (current : s.lookup s.schema.currentUser = some a)
    (graph : s.roles.memberships = some g) (known : s.lookup n = some e) (clear : e.dropClear = true) :
    detach g n = g ∧ releasable g n = true := by
  have same := congrArg (fun t => State.lookup t n) (projected_exact wf current graph)
  simp only [State.lookup,projected,List.find?_map,Function.comp_def] at same known
  rw [known] at same
  have valid := congrArg Entry.dropClear (Option.some.inj same)
  have name := List.find?_some known
  simp at name
  exact detached (name ▸ (show g.clear e.name = true from valid.trans clear))

private theorem authorized (perm : manager a target = true) : authority a = true := by
  unfold manager at perm
  unfold authority
  cases h : a.flags.contains .superuser <;> cases c : a.flags.contains .createrole <;>
    simp [h,c] at perm ⊢

theorem sound (ok : ordinary p.name = true) (success : effect p s a = some out) :
    Transition s a p.command out := by
  have cond := (conditions p s a).mp (by simp [success])
  obtain ⟨perm,choice⟩ := cond
  by_cases mem : p.name ∈ s.schema.roles
  · simp only [mem,↓reduceIte] at choice
    obtain ⟨e,known,good⟩ := choice
    simp [effect,perm,mem,known,good,guard] at success
    subst out
    simp only [allowed,Bool.and_eq_true,bne_iff_ne] at good
    obtain ⟨⟨⟨⟨⟨active,auth⟩,free⟩,_⟩,regular⟩,clear⟩ := good
    cases h : s.roles.memberships with
    | some g =>
      simp [successor,h]
      exact .dropDetailed (by simp [h]) ((detailed_found h mem known).mpr
        ⟨perm,active,auth,free,ok,regular,by simpa [clearance,h] using clear,rfl⟩)
    | none =>
      simp [successor,h]
      simp [unencumbered] at free
      exact .drop known auth ok active regular (by simpa [clearance,h] using clear)
        (by simpa using free.1) free.2
  · simp only [mem,↓reduceIte] at choice
    simp [effect,perm,mem,choice,guard] at success
    subst out
    have name := ((Bool.and_eq_true _ _).mp ok).1
    change SchemaContract.ordinaryRole p.name = true at name
    unfold Plan.command
    rw [choice]
    exact .missing perm mem name

/-- Only the cached effective privileges are derived. The member and
grantor identities, settings and non-derived entry data are stored. -/
def storedEntries (s : State) :=
  s.roles.entries.map (fun e => {e with admin := false, dropClear := false})

def image (s : State) :=
  (s.schema.roles, s.schema.currentUser, s.schema.sessionUser, s.schema.namespaces,
   storedEntries s, s.roles.memberships, s.roles.settings, s.roles.bootstrap, s.roles.selfGrant)

theorem refresh (s : State) (a : Entry) (g : MembershipGraph)
    (registered : s.roles.memberships = some g) : image (projected s a g) = image s := by
  simp [image,storedEntries,projected,registered,Function.comp_def]

theorem complete (wf : s.wellFormed = true) (current : s.lookup s.schema.currentUser = some a)
    (step : Transition s a p.command out) :
    ∃ next, effect p s a = some next ∧ image next = image out := by
  obtain ⟨alias,n,guarded⟩ := p
  change Transition s a ⟨alias,.drop n guarded⟩ out at step
  cases step with
  | missing perm absent _ =>
    exact ⟨s,by simp [effect,perm,absent,guard,authority],rfl⟩
  | drop known permission ok active regular clear noSchema noDb =>
    have mem := presentOf wf known
    have perm := authorized permission
    have free : unencumbered s n = true := by simp [unencumbered,noSchema,noDb]
    cases h : s.roles.memberships with
    | none =>
      exact ⟨_,by simp [effect,perm,mem,known,allowed,active,permission,free,ok,regular,
        clearance,h,clear,guard,successor],rfl⟩
    | some g =>
      obtain ⟨same,released⟩ := legacy wf current h known clear
      refine ⟨after s a g n,by simp [effect,perm,mem,known,allowed,active,permission,free,ok,regular,
        clearance,h,released,guard,successor],?_⟩
      rw [after,same,projected_exact wf current h]
      exact refresh _ _ _ (by simp [dropped,h])
  | dropDetailed graph success =>
    obtain ⟨g,h⟩ := Option.isSome_iff_exists.mp graph
    by_cases mem : n ∈ s.schema.roles
    · cases known : s.lookup n with
      | none => exact False.elim (detailed_unknown h mem known success)
      | some e =>
        obtain ⟨perm,active,permission,free,ok,regular,released,rfl⟩ :=
          (detailed_found h mem known).mp success
        exact ⟨_,by simp [effect,perm,mem,known,allowed,active,permission,free,ok,regular,
          clearance,h,released,guard,successor],rfl⟩
    · obtain ⟨perm,rfl,rfl⟩ := (detailed_missing h mem).mp success
      rw [projected_exact wf current h]
      exact ⟨_,by simp [effect,perm,mem,guard],rfl⟩


theorem possible_iff (ok : ordinary p.name = true) (wf : s.wellFormed = true)
    (current : s.lookup s.schema.currentUser = some a) :
    (∃ out, Transition s a p.command out) ↔ Requirements p s a := by
  rw [← conditions, Option.isSome_iff_exists]
  constructor
  · rintro ⟨out,step⟩
    obtain ⟨next,success,_⟩ := complete wf current step
    exact ⟨next,success⟩
  · rintro ⟨out,success⟩
    exact ⟨out,sound ok success⟩

theorem deterministic {p : Plan} (wf : s.wellFormed = true) (current : s.lookup s.schema.currentUser = some a)
    (left : Transition s a p.command x) (right : Transition s a p.command y) :
    image x = image y := by
  obtain ⟨l,hl,lx⟩ := complete wf current left
  obtain ⟨r,hr,ry⟩ := complete wf current right
  cases Option.some.inj (hl.symm.trans hr)
  exact lx.symm.trans ry

/-- Storage-level postcondition, independent of the permission caches. -/
def removeStored (s : State) (n : Name) :=
  (s.schema.roles.erase n, s.schema.currentUser, s.schema.sessionUser, s.schema.namespaces,
    ((storedEntries s).filter (·.name != n)),
    s.roles.memberships.map (fun g => (detach g n).remove n),
    s.roles.settings.map (·.dropRole n), s.roles.bootstrap, s.roles.selfGrant)

theorem erased {p : Plan} (wf : s.wellFormed = true) (current : s.lookup s.schema.currentUser = some a)
    (step : Transition s a p.command out) :
    image out = if p.name ∈ s.schema.roles then removeStored s p.name else image s := by
  obtain ⟨next,success,same⟩ := complete wf current step
  rw [← same]
  have cond := (conditions p s a).mp (by simp [success])
  obtain ⟨perm,choice⟩ := cond
  by_cases mem : p.name ∈ s.schema.roles
  · simp only [mem,↓reduceIte] at choice ⊢
    obtain ⟨e,found,valid⟩ := choice
    simp [effect,perm,mem,found,valid,guard] at success
    subst next
    cases g : s.roles.memberships <;>
      simp [successor,g,after,image,storedEntries,projected,dropped,removeStored,
        List.filter_map,Function.comp_def]
  · simp only [mem,↓reduceIte] at choice ⊢
    simp [effect,perm,mem,choice,guard] at success
    exact congrArg image success.symm

/-- A role in a closed name inventory cannot be dropped by its current
or session identity, or while it owns a namespace. -/
theorem impossible (p : Plan) (wf : s.wellFormed = true)
    (current : s.lookup s.schema.currentUser = some a)
    (present : p.name ∈ s.schema.roles)
    (conflict : p.name = s.schema.currentUser ∨ p.name = s.schema.sessionUser ∨
      p.name ∈ s.schema.namespaces.map (·.owner)) : ¬ Transition s a p.command out := by
  intro step
  obtain ⟨next,success,_⟩ := complete wf current step
  have cond := ((conditions p s a).mp (by simp [success])).2
  simp only [present,↓reduceIte] at cond
  obtain ⟨_,_,good⟩ := cond
  simp only [allowed,inactiveRole,unencumbered,Bool.and_eq_true,bne_iff_ne,
    Bool.not_eq_true'] at good
  rcases conflict with active | active | owned
  · exact good.1.1.1.1.1.1 active
  · exact good.1.1.1.1.1.2 active
  · have h := good.1.1.1.2.1
    rw [List.contains_iff_mem.mpr owned] at h
    contradiction

/-- Both a removal and a failed authorization are realizable. Neither
the actor nor the role is inferred from the table list. -/
theorem witnesses (p : Plan) (ok : ordinary p.name = true) (login : Name)
    (plain : SchemaContract.ordinaryRole login = true) (other : p.name ≠ login) :
    (∃ (s : State) (a : Entry) (out : State), s.wellFormed = true ∧
      s.lookup s.schema.currentUser = some a ∧ p.name ∈ s.schema.roles ∧ Transition s a p.command out) ∧
    (∃ (s : State) (a : Entry), s.wellFormed = true ∧
      s.lookup s.schema.currentUser = some a ∧ ∀ out, ¬ Transition s a p.command out) := by
  let user : Entry := ⟨login,[.superuser],true,false,true,none,none⟩
  let target : Entry := ⟨p.name,[],true,true,true,none,none⟩
  let db : State := ⟨⟨[login,p.name],login,login,true,[login,p.name],[]⟩,
    ⟨login,[user,target],none,none,none⟩⟩
  have goodName : SchemaContract.ordinaryRole p.name = true := ((Bool.and_eq_true _ _).mp ok).1
  have wf : db.wellFormed = true := by
    simp [db,user,target,State.wellFormed,SchemaContract.Context.wellFormed,plain,goodName,Ne.symm other]
  have session : db.lookup db.schema.currentUser = some user := by simp [db,user,State.lookup]
  constructor
  · have enabled : Requirements p db user := by
      simp [Requirements,authority,db,user,target,State.lookup,allowed,inactiveRole,manager,
        unencumbered,ownsDatabase,ok,clearance,other,Ne.symm other]
      exact .inl rfl
    obtain ⟨out,h⟩ := (possible_iff ok wf session).mpr enabled
    exact ⟨db,user,out,wf,session,by simp [db],h⟩
  · let guest : Entry := {user with flags := []}
    let limited : State := {db with roles := {db.roles with entries := [guest,target]}}
    have valid : limited.wellFormed = true := by
      simp [limited,db,user,guest,target,State.wellFormed,SchemaContract.Context.wellFormed,
        plain,goodName,Ne.symm other]
    have acting : limited.lookup limited.schema.currentUser = some guest := by simp [limited,guest,user,db,State.lookup]
    exact ⟨limited,guest,valid,acting,fun out h => by
      have auth := ((possible_iff ok valid acting).mp ⟨out,h⟩).1
      contradiction⟩

end SQLean.RoleContract.Removal
