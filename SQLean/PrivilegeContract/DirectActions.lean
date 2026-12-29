import SQLean.PrivilegeContract.Symbolic
import SQLean.PrivilegePrerequisites

/-! Conditional owner edits on named objects outside schema search.
The catalog can vary, including the owner identity, presence of each
target and grantee, and every slot of the expanded input ACL. -/
namespace SQLean.PrivilegeContract.DirectActions
open Advanced
open Lean (Json toJson)

private def supported (k : PrivilegeObjectKind) (n : Name) : Bool :=
  nameOK n && match k with
  | .schema => !n.startsWith "pg_"
  | .language => ["sql","plpgsql"].contains n
  | .database | .tablespace | .foreignServer | .foreignWrapper => true
  | _ => false

def missing : PrivilegeObjectKind → String
  | .schema => "3F000"
  | .database => "3D000"
  | _ => "42704"

private def recipient : Option Name → SchemaRole
  | none => .publicRole
  | some n => .named n

private def managed (k : PrivilegeObjectKind) (owner n : Name) : Object :=
  ⟨⟨k,n,none⟩,owner,[]⟩

/-- The names and rights are fixed before any owner or ACL is supplied.
A privilege bit cannot carry a column or an option for PUBLIC. -/
structure Action (cmd : ObjectPrivileges) where
  kind : PrivilegeObjectKind
  names : List Name
  binding : cmd.targets = .objects kind (names.map (fun n => {name := n}))
  present : names ≠ []
  supportedNames : names.all (supported kind) = true
  implicitIssuer : cmd.grantor = none
  granteeName : Option Name
  recipientBound : cmd.grantees = [recipient granteeName]
  permitted : (!(cmd.edit == .grant true) || granteeName.isSome) = true
  maskOK : maskError cmd = none
  bits : List (Name × Option Name)
  expanded : privileges (managed kind "" "") cmd.privileges = some bits
  usable : bits.all (fun p => (mask kind).contains p.1 && p.2.isNone) = true
  nonempty : bits ≠ []

def inspect? (cmd : ObjectPrivileges) : Option (Action cmd) := do
  let .objects k refs := cmd.targets | none
  let names := refs.map ConstraintRef.name
  let target ← match cmd.grantees with
    | [.named n] => do guard (nameOK n && n != "public"); pure (some n)
    | [.publicRole] => some none
    | _ => none
  let ⟨bits,expanded⟩ ← (privileges (managed k "" "") cmd.privileges).attach
  if binding : cmd.targets = .objects k (names.map (fun n => {name := n})) then
    if present : names ≠ [] then
      if available : names.all (supported k) then
        if issuer : cmd.grantor = none then
          if bound : cmd.grantees = [recipient target] then
            if allowed : !(cmd.edit == .grant true) || target.isSome then
              if ok : maskError cmd = none then
                if valid : bits.all (fun p => (mask k).contains p.1 && p.2.isNone) then
                  if nonempty : bits ≠ [] then
                    return ⟨k,names,binding,present,available,issuer,target,bound,allowed,ok,
                      bits,expanded,valid,nonempty⟩
  none

def Action.slot (a : Action cmd) (owner n : Name) (p : Name × Option Name) : Entry :=
  ⟨⟨a.kind,n,none⟩,p.2,p.1,a.granteeName,owner,false⟩

def Action.requests (a : Action cmd) (owner : Name) : List Entry :=
  a.names.flatMap fun n => a.bits.map (a.slot owner n)

def Action.next (a : Action cmd) (s : State) : State :=
  {s with acl := (a.requests s.currentUser).foldl (applyOne cmd.edit) s.acl}

/-- A closed lookup either fails, or binds every requested object in
order. Only selected objects must have direct owner grants. Rights and
grant chains on other objects may be arbitrary. -/
structure Completion (a : Action cmd) (s : State) : Prop where
  legal : wellFormed s = true
  resolved : ∀ objects, targets s cmd.targets = some objects →
    objects = a.names.map (managed a.kind s.currentUser) ∧
    (∀ o ∈ objects, o ∈ s.objects) ∧
    objects.all (fun o => o.owner == s.currentUser &&
      s.acl.all (fun e => e.object != o.id || e.grantor == o.owner)) = true

def Action.evaluate (a : Action cmd) (s : State) : Except String State :=
  if (targets s cmd.targets).isNone then .error (missing a.kind)
  else if (grantee s (recipient a.granteeName)).isNone then .error "42704"
  else .ok (a.next s)

private theorem Action.expand (a : Action cmd) (owner : Name) (ns : List Name) :
    ((ns.map (managed a.kind owner)).mapM (m := Option) fun o => do
      let requests ← privileges o cmd.privileges
      return requests.flatMap (fun (p,c) =>
        [a.granteeName].map (fun r => (⟨o.id,c,p,r,owner,false⟩ : Entry)))) =
    some (ns.map (fun n => a.bits.map (a.slot owner n))) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have h : privileges (managed a.kind owner n) cmd.privileges = some a.bits := a.expanded
    rw [List.map_cons,List.map_cons,List.mapM_cons,ih,h]
    simp [List.flatMap_def]
    induction a.bits <;> simp_all [slot,managed]

private theorem Action.translated (a : Action cmd) (s : State)
    (found : targets s cmd.targets = some (a.names.map (managed a.kind s.currentUser)))
    (known : grantee s (recipient a.granteeName) = some a.granteeName) :
    edits s cmd = some (a.requests s.currentUser) := by
  have populated : (a.names.map (managed a.kind s.currentUser)).isEmpty = false := by
    simp [a.present]
  simp only [edits,found,a.recipientBound,Option.bind_eq_bind,Option.bind_some,populated,
    List.mapM_cons,known,List.mapM_nil]
  have h := a.expand s.currentUser a.names
  simp [guard,List.flatMap_def] at h ⊢
  rw [h]
  rfl

private theorem Action.recognized (a : Action cmd) (s : State)
    (known : grantee s (recipient a.granteeName) = some r) :
    r = a.granteeName ∧ a.granteeName.all s.roles.contains = true := by
  cases n : a.granteeName with
  | none => simp [n,recipient,grantee] at known; simp [← known]
  | some u =>
    simp [n,recipient,grantee] at known
    simp [← known.2,known.1]

private theorem Action.safe (a : Action cmd) (s : State) (option : Bool)
    (edit : cmd.edit = .grant option) (wf : wellFormed s = true)
    (members : ∀ o ∈ a.names.map (managed a.kind s.currentUser), o ∈ s.objects)
    (role : a.granteeName.all s.roles.contains = true) :
    (a.requests s.currentUser).all (Symbolic.safe s option) = true := by
  refine List.all_eq_true.mpr fun e mem => ?_
  obtain ⟨n,hn,he⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have member := members _ (List.mem_map_of_mem hn)
  obtain ⟨right,column⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a.usable p hp)
  have col := Option.isNone_iff_eq_none.mp column
  have allowed : (!option || a.granteeName.isSome) = true := by
    have ok := a.permitted
    rw [edit] at ok
    cases option <;> exact ok
  simp only [Symbolic.safe,wellFormed,Bool.and_eq_true] at wf ⊢
  refine ⟨⟨wf.1.1,List.all_eq_true.mpr ?_⟩,by simp⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_,role⟩,allowed⟩,List.any_eq_true.mpr ?_⟩
  · exact wf.1.1.1.1.1.1.1.1.1.1.2
  · refine ⟨_,member,?_⟩
    simp only [slot,managed,col,Bool.and_eq_true]
    refine ⟨⟨?_,right⟩,rfl⟩
    change (a.kind == a.kind && (n == n && ((none : Option Name) == none))) = true
    simp
    cases a.kind <;> rfl

theorem Action.valid (a : Action cmd) (f : Completion a s)
    (found : targets s cmd.targets = some objects)
    (known : grantee s (recipient a.granteeName) = some role) :
    Valid s cmd (a.next s) := by
  obtain ⟨rfl,members,direct⟩ := f.resolved objects found
  obtain ⟨rfl,roles⟩ := a.recognized s known
  refine ⟨f.legal,a.maskOK,⟨_,_,found,a.translated s found known,by simp [a.implicitIssuer],
    direct,?_,rfl⟩,?_⟩
  · refine List.all_eq_true.mpr fun e mem => ?_
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact a.permitted
  · unfold next
    cases edit : cmd.edit with
    | grant opt => exact Symbolic.grant_many s opt _ (a.safe s opt edit f.legal members roles) f.legal
    | revoke opt cascade =>
      exact OwnerEdits.ColumnEffect.wellFormed ⟨opt,cascade,a.requests s.currentUser⟩ s f.legal

/-- The closed target lookup precedes recipient lookup. On success the
symbolic slot edits determine the entire successor including untouched
objects. Neither missing branch admits a concrete validity certificate. -/
theorem Action.iff_success (a : Action cmd) (f : Completion a s) :
    Valid s cmd out ↔ a.evaluate s = .ok out := by
  unfold evaluate
  cases found : targets s cmd.targets with
  | none =>
    simp only [Option.isNone_none,ite_true]
    constructor
    · intro ok
      obtain ⟨_,_,h,_⟩ := ok.transition
      rw [found] at h
      contradiction
    · intro h; contradiction
  | some objs =>
    cases known : grantee s (recipient a.granteeName) with
    | none =>
      constructor
      · intro ok
        obtain ⟨_,_,_,h,_⟩ := ok.transition
        simp [edits,found,a.recipientBound,known] at h
      · intro h; contradiction
    | some role =>
      have success := a.valid f found known
      constructor
      · intro ok
        rw [OwnerEdits.deterministic ok success]
        rfl
      · intro h
        have same : a.next s = out := Except.ok.inj h
        exact same ▸ success

def conditions := [
  "PostgreSQL 16.15 with complete target and role lookups. Check targets in order before the grantee. SQL and PL/pgSQL are trusted when selected.",
  "On successful lookup the current user owns each target, and every grant on each target is direct from that owner. Delegated grants require a different contract.",
  "Apply the slots to the expanded ACL, preserving unrelated entries and existing grant options on GRANT. REVOKE removes a slot or only its option. Hooks, locks and concurrent changes are external."]

def Action.json (a : Action cmd) (base : PrivilegePrerequisites.ObjectReport source cmd) : Json :=
  let op := match cmd.edit with
    | .grant false => "grant"
    | .grant true => "grantWithOption"
    | .revoke false _ => "revoke"
    | .revoke true _ => "removeOption"
  let action := Json.mkObj [("kind",toJson "directOwner"),("grantor",toJson "CURRENT_USER"),
    ("missingTarget",toJson (missing a.kind)),("missingGrantee",toJson "42704"),
    ("onSuccess",toJson op),("slots",toJson (a.names.flatMap fun n => a.bits.map fun bit =>
      Json.mkObj [("name",toJson n),("privilege",toJson bit.1),("grantee",toJson a.granteeName)]))]
  let report := base.json.setObjVal! "status" (toJson "valid")
  let report := report.setObjVal! "resolution" (toJson "conditional-owner-acl")
  let report := report.setObjVal! "conditions" (toJson conditions)
  report.setObjVal! "action" action

end SQLean.PrivilegeContract.DirectActions
