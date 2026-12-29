import SQLean.CatalogObjectContract.Lookup

/-! Object-address checks using dependency and type pair facts without
requiring old descriptions or the initial and current ACL vectors. -/
namespace SQLean.CatalogObjectContract.Dependencies
open Advanced
open Lean (Json toJson fromJson?)
deriving instance Lean.FromJson, Lean.ToJson for Link

structure Facts where
  links : List Link
  members? : Option (List RenameContract.Member) := none
  casts? : Option (List TypePair) := none
  transforms? : Option (List TypePair) := none
  closedCasts? : Option (List (Nat × Nat)) := none
  closedTransforms? : Option (List (Nat × Nat)) := none
  deriving Lean.FromJson, Lean.ToJson

structure Input where
  only : Bool
  membersKnown : Bool
  catalog : State
  links : List Link

def read? (source : String) : Option Input := do
  let doc ← (Json.parse source).toOption
  let raw ← (doc.getObjVal? "objectDependencies").toOption
  let facts : Facts ← (fromJson? raw).toOption
  guard (toJson facts == raw)
  let fields ← doc.getObj?.toOption
  let (only,s) ← Lookup.inventory? (Json.obj (fields.erase "objectDependencies")).compress
  guard (only || facts.members?.isNone)
  let inventory := {s.inventory with members := facts.members?.getD s.inventory.members}
  let c :=
    {s with
      inventory
      casts := facts.casts?.getD []
      transforms := facts.transforms?.getD []
      closedCasts? := facts.closedCasts?, closedTransforms? := facts.closedTransforms?}
  guard (legal c && (facts.links.map Link.address).Nodup && facts.links.all fun m =>
    m.address.subId == 0 && 0 < m.address.oid && m.address.oid < 4294967296 &&
    !m.address.catalog.isEmpty && m.emptyPrivileges?.isSome == decide (m.address.oid < 16384) &&
    m.extension.all (fun e => (RenameContract.object? c.inventory "pg_extension" e).isSome))
  return ⟨only,!only || facts.members?.isSome,c,facts.links⟩

def Input.observed (i : Input) (a : Address) := i.links.find? (·.address == a)

def supported (i : Input) : ObjectReference → Bool
  | .cast .. | .transform .. => true
  | .attached .. | .constraint .. => i.membersKnown
  | other => Lookup.determined i.only i.catalog other

def Relevant (i : Input) (s : State) : ObjectReference → Prop
  | .cast .. => s.casts = i.catalog.casts ∧ s.closedCasts? = i.catalog.closedCasts?
  | .transform .. => s.transforms = i.catalog.transforms ∧ s.closedTransforms? = i.catalog.closedTransforms?
  | .constraint .. | .attached .. => s.inventory.members = i.catalog.inventory.members
  | _ => True

/-- Only the listed links and the registered rows relevant to this target
are fixed. Descriptions and ACLs on user objects can vary independently. -/
structure Agrees (i : Input) (s : State) (t : ObjectReference) : Prop where
  base : Lookup.slice i.only s = Lookup.slice i.only i.catalog
  rows : Relevant i s t
  observed : ∀ a m, i.observed a = some m → memberLink s a = some m

theorem Agrees.owner (h : Agrees i s t) : s.inventory.owners = i.catalog.inventory.owners :=
  congrArg (fun u => u.inventory.owners) h.base

theorem Agrees.same (h : Agrees i s t) (ok : supported i t = true) :
    resolve s t = resolve i.catalog t := by
  have rows := h.rows
  have parent (known : s.inventory.members = i.catalog.inventory.members) :
      {Lookup.slice i.only s with
        inventory := {(Lookup.slice i.only s).inventory with members := s.inventory.members}} =
      {Lookup.slice i.only i.catalog with
        inventory := {(Lookup.slice i.only i.catalog).inventory with members := i.catalog.inventory.members}} := by
    simp only [h.base,known]
  cases t
  case attached k path n =>
    have r := congrArg (fun x => resolve x (.attached k path n)) (parent rows)
    exact r
  case constraint dom path n =>
    have r := congrArg (fun x => resolve x (.constraint dom path n)) (parent rows)
    exact r
  case cast a b =>
    simp only [Relevant] at rows
    let enrich := fun x : State => {Lookup.slice i.only x with casts := x.casts, closedCasts? := x.closedCasts?}
    have eq : enrich s = enrich i.catalog := by simp only [enrich,h.base,rows.1,rows.2]
    have r := congrArg (fun x => resolve x (.cast a b)) eq
    exact r
  case transform t n =>
    simp only [Relevant] at rows
    let enrich := fun x : State =>
      {Lookup.slice i.only x with transforms := x.transforms, closedTransforms? := x.closedTransforms?}
    have eq : enrich s = enrich i.catalog := by simp only [enrich,h.base,rows.1,rows.2]
    have r := congrArg (fun x => resolve x (.transform t n)) eq
    exact r
  all_goals exact Lookup.resolve_determined h.base ok

theorem Agrees.permission (h : Agrees i s t) (seen : i.observed a = some link) :
    membershipPermission s a ext add (memberLink s a) =
      membershipPermission i.catalog a ext add (some link) := by
  rw [h.observed a link seen]
  have same : membershipPermission s = membershipPermission
      {s with inventory := {s.inventory with owners := i.catalog.inventory.owners}} := by rw [← h.owner]
  rw [same]
  rfl

theorem legal_patch (s : State) (a : Address) (ext : Nat) (add : Bool)
    (valid : legal s = true) (present : (RenameContract.object? s.inventory "pg_extension" ext).isSome = true) :
    legal {s with membership := (membershipPatch s a ext add).membership} = true := by
  simp only [legal,membershipPatch,Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
  obtain ⟨⟨rest,distinct⟩,members⟩ := valid
  refine ⟨⟨rest,?_⟩,?_⟩
  · apply decide_eq_true
    rw [List.map_map]
    refine (List.map_congr_left ?_ : _ = s.membership.map Membership.address) ▸ ?_
    · intro row _
      simp only [Function.comp_apply]
      split <;> rfl
    exact distinct
  · rw [List.all_eq_true] at members ⊢
    intro m hm
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hm
    have old := members row mem
    split
    · simp only [Bool.and_eq_true] at old
      cases add <;> simp [old,present]
    · exact old

inductive Decision where
  | refused (code : String)
  | comment (a : Address) (v : Option String)
  | member (a : Address) (ext : Nat) (add : Bool)

def Sound (i : Input) (cmd : CatalogObjectCommand) : Decision → Prop
  | .refused code => ∀ s, Agrees i s (target cmd) → evaluate s cmd = .error (.sql code)
  | .comment a v => ∀ s, Agrees i s (target cmd) → legal s = true →
      ∃ c : Certificate (some s) cmd, c.address = a ∧ c.after = storeComment s a v
  | .member a ext add => ∀ s, Agrees i s (target cmd) → legal s = true →
      ∃ c : Certificate (some s) cmd, c.address = a ∧ c.after = membershipPatch s a ext add

structure Checked (source : String) (cmd : CatalogObjectCommand) where
  input : Input
  supplied : read? source = some input
  action : actionError cmd = none
  decision : Decision
  sound : Sound input cmd decision

theorem Checked.excludes (c : Checked source cmd) (same : Agrees c.input s (target cmd)) (bad : c.decision = .refused code) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  have proof := c.sound
  rw [bad] at proof
  exact noCertificate (proof s same)

theorem Agrees.extension (h : Agrees i s t) : Lookup.extension s = Lookup.extension i.catalog := by
  funext n
  simp only [Lookup.extension,h.owner]

theorem Agrees.auth (h : Agrees i s t) : owns s = owns i.catalog := by
  funext o
  simp only [owns,h.owner]

theorem Agrees.closed (h : Agrees i s t) : s.closedNames = i.catalog.closedNames := by
  have e := congrArg State.closedNames h.base
  exact e

private def comment? (i : Input) (t : ObjectReference) (v : Option String)
    (action : actionError (.comment t v) = none) : Option {d // Sound i (.comment t v) d} := do
  if cover : supported i t then
    match found : resolve i.catalog t with
    | .error .outside => none
    | .error (.sql code) =>
      return ⟨.refused code,by
        intro s h
        simp [evaluate,h.same (t := t) cover,found]⟩
    | .ok b =>
      if access : b.authorized then
        if text : v.all (fun x => !x.contains (Char.ofNat 0)) then
          if pos : 0 < b.address.oid then
            return ⟨.comment b.address v,by
              intro s h wf
              exact ⟨⟨s,rfl,wf,action,_,_,.comment ((h.same (t := t) cover).trans found) access text,
                Lookup.legal_comment s _ _ wf pos text⟩,rfl,rfl⟩⟩
        none
      else return ⟨.refused "42501",by
        intro s h
        simp [evaluate,h.same (t := t) cover,found,access]⟩
  none

private def member? (i : Input) (n : Name) (add : Bool) (t : ObjectReference)
    (action : actionError (.extensionMember n add t) = none) :
    Option {d // Sound i (.extensionMember n add t) d} := do
  match ext : Lookup.extension i.catalog n with
  | none =>
    if closed : i.catalog.closedNames.contains ("pg_extension",n) then
      return ⟨.refused "42704",by
        intro s h
        simp only [evaluate,← Lookup.extension.eq_1,h.extension,ext,h.closed,closed,ite_true]⟩
    none
  | some e =>
    if owner : owns i.catalog e then
      if cover : supported i t then
        match found : resolve i.catalog t with
        | .error .outside => none
        | .error (.sql code) => return ⟨.refused code,by
            intro s h
            simp [evaluate,← Lookup.extension.eq_1,h.extension,ext,h.auth,owner,h.same (t := t) cover,found]⟩
        | .ok b =>
          if auth : b.authorized then
            let ⟨link,seen⟩ ← (i.observed b.address).attach
            match permit : membershipPermission i.catalog b.address e.oid add (some link) with
            | .error .outside => none
            | .error (.sql code) => return ⟨.refused code,by
                intro s h
                simp [evaluate,← Lookup.extension.eq_1,h.extension,ext,h.auth,owner,h.same (t := t) cover,found,auth,
                  changeMembership,h.permission seen,permit]⟩
            | .ok _ =>
              if live : (RenameContract.object? i.catalog.inventory "pg_extension" e.oid).isSome then
                return ⟨.member b.address e.oid add,by
                  intro s h wf
                  have present : (RenameContract.object? s.inventory "pg_extension" e.oid).isSome = true := by
                    simpa only [RenameContract.object?,h.owner] using live
                  have ok : changeMembership s b.address e.oid add = .ok (membershipPatch s b.address e.oid add) := by
                    simp [changeMembership,h.permission seen,permit]
                  have existsExt : Lookup.extension s n = some e := by rw [h.extension,ext]
                  exact ⟨⟨s,rfl,wf,action,_,_,.member existsExt (by rw [h.auth]; exact owner)
                    ((h.same (t := t) cover).trans found) auth ok,legal_patch s _ _ _ wf present⟩,rfl,rfl⟩⟩
              none
          else return ⟨.refused "42501",by
            intro s h
            simp [evaluate,← Lookup.extension.eq_1,h.extension,ext,h.auth,owner,h.same (t := t) cover,found,auth]⟩
      none
    else return ⟨.refused "42501",by
      intro s h
      simp [evaluate,← Lookup.extension.eq_1,h.extension,ext,h.auth,owner]⟩

private def derive? (i : Input) : (cmd : CatalogObjectCommand) → actionError cmd = none →
    Option {d // Sound i cmd d}
  | .comment t v, ok => comment? i t v ok
  | .extensionMember n add t, ok => member? i n add t ok

def inspect? (source : String) (cmd : CatalogObjectCommand) : Option (Checked source cmd) := do
  let ⟨i,h⟩ ← (read? source).attach
  if ok : actionError cmd = none then
    let ⟨d,p⟩ ← derive? i cmd ok
    return ⟨i,h,ok,d,p⟩
  none

def conditions := [
  "Stable closed names, ownership, type and language identities, registered endpoint pairs and per-address extension dependencies.",
  "ADD copies the member's current ACLs into its initial privileges. DROP removes those initial privileges. Unreported links are unknown."]

end SQLean.CatalogObjectContract.Dependencies
