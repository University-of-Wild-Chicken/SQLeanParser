import SQLean.ExtensionContract.Json
import SQLean.CatalogObjectContract.Lookup

/-! PostgreSQL extension address evidence. Installation and ownership
precede the lookup of a member object. Extension rows also record a
description, while the registered relation and schema rows omit it. -/
namespace SQLean.ExtensionContract.Addresses
open Advanced

structure Input (source : String) where
  state : State
  sole : CatalogObjectContract.Lookup.single source "extensionState" = true
  supplied : decode source = .ok (some state)
  valid : legal state = true

def read? (source : String) : Option (Input source) := do
  if one : CatalogObjectContract.Lookup.single source "extensionState" then
    match h : decode source with
    | .ok (some s) =>
      if ok : legal s then return ⟨s,one,h,ok⟩
      none
    | _ => none
  none

def authority (s : State) (n : Name) : Option Bool :=
  (s.installed.find? (·.name == n)).map fun e => owns s e.owner

/-- Missing, found but unauthorized, and authorized are three distinct
states. No member metadata appears in this projection. -/
structure Agrees (s : State) (f : CatalogObjectContract.State) (n : Name) : Prop where
  closed : f.closedNames.contains ("pg_extension",n) = true
  permission : (CatalogObjectContract.Lookup.extension f n).map (CatalogObjectContract.owns f) =
    authority s n

def blocked : Option Bool → Option String
  | none => some "42704"
  | some false => some "42501"
  | some true => none

theorem member_error (same : Agrees s f n) (refusal : blocked (authority s n) = some code) :
    CatalogObjectContract.evaluate f (.extensionMember n add t) = .error (.sql code) := by
  rw [← same.permission] at refusal
  cases h : CatalogObjectContract.Lookup.extension f n with
  | none =>
    simp [h,blocked] at refusal
    subst code
    simp only [ite_true,CatalogObjectContract.evaluate,← CatalogObjectContract.Lookup.extension.eq_1,h,same.closed]
  | some e =>
    cases owner : CatalogObjectContract.owns f e <;> simp [h,owner,blocked] at refusal
    subst code
    simp [CatalogObjectContract.evaluate,← CatalogObjectContract.Lookup.extension.eq_1,h,owner]

theorem member_excluded (same : Agrees s f n) (refusal : blocked (authority s n) = some code) :
    ¬ Nonempty (CatalogObjectContract.Certificate (some f) (.extensionMember n add t)) :=
  CatalogObjectContract.noCertificate (member_error same refusal)

def describe (s : State) (n : Name) (v : Option String) : State :=
  {s with installed := s.installed.map fun e =>
    if e.name == n then {e with comment := v.filter (!·.isEmpty)} else e}

theorem describe_names (s : State) (n : Name) (v : Option String) :
    (describe s n v).installed.map Installed.name = s.installed.map Installed.name := by
  rw [describe,List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split <;> rfl

theorem describe_effect (e : Installed) (s : State) (n : Name) (v : Option String)
    (found : e ∈ s.installed) :
    (if e.name == n then {e with comment := v.filter (!·.isEmpty)} else e)
      ∈ (describe s n v).installed := by
  exact List.mem_map.mpr ⟨e,found,rfl⟩

theorem describe_authority (s : State) (n k : Name) (v : Option String) :
    authority (describe s n v) k = authority s k := by
  simp only [authority,describe,List.find?_map,Option.map_map]
  have key : (fun e : Installed => (if e.name == n then {e with comment := v.filter (!·.isEmpty)}
      else e).name == k) = (·.name == k) := by
    funext e
    split <;> rfl
  simp only [Function.comp_def,key]
  congr 1
  funext e
  split <;> rfl

inductive Decision where
  | refusal (code : String)
  | arrayDomain
  | description (name : Name) (value : Option String) (after : State)

inductive Judgment (s : State) : CatalogObjectCommand → Decision → Prop where
  | member (stop : blocked (authority s n) = some code) :
      Judgment s (.extensionMember n add t) (.refusal code)
  | impossible (access : authority s n = some true) (bad : CatalogObjectContract.arrayDomain t = true) :
      Judgment s (.extensionMember n add t) .arrayDomain
  | denied (stop : blocked (authority s n) = some code) :
      Judgment s (.comment (.named .extension [n]) v) (.refusal code)
  | write (access : authority s n = some true)
      (text : v.all (fun x : String => !x.contains (Char.ofNat 0)) = true)
      (valid : legal (describe s n v) = true) :
      Judgment s (.comment (.named .extension [n]) v) (.description n v (describe s n v))

structure Checked (source : String) (cmd : CatalogObjectCommand) where
  input : Input source
  action : CatalogObjectContract.actionError cmd = none
  result : Decision
  checked : Judgment input.state cmd result

private def derive? (s : State) : (cmd : CatalogObjectCommand) →
    Option {r // Judgment s cmd r}
  | .extensionMember n _ t => do
    if ok : authority s n = some true then
      if bad : CatalogObjectContract.arrayDomain t then return ⟨_,.impossible ok bad⟩
      none
    else
      let ⟨_,h⟩ ← (blocked (authority s n)).attach
      return ⟨_,.member h⟩
  | .comment (.named .extension [n]) v => do
    match stop : blocked (authority s n) with
    | some _ => return ⟨_,.denied stop⟩
    | none =>
      if ok : authority s n = some true then
        if text : v.all (fun x => !x.contains (Char.ofNat 0)) then
          if valid : legal (describe s n v) then return ⟨_,.write ok text valid⟩
      none
  | _ => none

def inspect? (source : String) (cmd : CatalogObjectCommand) : Option (Checked source cmd) := do
  let i ← read? source
  if ok : CatalogObjectContract.actionError cmd = none then
    let ⟨r,p⟩ ← derive? i.state cmd
    return ⟨i,ok,r,p⟩
  none

/-- A completion of an extension registration must give the same authority
when the name is resolved. The concrete object OID is absent from the
extension inventory, so it is quantified here rather than synthesized. -/
def CommentAgrees (s : State) (f : CatalogObjectContract.State) (n : Name) : Prop :=
  match CatalogObjectContract.resolve f (.named .extension [n]) with
  | .ok b => 0 < b.address.oid ∧ authority s n = some b.authorized
  | .error (.sql code) => code = "42704" ∧ authority s n = none
  | .error .outside => False

theorem denied_excluded (same : CommentAgrees s f n)
    (stop : blocked (authority s n) = some code) :
    ¬ Nonempty (CatalogObjectContract.Certificate (some f) (.comment (.named .extension [n]) v)) := by
  apply CatalogObjectContract.noCertificate (e := .sql code)
  unfold CommentAgrees at same
  cases h : CatalogObjectContract.resolve f (.named .extension [n]) with
  | error e =>
    cases e with
    | outside => simp [h] at same
    | sql actual =>
      simp [h] at same
      rw [same.2] at stop
      simp [blocked] at stop
      simp [CatalogObjectContract.evaluate,h,same.1,← stop]
  | ok b =>
    simp [h] at same
    rw [same.2] at stop
    cases ha : b.authorized <;> simp [ha,blocked] at stop
    simp [CatalogObjectContract.evaluate,h,ha,← stop]

theorem write_certificate (same : CommentAgrees s f n) (wf : CatalogObjectContract.legal f = true)
    (access : authority s n = some true)
    (text : v.all (fun value : String => !value.contains (Char.ofNat 0)) = true) :
    ∃ c : CatalogObjectContract.Certificate (some f) (.comment (.named .extension [n]) v),
      c.after = CatalogObjectContract.storeComment f c.address v := by
  unfold CommentAgrees at same
  cases h : CatalogObjectContract.resolve f (.named .extension [n]) with
  | error e => cases e <;> simp [h,access] at same
  | ok b =>
    simp [h,access] at same
    exact ⟨⟨f,rfl,wf,rfl,b.address,_,.comment h same.2 text,
      CatalogObjectContract.Lookup.legal_comment f b.address v wf same.1 text⟩,rfl⟩

theorem Checked.member_refusal (c : Checked source (.extensionMember n add t))
    (same : Agrees c.input.state f n) (reported : c.result = .refusal code) :
    CatalogObjectContract.evaluate f (.extensionMember n add t) = .error (.sql code) ∧
      ¬ Nonempty (CatalogObjectContract.Certificate (some f) (.extensionMember n add t)) := by
  have step := c.checked
  rw [reported] at step
  cases step with
  | member stop => exact ⟨member_error same stop, member_excluded same stop⟩

theorem Checked.array_excluded (c : Checked source cmd) (reported : c.result = .arrayDomain) :
    ¬ Nonempty (CatalogObjectContract.Certificate snapshot cmd) := by
  have step := c.checked
  rw [reported] at step
  cases step with
  | impossible _ bad => exact CatalogObjectContract.excludesArrayDomain bad

theorem Checked.comment_refusal (c : Checked source (.comment (.named .extension [n]) v))
    (same : CommentAgrees c.input.state f n) (reported : c.result = .refusal code) :
    ¬ Nonempty (CatalogObjectContract.Certificate (some f) (.comment (.named .extension [n]) v)) := by
  have step := c.checked
  rw [reported] at step
  cases step with
  | denied stop => exact denied_excluded same stop

/-- Every legal completion has an address-specific certificate. The
extension inventory exposes only the name and the projected poststate. -/
theorem Checked.comment_success (c : Checked source cmd)
    (same : CommentAgrees c.input.state f n) (wf : CatalogObjectContract.legal f = true)
    (reported : c.result = .description n v after) :
    legal after = true ∧ after = describe c.input.state n v ∧
      ∃ cert : CatalogObjectContract.Certificate (some f) cmd,
        cert.after = CatalogObjectContract.storeComment f cert.address v := by
  have step := c.checked
  rw [reported] at step
  cases step with
  | write access text valid => exact ⟨valid,rfl,write_certificate same wf access text⟩

theorem describe_last (s : State) (n : Name) (v w : Option String) :
    describe (describe s n v) n w = describe s n w := by
  simp only [describe,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split <;> simp_all

/-! The extension snapshot omits relation descriptions. Parameterize the
projected catalog by an arbitrary prior description list. The old value
cannot affect name lookup, physical position, permissions or the change. -/
namespace Relation
open CommentContract

def objects (s : ExtensionContract.State) (cs : List Description) : CommentContract.State :=
  ⟨s.database,s.actor,s.searchPath,s.usableSchemas,s.closedObjects,s.objects.map (·.object),cs⟩

def access (s : ExtensionContract.State) (o : Object) := o.owner.any (owns s)

inductive Verdict where
  | reject (code : String)
  | write (address : Address)
  deriving Repr, DecidableEq

def check (s : ExtensionContract.State) (k : CommentKind) (r : Ref) : Option Verdict := do
  if !r.database.all (· == s.database) then return .reject "0A000"
  if !r.schema.all s.usableSchemas.contains then
    return .reject (if r.schema.any s.schemas.contains then "42501" else "3F000")
  let some o := resolved (objects s []) k r |
    return .reject (if k == .schema then "3F000" else "42P01")
  if !correctKind k o then return .reject "42809"
  let some a := position o r.column |
    -- An ACL list with physical attribute numbers need not include system columns.
    if r.column.any (fun c => ["tableoid","xmin","xmax","cmin","cmax","ctid"].contains c) then none
    else return .reject "42703"
  if !access s o then return .reject "42501"
  return .write a

def supported (k : CommentKind) := classOf k == .pgClass || k == .schema

structure Report (source : String) (cmd : CommentOn) where
  input : Input source
  ref : Ref
  parsed : split cmd = some ref
  covered : supported cmd.kind = true
  closed : ref.name ∈ input.state.closedObjects
  content : cmd.text.all (fun x => !x.contains (Char.ofNat 0)) = true
  verdict : Verdict
  result : check input.state cmd.kind ref = some verdict

def inspect? (source : String) (cmd : CommentOn) : Option (Report source cmd) := do
  let i ← read? source
  let s := i.state
  let ⟨r,p⟩ ← (split cmd).attach
  guard (r.schema != some "pg_temp" && !(cmd.kind == .schema && r.name == "pg_temp"))
  guard (s.objects.all fun m =>
    let o := m.object
    decide (o.columns.map (·.name)).Nodup && decide (o.columns.map (·.number)).Nodup &&
      o.columns.all (fun a => a.number != 0 && -6 ≤ a.number && a.number ≤ 1600))
  if covered : supported cmd.kind then
    if closed : r.name ∈ i.state.closedObjects then
      if text : cmd.text.all (fun x => !x.contains (Char.ofNat 0)) then
        let ⟨_,h⟩ ← (check i.state cmd.kind r).attach
        return ⟨i,r,p,covered,closed,text,_,h⟩
  none

/-- The effective actor has the same ownership rights on the represented
objects. No value is required for a previous description. -/
def Agrees (s : ExtensionContract.State) (ctx : RoleContract.State) (actor : RoleContract.Entry) : Prop :=
  ∀ o ∈ (objects s []).objects, authorized ctx actor o = some (access s o)

private theorem in_objects {f : CommentContract.State} (found : resolved f k r = some o) :
    o ∈ f.objects := by
  simp only [resolved] at found
  generalize (if classOf k != Class.pgClass then [none] else
    if r.schema.isSome then [r.schema] else f.searchPath.map some) = scopes at found
  induction scopes with
  | nil => contradiction
  | cons _ _ ih =>
    simp only [List.findSome?_cons] at found
    split at found
    next h =>
      cases found
      exact List.mem_of_find?_eq_some h
    exact ih found

private theorem of_not_false {x : Bool} (h : ¬ x = false) : x = true := by
  cases x <;> simp_all

theorem Report.success (p : Report source cmd)
    (same : Agrees p.input.state ctx actor) (ok : p.verdict = .write a) (cs : List Description) :
    CommentContract.Transition (objects p.input.state cs) ctx actor cmd (some a)
      (replace (objects p.input.state cs) a cmd.text) := by
  have h := p.result.trans (congrArg some ok)
  have db : p.ref.database.all (· == p.input.state.database) = true := by
    apply of_not_false
    intro bad
    simp [check,bad] at h
  have schema : p.ref.schema.all p.input.state.usableSchemas.contains = true := by
    apply of_not_false
    intro bad
    simp [check,db,bad] at h
  cases found : resolved (objects p.input.state []) cmd.kind p.ref with
  | none => simp [check,db,schema,found] at h
  | some o =>
    have kind : correctKind cmd.kind o = true := by
      apply of_not_false
      intro bad
      simp [check,db,schema,found,bad] at h
    cases pos : position o p.ref.column with
    | none =>
      simp only [check,db,schema,found,kind,Bool.not_true, Bool.false_eq_true,ite_false,pos] at h
      split at h <;> cases h
    | some addr =>
      cases allowed : access p.input.state o with
      | false => simp [check,db,schema,found,kind,pos,allowed] at h
      | true =>
        simp [check,db,schema,found,kind,pos,allowed] at h
        subst addr
        have auth := same o (in_objects found)
        exact .write p.parsed p.closed db schema found kind pos (by simpa [allowed] using auth) p.content

theorem Report.necessary (p : Report source cmd)
    (same : Agrees p.input.state ctx actor)
    (step : CommentContract.Transition (objects p.input.state cs) ctx actor cmd a after) :
    ∃ b, p.verdict = .write b ∧ a = some b := by
  have h := p.result
  cases step with
  | missingDatabase db =>
    have supported := p.covered
    rw [db] at supported
    contradiction
  | @write ref target addr parsed closed db usable obj kind pos perm text =>
    cases Option.some.inj (parsed.symm.trans p.parsed)
    have fixed : resolved (objects p.input.state []) cmd.kind p.ref = some target := obj
    have auth := Option.some.inj ((same target (in_objects fixed)).symm.trans perm)
    change p.ref.database.all (· == p.input.state.database) = true at db
    change p.ref.schema.all p.input.state.usableSchemas.contains = true at usable
    simp [check,db,usable,fixed,kind,pos,auth] at h
    exact ⟨addr,h.symm,rfl⟩

theorem Report.excludes (p : Report source cmd)
    (same : Agrees p.input.state ctx actor) (bad : p.verdict = .reject code) :
    ¬ CommentContract.Transition (objects p.input.state cs) ctx actor cmd a after := by
  intro step
  obtain ⟨_,h,_⟩ := p.necessary same step
  rw [bad] at h
  contradiction

theorem Report.iff_write (p : Report source cmd)
    (same : Agrees p.input.state ctx actor) (cs : List Description) :
    p.verdict = .write a ↔ CommentContract.Transition (objects p.input.state cs) ctx actor cmd
      (some a) (replace (objects p.input.state cs) a cmd.text) := by
  constructor
  · exact fun h => p.success same h cs
  · intro step
    obtain ⟨b,h,addr⟩ := p.necessary same step
    cases Option.some.inj addr
    exact h

end Relation
end SQLean.ExtensionContract.Addresses
