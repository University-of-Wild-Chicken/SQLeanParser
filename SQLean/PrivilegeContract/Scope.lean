import SQLean.PrivilegeContract.Authority

/-! Closed relation sets, physical NULL ACLs and language trust on
an ownership inventory. None of these facts follows from closing a
single object name. The transition projects only the selected rows. -/
namespace SQLean.PrivilegeContract.Scope
open Advanced OwnerEdits
open Lean (Json FromJson ToJson fromJson? toJson)

structure Facts where
  relationSchemas : List (Name × List Nat)
  languages : List (Nat × Bool)
  defaults : List (String × Nat)
  deriving Repr, BEq, FromJson, ToJson

structure Snapshot where
  input : Input
  facts : Facts
  deriving Repr, BEq

def schemaRows (s : Snapshot) (ns : Name) : List Row :=
  s.input.owners.objects.filter fun r => r.catalog == "pg_class" && r.schema == some ns

def schemaOK (s : Snapshot) (entry : Name × List Nat) : Bool :=
  let (ns,oids) := entry
  let rows := schemaRows s ns
  (rows.map (·.oid)).Perm oids && nameOK ns && !ns.startsWith "pg_" &&
    s.input.owners.objects.any (fun r => r.catalog == "pg_namespace" && r.name == ns && r.schema.isNone) &&
    (rows.map (·.name)).Nodup && rows.all (fun r => nameOK r.name && r.oid < 4294967296 &&
      (tableKinds ++ ["S","i","I","c","t"]).contains r.kind)

def key (r : Row) := (r.catalog,r.oid)

def legal (s : Snapshot) : Bool :=
  let rows := s.input.owners.objects
  let f := s.facts
  coherent s.input && (f.relationSchemas.map Prod.fst).Nodup && f.relationSchemas.all (schemaOK s) &&
    (f.languages.map Prod.fst).Nodup && f.languages.all (fun (oid,_) =>
      rows.any (fun r => key r == ("pg_language",oid))) &&
    f.defaults.Nodup && f.defaults.all (fun k =>
      ["pg_type","pg_language","pg_foreign_server","pg_class"].contains k.1 &&
      rows.any (fun r => key r == k && r.acl.isNone))

def read? (source : String) : Option Snapshot := do
  let fields ← (← (Json.parse source).toOption).getObj?.toOption
  let raw ← fields.get? "privilegeScope"
  let facts : Facts ← (fromJson? raw).toOption
  guard (toJson facts == raw)
  let inp ← input? (Json.obj (fields.erase "privilegeScope")).compress
  let s : Snapshot := ⟨inp,facts⟩
  guard (legal s)
  return s

def trust (s : Snapshot) (oid : Nat) := s.facts.languages.lookup oid

/-- Unlike a table, sequence or foreign server, a trusted language and
a type start with PUBLIC USAGE alongside the owner's regular rights. -/
def defaults (r : Row) (k : PrivilegeObjectKind) : List Grant :=
  let owner : List Grant := (mask k).map fun p => ⟨r.owner,some r.owner,p.toUpper,false⟩
  if [.typeName,.domain,.language].contains k then ⟨r.owner,none,"USAGE",false⟩ :: owner
  else owner

def actual? (s : Snapshot) (r : Row) : Option PrivilegeObjectKind := do
  if r.catalog == "pg_language" then
    guard (trust s r.oid == some true)
    return .language
  if r.catalog == "pg_type" && r.relationRow then
    guard (r.kind == "c" && !r.implicitArray)
    return .typeName
  kind? r

def selectRow? (s : Snapshot) (cmd : ObjectPrivileges) (r : Row) : Option Selected := do
  let k ← actual? s r
  let requested := targetKind cmd.targets
  guard (k == requested || (k == .sequence && requested == .table) ||
    (k == .domain && requested == .typeName))
  guard (r.schema.all (fun n => !n.startsWith "pg_"))
  let attrs := if r.catalog == "pg_class" then relation s.input r.oid else none
  guard (r.acl.isSome || s.facts.defaults.contains (key r) || attrs.any (·.defaultAcl))
  -- A reader without relation authority can fail without consulting
  -- attributes on a whole-relation revocation. A positive transition
  -- must account for every column affected by such a revocation.
  guard (r.catalog != "pg_class" || attrs.isSome ||
    ((names cmd.privileges).isEmpty && (r.owner != s.input.owners.actor || !touchesColumns k cmd)))
  let cols := attrs.map (·.columns) |>.getD []
  let acl := r.acl.getD (defaults r k)
  guard (acl.all fun g => g.privilege == g.privilege.toUpper)
  return ⟨{r with acl := some acl},⟨k,r.name,r.schema⟩,cols⟩

def included (sequences : Bool) (schemas : List Name) (r : Row) : Bool :=
  r.catalog == "pg_class" && r.schema.any schemas.contains &&
    (if sequences then r.kind == "S" else tableKinds.contains r.kind)

/-- PostgreSQL expands ALL TABLES to ordinary, partitioned and foreign
tables, views and materialized views. ALL SEQUENCES is disjoint. -/
def expand (s : Snapshot) (sequences : Bool) (schemas : List Name) :=
  s.input.owners.objects.filter (included sequences schemas)

theorem expand_iff :
    r ∈ expand s sequences schemas ↔ r ∈ s.input.owners.objects ∧ included sequences schemas r = true :=
  List.mem_filter

theorem disjoint (h : r ∈ expand s true ns) : r ∉ expand s false ns' := by
  have good := (expand_iff.mp h).2
  simp [included] at good
  simp [expand_iff,included,good.2,tableKinds]

/-- Completeness of ALL IN SCHEMA depends on the named schemas alone.
The rest of the database may differ from this snapshot. -/
def Covers (s : Snapshot) (catalog : List Row) : Prop :=
  ∀ ns ∈ s.facts.relationSchemas.map Prod.fst, ∀ r : Row, r.catalog = "pg_class" →
    r.schema = some ns → (r ∈ catalog ↔ r ∈ s.input.owners.objects)

theorem expand_exact (agrees : Covers s catalog)
    (closed : ns.all (s.facts.relationSchemas.map Prod.fst).contains = true) :
    r ∈ expand s seq ns ↔ r ∈ catalog.filter (included seq ns) := by
  rw [expand_iff,List.mem_filter]
  by_cases h : included seq ns r = true
  · have yes := h
    simp only [included,Bool.and_eq_true] at yes
    have cls := eq_of_beq yes.1.1
    cases e : r.schema with
    | none => simp [e] at yes
    | some n =>
      have used := yes.1.2
      simp [e] at used
      have reg := List.contains_iff_mem.mp (List.all_eq_true.mp closed n used)
      rw [agrees n reg r cls e]
  simp [h]

def selected? (s : Snapshot) (cmd : ObjectPrivileges) : Option (List Selected) := do
  let o := s.input.owners
  guard ((Partial.probes cmd).dropLast.all fun p => p.inspect o cmd == .pass)
  let rows ← match cmd.targets with
    | .objects k refs => do
      guard (!refs.isEmpty)
      pure (← refs.mapM (Partial.target o k)).eraseDups
    | .inSchemas seq ns => do
      guard (!ns.isEmpty && ns.all (s.facts.relationSchemas.map Prod.fst).contains)
      pure (expand s seq ns)
  rows.mapM (selectRow? s cmd)

/-- When the server writes an object ACL, even an unchanged effective
privilege set may turn a physical NULL into a stored ACL. Retain all
unrelated observations and forget only the consumed NULL markers. -/
def write (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) (after : State) : Snapshot :=
  let changed := patch s.input cmd rows after
  let remaining := s.facts.defaults.filter fun k =>
    !(relationWrite cmd && rows.any (fun sel => key sel.row == k))
  ⟨changed,{s.facts with defaults := remaining}⟩

structure RoundTrip (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) (after : State) where
  coherent : legal (write s cmd rows after) = true
  result : List Selected
  observed : selected? (write s cmd rows after) cmd = some result
  same : {projection (write s cmd rows after).input result with acl := after.acl} = after
  entries : (projection (write s cmd rows after).input result).acl.Perm after.acl

def roundTrip? (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) (after : State) :
    Option (RoundTrip s cmd rows after) := do
  let out := write s cmd rows after
  if ok : legal out then
    let ⟨result,h⟩ ← (selected? out cmd).attach
    let post := projection out.input result
    if same : {post with acl := after.acl} = after then
      if entries : post.acl.Perm after.acl then
        return ⟨ok,result,h,same,entries⟩
  none

theorem RoundTrip.successor (t : RoundTrip s cmd rows after)
    (seen : selected? (write s cmd rows after) cmd = some found) :
    let projected := projection (write s cmd rows after).input found
    {projected with acl := after.acl} = after ∧ ∀ e, e ∈ projected.acl ↔ e ∈ after.acl := by
  rw [Option.some.inj (seen.symm.trans t.observed)]
  exact ⟨t.same,fun _ => t.entries.mem_iff⟩

theorem unrelated (known : r ∈ s.input.owners.objects) (other : rows.find? (matchKey r) = none) :
    r ∈ (write s cmd rows after).input.owners.objects := by
  exact List.mem_map.mpr ⟨r,known,by simp [patchRow,other]⟩

theorem retainsDefault (old : k ∈ s.facts.defaults)
    (other : ∀ sel ∈ rows, key sel.row ≠ k) : k ∈ (write s cmd rows after).facts.defaults := by
  have skip : rows.any (fun sel => key sel.row == k) = false := by
    simp [List.any_eq_false]
    exact other
  simp [write,skip,old]

def untrusted? (s : Snapshot) (cmd : ObjectPrivileges) : Option Nat := do
  let .objects .language (ref :: _) := cmd.targets | none
  let o := s.input.owners
  guard ((Partial.probes cmd).dropLast.all fun p => p.inspect o cmd == .pass)
  let r ← Partial.target o .language ref
  guard (trust s r.oid == some false)
  return r.oid

/-- A language outside the observed trust vector is unknown, not
untrusted. The SQLSTATE requires a negative observation on the first
language after all grantor, target, recipient and mask checks. -/
theorem untrusted_conflict (nativeTrust : Nat → Bool) (bad : untrusted? s cmd = some oid)
    (agrees : ∀ id b, trust s id = some b → nativeTrust id = b) : nativeTrust oid ≠ true := by
  cases h : cmd.targets with
  | inSchemas _ _ => simp [untrusted?,h] at bad
  | objects k refs =>
    cases k <;> try simp [untrusted?,h] at bad
    cases refs with
    | nil => simp at bad
    | cons ref rest =>
      simp only [guard] at bad
      split at bad <;> try contradiction
      cases found : Partial.target s.input.owners .language ref <;> simp [found] at bad
      rename_i row
      cases ok : trust s row.oid <;> simp [ok] at bad <;> try contradiction
      rename_i b
      cases b <;> simp at bad <;> try contradiction
      rw [← bad,agrees _ _ ok]
      simp

/-- For a nonowner we require one physical target, no bypass through
ownership, superuser status or inheritance, and a well-formed complete
object ACL. Column denials use an upper bound on access, including
every reported attribute grant. -/
def reader? (s : Snapshot) (cmd : ObjectPrivileges) (sel : Selected) :
    Option Authority.Target := do
  let o := s.input.owners
  let actor ← o.roles.find? (·.name == o.actor)
  guard (actor.inherited && !actor.superuser && !Authority.inherits o sel.row.owner &&
    sel.row.owner != o.actor)
  guard (!Authority.restrictedSchema o ||
    !["pg_read_all_data","pg_write_all_data"].any (Authority.inherits o))
  let t : Authority.Target := ⟨actor,sel⟩
  guard (wellFormed (t.state s.input) && Authority.expanded s.input t &&
    (edits (t.state s.input) cmd).isSome)
  return t

def ordinary? (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) :
    Option Authority.Target := do
  let [sel] := rows | none
  let .objects .. := cmd.targets | none
  reader? s cmd sel

/-- No order is assumed for pg_class scans. A nonempty expansion
is denied when access fails at *every* possible first relation. -/
def noAccess (s : Snapshot) (cmd : ObjectPrivileges) (sel : Selected) :=
  (reader? s cmd sel).any fun t => Authority.access? s.input t == some false

structure NoAccess (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) : Prop where
  nonempty : rows ≠ []
  uniform : rows.all (noAccess s cmd) = true

theorem NoAccess.first (bad : NoAccess s cmd rows) (order : rows.Perm (r :: rest)) :
    ∃ t, reader? s cmd r = some t ∧ ∀ c : Authority.Completion s.input t,
      ¬ Authority.Permitted c cmd := by
  have missing := List.all_eq_true.mp bad.uniform r (order.mem_iff.mpr List.mem_cons_self)
  cases h : reader? s cmd r with
  | none => simp [noAccess,h] at missing
  | some t =>
    have denied : Authority.Denied s.input cmd t "42501" :=
      .absent (by simpa [noAccess,h] using missing)
    exact ⟨t,rfl,fun c => denied.excludes c⟩

structure Warning (s : Snapshot) (cmd : ObjectPrivileges) (t : Authority.Target) : Prop where
  nonrelation : t.selected.row.catalog ≠ "pg_class"
  access : Authority.access? s.input t = some true
  allowed : Authority.illegalOption cmd = false
  explicit : Authority.expanded s.input t = true
  noOptions : (t.state s.input).acl.all (fun g => !g.grantable || !g.grantee.any (Authority.inherits s.input.owners)) = true

theorem Warning.permits (w : Warning s cmd t) (c : Authority.Completion s.input t) :
    Authority.Permitted c cmd := ⟨Authority.access_exact c w.access,w.allowed⟩

/-- No role in the effective role set can issue a grant, even after
filling in unreported role memberships. The warning may still cause
PostgreSQL to store the object's previously implicit ACL. -/
theorem Warning.noGrant {grantee : Name} (w : Warning s cmd t) (c : Authority.Completion s.input t)
    (seen : g ∈ c.acl) (grant : g.grantable = true) (held : g.grantee = some grantee) :
    c.member grantee = false := by
  have listed := c.grantees w.explicit g seen grantee (by simp [held])
  rw [c.agrees _ listed]
  rw [c.preserved w.explicit] at seen
  have := List.all_eq_true.mp w.noOptions g seen
  simpa [grant,held] using this

theorem Warning.noEdits (w : Warning s cmd t) (issuer : Name) (requests : List Entry) :
    Authority.permittedEdits s.input t issuer requests = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e member
  obtain ⟨r,_,changed⟩ := List.mem_filterMap.mp member
  split at changed <;> try contradiction
  rename_i h
  obtain ⟨g,seen,used⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
  split at used <;> try contradiction
  rename_i grant
  have denied := List.all_eq_true.mp w.noOptions g seen
  simp [Authority.available] at grant
  simp [grant.1.2,grant.2] at denied

structure PublicOption (s : State) (cmd : ObjectPrivileges) where
  requests : List Entry
  expanded : edits s cmd = some requests
  forbidden : requests.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = false

theorem PublicOption.excludes (bad : PublicOption s cmd) : ¬ Valid s cmd after := by
  intro h
  obtain ⟨_,_,_,written,_,_,ok,_⟩ := h.transition
  rw [Option.some.inj (written.symm.trans bad.expanded),bad.forbidden] at ok
  contradiction

/-- The order of PostgreSQL's catalog scan is not an inventory fact.
Only issue an attribute diagnostic for a schema expansion when every
possible first relation has the same failure. No object-level edit may
precede that attribute lookup. -/
def fieldCode? (cmd : ObjectPrivileges) (r : Selected) : Option String := do
  guard (r.id.kind == .table)
  match ← fieldIssue? cmd .table (r.columns.map (·.name)) true with
  | .column => return "42703"
  | .columnMask | .tableMask => return "0LP01"
  | .unknownPrivilege => return "42601"

structure FieldFailure (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) where
  code : String
  nonempty : rows ≠ []
  columnsOnly : relationWrite cmd = false
  homogeneous : ∀ r ∈ rows, fieldCode? cmd r = some code
  unavailable : edits (projection s.input rows) cmd = none

theorem FieldFailure.excludes (bad : FieldFailure s cmd rows) :
    ¬ Valid (projection s.input rows) cmd after := by
  intro h
  obtain ⟨_,_,_,written,_⟩ := h.transition
  rw [bad.unavailable] at written
  contradiction

theorem FieldFailure.first (bad : FieldFailure s cmd rows) (order : rows.Perm (head :: tail)) :
    fieldCode? cmd head = some bad.code :=
  bad.homogeneous _ (order.mem_iff.mpr List.mem_cons_self)

def fieldFailure? (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) :
    Option (FieldFailure s cmd rows) := do
  let r ← rows.head?
  let code ← fieldCode? cmd r
  if has : rows ≠ [] then
    if cols : relationWrite cmd = false then
      if all : rows.all (fun row => fieldCode? cmd row == some code) then
        if bad : edits (projection s.input rows) cmd = none then
          return ⟨code,has,cols,fun _ mem => eq_of_beq (List.all_eq_true.mp all _ mem),bad⟩
  none

inductive Outcome (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) where
  | owner (after : State) (valid : Valid (projection s.input rows) cmd after)
      (stored : RoundTrip s cmd rows after)
  | allDenied (bad : NoAccess s cmd rows)
  | fields (bad : FieldFailure s cmd rows)
  | forbidden (bad : PublicOption (projection s.input rows) cmd)
  | denied (t : Authority.Target) (resolved : ordinary? s cmd rows = some t) (code : String)
      (reason : Authority.Denied s.input cmd t code)
  | warning (t : Authority.Target) (resolved : ordinary? s cmd rows = some t)
      (noChange : Warning s cmd t) (stored : RoundTrip s cmd rows (t.state s.input))

def outcome? (s : Snapshot) (cmd : ObjectPrivileges) (rows : List Selected) (fuel : Nat) :
    Option (Outcome s cmd rows) := do
  let before := projection s.input rows
  if let some bad := fieldFailure? s cmd rows then return .fields bad
  if rows.all (fun sel => sel.row.owner == s.input.owners.actor) then
    guard (wellFormed before)
    let ⟨requests,expanded⟩ ← (edits before cmd).attach
    if bad : requests.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = false then
      return .forbidden ⟨requests,expanded,bad⟩
    let proof ← (PrivilegeContract.check (some before) cmd fuel).toOption
    have eq := Option.some.inj proof.supplied
    return .owner proof.after (by simpa only [← eq] using proof.valid) (← roundTrip? s cmd rows proof.after)
  if let .inSchemas .. := cmd.targets then
    if has : rows ≠ [] then
      if denied : rows.all (noAccess s cmd) then
        return .allDenied ⟨has,denied⟩
    return ← none
  let ⟨t,h⟩ ← (ordinary? s cmd rows).attach
  match access : Authority.access? s.input t with
  | none => none
  | some false => return .denied t h "42501" (.absent access)
  | some true =>
    if nonrel : t.selected.row.catalog ≠ "pg_class" then
      match allowed : Authority.illegalOption cmd with
      | true => return .denied t h "0LP01" (.publicOption access allowed)
      | false =>
        if explicit : Authority.expanded s.input t then
          if noOptions : (t.state s.input).acl.all
              (fun g => !g.grantable || !g.grantee.any (Authority.inherits s.input.owners)) then
            return .warning t h ⟨nonrel,access,allowed,explicit,noOptions⟩ (← roundTrip? s cmd rows (t.state s.input))
    none

inductive Judgment (s : Snapshot) (cmd : ObjectPrivileges) where
  | lookup (code : String) (bad : Partial.Reject s.input.owners cmd (Partial.probes cmd) code)
  | untrusted (oid : Nat) (bad : untrusted? s cmd = some oid)
  | expanded (rows : List Selected) (found : selected? s cmd = some rows) (decision : Outcome s cmd rows)

structure Checked (source : String) (cmd : ObjectPrivileges) where
  before : Snapshot
  supplied : read? source = some before
  judgment : Judgment before cmd

def check? (source : String) (cmd : ObjectPrivileges) (fuel : Nat) : Option (Checked source cmd) := do
  let ⟨s,h⟩ ← (read? source).attach
  if let some bad := Partial.first? s.input.owners cmd (Partial.probes cmd) then
    return ⟨s,h,.lookup _ bad.property⟩
  if let some ⟨id,bad⟩ := (untrusted? s cmd).attach then
    return ⟨s,h,.untrusted id bad⟩
  let ⟨rows,found⟩ ← (selected? s cmd).attach
  return ⟨s,h,.expanded rows found (← outcome? s cmd rows fuel)⟩

def Checked.result (c : Checked source cmd) : Except String Snapshot :=
  match c.judgment with
  | .lookup code _ => .error code
  | .untrusted .. => .error "42809"
  | .expanded rows _ answer => match answer with
    | .allDenied .. => .error "42501"
    | .fields bad => .error bad.code
    | .forbidden .. => .error "0LP01"
    | .denied _ _ code _ => .error code
    | .owner next .. => .ok (write c.before cmd rows next)
    | .warning t .. => .ok (write c.before cmd rows (t.state c.before.input))

/-- A successful public result can be re-read in the same scope.
It implements a valid owner transition or an ordinary role's permitted
operation with no edits from any possible grantor. -/
theorem Checked.successor (c : Checked source cmd) (reported : c.result = .ok out) :
    legal out = true ∧ ∃ rows next stored,
      selected? c.before cmd = some rows ∧ out = write c.before cmd rows next ∧
      selected? out cmd = some stored ∧
      {projection out.input stored with acl := next.acl} = next ∧
      (∀ e, e ∈ (projection out.input stored).acl ↔ e ∈ next.acl) ∧
      (Valid (projection c.before.input rows) cmd next ∨
        ∃ t, ordinary? c.before cmd rows = some t ∧ next = t.state c.before.input ∧
          (∀ full : Authority.Completion c.before.input t, Authority.Permitted full cmd) ∧
          ∀ role changes, Authority.permittedEdits c.before.input t role changes = []) := by
  obtain ⟨s,provided,decision⟩ := c
  cases decision with
  | lookup | untrusted => contradiction
  | expanded rows found answer =>
    cases answer with
    | owner next valid stored =>
      have same : write s cmd rows next = out := Except.ok.inj reported
      subst out
      have ok := stored.successor stored.observed
      exact ⟨stored.coherent,rows,next,stored.result,found,rfl,stored.observed,
        ok.1,ok.2,Or.inl valid⟩
    | warning t read w stored =>
      have same : write s cmd rows (t.state s.input) = out := Except.ok.inj reported
      subst out
      have ok := stored.successor stored.observed
      exact ⟨stored.coherent,rows,t.state s.input,stored.result,found,rfl,stored.observed,
        ok.1,ok.2,Or.inr ⟨t,read,rfl,fun full => w.permits full,w.noEdits⟩⟩
    | allDenied | fields | forbidden | denied => contradiction

def conditions := Partial.conditions ++ [
  "Each relationSchemas entry covers all pg_class rows in that schema. Language trust bits and physical NULL markers are observed catalog facts.",
  "An explicit ACL and every registered attribute list are complete. Effective memberships and schema permissions are current. The outputs describe physical object ACLs, expanded column grants and refreshed scope facts. Warnings and unrelated catalog effects are external."]

end SQLean.PrivilegeContract.Scope
