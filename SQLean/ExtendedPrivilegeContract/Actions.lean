import SQLean.PrivilegePrerequisites
import SQLean.IndexContract.Lookup
import SQLean.AdvancedPretty

/-! Compile routine, large-object and parameter privileges into per-owner
ACL slots. Object and role identities are resolved by the completion. -/
namespace SQLean.ExtendedPrivilegeContract.Actions
open Advanced
open Lean (Json toJson)
open DefaultPrivilegeContract (Right applyRight)

structure Slot where
  recipient : Option Name
  privilege : Name
  deriving DecidableEq

/-- The order matters for the representation of a new explicit ACL.
In particular the grantee loop is outside the privilege loop. -/
def slots (rights : List Name) (recipients : List (Option Name)) : List Slot :=
  recipients.flatMap fun r => rights.map fun n => ⟨r,n⟩

def editOne (edit : PrivilegeEdit) (acl : List Right) (k : Slot) : List Right :=
  applyRight edit acl k.recipient k.privilege

theorem fold_slots (edit : PrivilegeEdit) (rights : List Name) (recipients : List (Option Name))
    (acl : List Right) :
    (slots rights recipients).foldl (editOne edit) acl =
      recipients.foldl (fun xs r => rights.foldl (fun ys n => applyRight edit ys r n) xs) acl := by
  induction recipients generalizing acl with
  | nil => rfl
  | cons r rs ih =>
    simp only [slots,List.flatMap_cons,List.foldl_append,List.foldl_map,List.foldl_cons] at ih ⊢
    rw [ih]
    rfl

def key (r : Right) : Slot := ⟨r.grantee,r.privilege⟩

/-- Editing a slot leaves every other recipient and privilege untouched,
including the order and grant options of all their stored records. -/
theorem unrelated (edit : PrivilegeEdit) (acl : List Right) (k other : Slot)
    (different : k ≠ other) :
    (editOne edit acl k).filter (fun r => decide (key r = other)) =
      acl.filter (fun r => decide (key r = other)) := by
  let matchSlot := fun (a : Right) => a.grantee == k.recipient && a.privilege == k.privilege
  have compat (r : Right) (h : matchSlot r = true) : key r ≠ other := by
    apply Ne.symm
    have eq : key r = k := by
      simp only [matchSlot,Bool.and_eq_true,beq_iff_eq] at h
      simp only [key,h.1,h.2]
    exact eq ▸ Ne.symm different
  have mapped (f : Bool → Bool) :
      ((acl.map fun r => if matchSlot r then {r with grantable := f r.grantable} else r).filter
          (fun r => decide (key r = other))) = acl.filter (fun r => decide (key r = other)) := by
    induction acl with
    | nil => rfl
    | cons r rs ih =>
      by_cases h : matchSlot r = true
      · have ne := compat r h
        simp only [List.map_cons,h,ite_true,List.filter_cons,ih]
        simp [key] at ne
        simp [key,ne]
      · simp [h,List.filter_cons,ih]
  cases edit with
  | grant w =>
    change List.filter _ (if acl.any matchSlot then _ else _) = _
    split
    · exact mapped (fun v => w || v)
    · have ne : key ⟨k.recipient,k.privilege,w⟩ ≠ other := different
      simp [List.filter_append,ne]
  | revoke opt cascade =>
    cases opt
    · change (acl.filter (fun r => !matchSlot r)).filter _ = _
      rw [List.filter_filter]
      congr 1
      funext r
      cases h : matchSlot r
      · simp
      · simp [compat r h]
    · exact mapped (fun _ => false)

theorem unrelated_many (edit : PrivilegeEdit) (acl : List Right) (requests : List Slot)
    (other : Slot) (outside : other ∉ requests) :
    (requests.foldl (editOne edit) acl).filter (fun r => decide (key r = other)) =
      acl.filter (fun r => decide (key r = other)) := by
  induction requests generalizing acl with
  | nil => rfl
  | cons k rest ih =>
    have ne : k ≠ other := fun h => outside (by simp [h])
    have tail : other ∉ rest := fun h => outside (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons,ih _ tail,unrelated edit acl k other ne]

/-- A mask error makes a successful transition impossible under every
completion. The actual first SQLSTATE may concern an earlier lookup. -/
theorem mask_excludes (bad : requested cmd = .error e)
    (cert : Certificate st cat cmd) : False := by
  have step := cert.step
  unfold apply at step
  rw [bad] at step
  cases h : bindTargets cert.before cert.catalog cmd with
  | error issue => rw [h] at step; contradiction
  | ok pair =>
    rcases pair with ⟨ids,recipients⟩
    rw [h] at step
    contradiction

private def roleOK : SchemaRole → Bool
  | .named n => PrivilegeContract.nameOK n && n != "public"
  | _ => true

private def argumentOK (arg : RoutineTargetArg) : Bool := Id.run do
  let .named t := arg.type | return false
  return (arg.mode == .input || arg.mode == .unspecified) && !t.setOf &&
    !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty

private def targetOK : ExtendedPrivilegeTargets → Bool
  | .routines _ ts => !ts.isEmpty && ts.all fun t =>
    t.indirection.isEmpty && (t.path.length == 1 || t.path.length == 2) &&
    t.path.all PrivilegeContract.nameOK &&
    t.arguments.all fun args => args.length ≤ 100 && args.all argumentOK
  | .routinesInSchemas _ ns => !ns.isEmpty && ns.all PrivilegeContract.nameOK
  | .largeObjects raw => !raw.isEmpty && raw.all fun x => (oid x).isOk
  | .parameters paths => !paths.isEmpty && paths.all fun path =>
    let n := String.intercalate "." path
    PrivilegeContract.nameOK n && n.toList.all (·.toNat < 128) &&
      (GucContract.customName n || !n.contains '.')

def inScope (cmd : ExtendedPrivileges) : Bool :=
  cmd.grantor.isNone && !cmd.grantees.isEmpty && cmd.grantees.all roleOK &&
  (cmd.edit != .grant true || !cmd.grantees.contains .publicRole) && targetOK cmd.targets

structure Program (cmd : ExtendedPrivileges) where
  supported : inScope cmd = true
  rights : List Name
  expanded : requested cmd = .ok rights
  nonempty : rights ≠ []
  allowed : rights.all (mask cmd.targets).contains = true

private def directOnly (b : Bool) : Result Unit := unless b do throw .outside
private def publicOK (b : Bool) : Result Unit := unless b do throw (.sql "0LP01")

def write (c : Catalog) (edit : PrivilegeEdit) (ns : List Name) (rs : List (Option Name))
    (owner : Name) (acl : List Grant) : Result (List Grant) := do
  let actor := c.names.owners.actor
  directOnly (owner == actor || c.names.owners.roles.any (fun r => r.name == actor && r.superuser))
  directOnly (acl.all (·.grantor == owner))
  publicOK (edit != .grant true || !rs.contains none)
  let start := acl.map (fun g => Right.mk g.grantee g.privilege g.grantable)
  let result := (slots ns rs).foldl (editOne edit) start
  return result.map fun g => ⟨owner,g.grantee,g.privilege,g.grantable⟩

theorem write_exact (c : Catalog) (edit : PrivilegeEdit) (ns : List Name) (rs : List (Option Name))
    (owner : Name) (acl : List Grant) :
    write c edit ns rs owner acl = editAcl c owner acl edit ns rs := by
  simp only [write,editAcl,fold_slots]
  rfl

def Program.run (p : Program cmd) (s : State) (c : Catalog) : Result (State × Catalog) := do
  let (ids,recipients) ← bindTargets s c cmd
  updateTargets s c cmd ids p.rights (write c cmd.edit p.rights recipients)

theorem Program.exact (p : Program cmd) (s : State) (c : Catalog) :
    p.run s c = apply s c cmd := by
  have eq (rs : List (Option Name)) :
      write c cmd.edit p.rights rs = fun o a => editAcl c o a cmd.edit p.rights rs := by
    funext o a
    exact write_exact ..
  simp only [run,apply,p.expanded,eq]
  rfl

theorem Program.iff_success (p : Program cmd) (wf : legal s c = true) :
    Nonempty (Certificate (some s) (some c) cmd) ↔
      ∃ state catalog, p.run s c = .ok (state,catalog) ∧ legal state catalog = true := by
  rw [p.exact]
  constructor
  · rintro ⟨cert⟩
    have inputs : (s,c) = (cert.before,cert.catalog) :=
      Prod.ext (Option.some.inj cert.supplied.1) (Option.some.inj cert.supplied.2)
    have eq := congrArg (fun sc : State × Catalog => apply sc.1 sc.2 cmd) inputs
    exact ⟨_,_,eq.trans cert.step,cert.output⟩
  · rintro ⟨state,catalog,step,out⟩
    exact ⟨⟨s,c,⟨rfl,rfl⟩,wf,state,catalog,step,out⟩⟩

inductive Decision (cmd : ExtendedPrivileges) where
  | invalid (code : String) (bad : requested cmd = .error (.sql code))
  | valid (program : Program cmd)

structure Plan (source : String) (cmd : ExtendedPrivileges) where
  before : PrivilegePrerequisites.ExtendedReport source cmd
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  decision : Decision cmd

def check? (r : PrivilegePrerequisites.ExtendedReport source cmd) : Option (Plan source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match expanded : requested cmd with
      | .error (.sql code) => return ⟨r,compact,empty,.invalid code expanded⟩
      | .ok rights =>
        if supported : inScope cmd then
          if nonempty : rights ≠ [] then
            if allowed : rights.all (mask cmd.targets).contains then
              return ⟨r,compact,empty,.valid ⟨supported,rights,expanded,nonempty,allowed⟩⟩
        none
      | _ => none
    | _ => none
  else none

def conditions := [
  "Supply the effective path, complete routine overloads and input types, schema expansion, large-object addresses, role bindings, parameter names and aliases, and stored ACLs in PostgreSQL 16.15.",
  "Resolve targets before grantees. Require owner or superuser authority and direct owner grants only. For parameters the owner is the bootstrap role. No delegated grants, concurrent changes, hooks or event triggers.",
  "Apply the edits to each resolved target in order. Both the initial and resulting inventories must be legal. Missing prerequisites can prevent execution."]

def Plan.invalid (p : Plan source cmd) : Bool := p.decision matches .invalid ..

theorem Plan.excludes (p : Plan source cmd) (invalid : p.invalid = true) :
    ¬ Nonempty (Certificate st cat cmd) := by
  rintro ⟨cert⟩
  cases h : p.decision with
  | valid _ => simp [Plan.invalid,h] at invalid
  | invalid _ bad => exact mask_excludes bad cert

private def mode : PrivilegeEdit → String
  | .grant false => "add-preserving-option"
  | .grant true => "add-with-option"
  | .revoke true _ => "clear-option"
  | .revoke false _ => "remove"

private def inputType (arg : RoutineTargetArg) : String :=
  match arg.type with
  | .named t => t.base.toSql
  | _ => ""

private def binding : ExtendedPrivilegeTargets → Json
  | .routines _ ts => Json.mkObj [
      ("inputTypes",toJson (ts.map fun t => t.arguments.map (·.map inputType))),
      ("defaultPublicExecute",toJson true)]
  | .routinesInSchemas .. => Json.mkObj [
      ("expandAll",toJson true),("defaultPublicExecute",toJson true)]
  | .largeObjects ids => Json.mkObj [
      ("objectIds",toJson (ids.filterMap fun x => (oid x).toOption))]
  | .parameters paths => Json.mkObj [
      ("beforeAlias",toJson (paths.map fun p => (String.intercalate "." p).toLower)),
      ("skipAbsentOnRevoke",toJson true),("removeWhenDefault",toJson true)]

def Plan.json (p : Plan source cmd) : Json :=
  let base := p.before.json
  match p.decision with
  | .invalid code _ =>
    let fields := [("status",toJson "invalid"),("resolution",toJson "privilege-refutation"),
      ("allowed",toJson (mask cmd.targets)),("maskError",toJson code)]
    fields.foldl (fun row f => row.setObjVal! f.1 f.2) base
  | .valid program =>
    let requests := cmd.grantees.flatMap fun r => program.rights.map fun n =>
      Json.mkObj [("grantee",ObjectPrerequisites.recipient r),("privilege",toJson n)]
    let effect := Json.mkObj [("binding",binding cmd.targets),("operation",toJson (mode cmd.edit)),
      ("ownerDefaults",toJson (mask cmd.targets)),("slots",toJson requests)]
    let fields := [("status",toJson "valid"),("resolution",toJson "conditional-owner-edit"),
      ("conditions",toJson conditions),("effect",effect)]
    fields.foldl (fun row f => row.setObjVal! f.1 f.2) base

end SQLean.ExtendedPrivilegeContract.Actions
