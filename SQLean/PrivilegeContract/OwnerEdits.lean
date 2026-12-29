import SQLean.PrivilegeContract.Partial

/-! Reconstruct just the expanded ACLs needed by a GRANT or REVOKE.
The object inventory does not say that column grants are absent. A
column-sensitive edit needs complete pg_attribute facts for its target. -/
namespace SQLean.PrivilegeContract.OwnerEdits
open Advanced
open Lean (Json FromJson ToJson fromJson? toJson)

abbrev Grant := ObjectOwnerContract.Grant
abbrev Row := ObjectOwnerContract.Object

structure Attribute where
  name : Name
  acl : List Grant
  deriving Repr, BEq, FromJson, ToJson

structure Relation where
  oid : Nat
  defaultAcl : Bool
  columns : List Attribute
  deriving Repr, BEq, FromJson, ToJson

structure Input where
  owners : Partial.Inventory
  relations : Option (List Relation)
  deriving Repr, BEq

def relation (inp : Input) (oid : Nat) : Option Relation :=
  (inp.relations.getD []).find? (·.oid == oid)

def tableKinds := ["r","p","m","f","v"]

private def attributeOK (o : Partial.Inventory) (sequence : Bool) (attr : Attribute) : Bool :=
  let roles := o.roles.map (·.name)
  (attr.acl.map fun g => (g.grantor,g.grantee,g.privilege)).Nodup &&
    attr.acl.all fun g => roles.contains g.grantor && g.grantee.all roles.contains &&
      (!g.grantable || g.grantee.isSome) && g.privilege == g.privilege.toUpper &&
      (if sequence then g.privilege == "SELECT" else columnMask.contains g.privilege.toLower)

private def relationOK (o : Partial.Inventory) (r : Relation) : Bool := Id.run do
  let some obj := o.objects.find? (fun row => row.catalog == "pg_class" && row.oid == r.oid)
    | return false
  let names := r.columns.map (·.name)
  return r.defaultAcl == obj.acl.isNone && names.Nodup && names.all nameOK &&
    (obj.kind == "v" || systemAttributes.all names.contains) &&
    r.columns.all (attributeOK o (obj.kind == "S")) &&
    (if obj.kind == "S" then names.all sequenceAttributes.contains &&
      sequenceAttributes.all names.contains else tableKinds.contains obj.kind)

def input? (source : String) : Option Input := do
  let fields ← (← (Json.parse source).toOption).getObj?.toOption
  let o ← CatalogObjectContract.Lookup.typeOwner? (Json.obj (fields.erase "relationAclColumns")).compress
  let some raw := fields.get? "relationAclColumns" | return ⟨o,none⟩
  let details : List Relation ← (fromJson? raw).toOption
  guard (toJson details == raw && (details.map (·.oid)).Nodup && details.all (relationOK o))
  return ⟨o,some details⟩

def kind? (obj : Row) : Option PrivilegeObjectKind := do
  match obj.catalog with
  | "pg_class" =>
    if obj.kind == "S" then return .sequence
    guard (tableKinds.contains obj.kind)
    return .table
  | "pg_type" =>
    guard (!obj.implicitArray && !obj.relationRow)
    if obj.kind == "d" then return .domain
    guard (["b","c","e","r","m"].contains obj.kind)
    return .typeName
  | "pg_foreign_server" => return .foreignServer
  | _ => none

def attributeNames (inp : Input) (obj : Row) : Option (List Name) :=
  if obj.catalog != "pg_class" then none
  else if obj.kind == "S" then some sequenceAttributes
  else (relation inp obj.oid).map fun r => r.columns.map (·.name)

def names (selection : PrivilegeSelection) : List Name :=
  match selection with
  | .all cols => cols
  | .listed xs => xs.flatMap (·.columns)

/-- For example, a DELETE revocation only touches the relation ACL.
A SELECT revocation can also remove grants on system attributes. -/
def touchesColumns (kind : PrivilegeObjectKind) (cmd : ObjectPrivileges) : Bool :=
  !(names cmd.privileges).isEmpty || match cmd.edit,cmd.privileges with
    | .grant _,_ => false
    | .revoke ..,.all _ => true
    | .revoke ..,.listed xs =>
      xs.any fun x => if kind == .sequence then x.name == "select" else columnMask.contains x.name

/-- A view can expose any names, including a user alias called ctid.
For sequences all live attributes are known. For tables this list is
a lower bound on the live names. -/
def fixedAttributes (row : Row) : List Name :=
  if row.catalog != "pg_class" then []
  else if row.kind == "S" then sequenceAttributes
  else if row.kind == "v" then []
  else systemAttributes

/-- The owner retains implicit grant options after a self-revocation.
PUBLIC can never hold any grant option. These recipients cannot lose
authority for a dependent grant. Only statically known column names may be used. -/
def independentRevoke (o : Partial.Inventory) (cmd : ObjectPrivileges) : Bool :=
  match cmd.edit with
  | .grant _ => false
  | .revoke .. =>
    cmd.grantees.all fun r =>
      match r with
      | .currentRole | .currentUser | .publicRole => true
      | .sessionUser => o.sessionUser == o.actor
      | .named n => n == o.actor

structure Selected where
  row : Row
  id : ObjectId
  columns : List Attribute
  deriving Repr, BEq

def select? (inp : Input) (cmd : ObjectPrivileges) (k : PrivilegeObjectKind)
    (r : ConstraintRef) : Option Selected := do
  guard (Partial.objectProbe inp.owners k r == .pass)
  let row ← Partial.target inp.owners k r
  let actual ← kind? row
  guard (row.owner == inp.owners.actor && row.schema.all (fun n => !n.startsWith "pg_") &&
    (actual == k || (k == .table && actual == .sequence) || (k == .typeName && actual == .domain)))
  let details := if row.catalog == "pg_class" then relation inp row.oid else none
  guard (row.acl.isSome || details.any (·.defaultAcl))
  guard (row.catalog != "pg_class" || details.isSome || !touchesColumns actual cmd ||
    (inp.relations.isNone && (names cmd.privileges).all (fixedAttributes row).contains &&
      (independentRevoke inp.owners cmd || (cmd.edit == .grant true && cmd.grantees.contains .publicRole))))
  let cols := (details.map (·.columns)).getD ((fixedAttributes row).map fun n => ⟨n,[]⟩)
  guard (((row.acl.getD []) ++ (cols.flatMap (·.acl))).all (fun g => g.privilege == g.privilege.toUpper))
  return ⟨row,⟨actual,row.name,row.schema⟩,cols⟩

def Selected.object (sel : Selected) : Object :=
  ⟨sel.id,sel.row.owner,sel.columns.map (·.name)⟩

def Selected.entries (sel : Selected) : List Entry :=
  let item := fun col (g : Grant) =>
    (⟨sel.id,col,g.privilege.toLower,g.grantee,g.grantor,g.grantable⟩ : Entry)
  let acl := match sel.row.acl with
    | some rows => rows.map (item none)
    | none => (mask sel.id.kind).map fun p => ⟨sel.id,none,p,some sel.row.owner,sel.row.owner,false⟩
  acl ++ sel.columns.flatMap fun a => a.acl.map (item (some a.name))

def projection (inp : Input) (selected : List Selected) : State :=
  let o := inp.owners
  {database := o.database, currentUser := o.actor, sessionUser := o.sessionUser
   roles := o.roles.map (·.name), namespaces := o.usableSchemas, usableSchemas := o.usableSchemas
   searchPath := o.searchPath, objects := selected.map Selected.object
   acl := selected.flatMap Selected.entries}

def selection? (inp : Input) (cmd : ObjectPrivileges) : Option (List Selected) := do
  let .objects k refs := cmd.targets | none
  guard (!refs.isEmpty)
  return (← refs.mapM (select? inp cmd k)).eraseDups

def grants (s : State) (id : ObjectId) (col : Option Name) : List Grant :=
  s.acl.filterMap fun a =>
    if a.object == id && a.column == col then
      some ⟨a.grantor,a.grantee,a.privilege.toUpper,a.grantable⟩ else none

/-- A column-only command leaves a NULL relation ACL physically NULL. -/
def relationWrite (cmd : ObjectPrivileges) : Bool :=
  match cmd.privileges with
  | .all cols => cols.isEmpty
  | .listed rights => rights.any (fun x => x.columns.isEmpty)

def matchKey (row : Row) (sel : Selected) :=
  row.catalog == sel.row.catalog && row.oid == sel.row.oid

def patchRow (cmd : ObjectPrivileges) (selected : List Selected) (out : State) (row : Row) : Row :=
  match selected.find? (matchKey row) with
  | none => row
  | some sel => if relationWrite cmd then {row with acl := some (grants out sel.id none)} else row

def patchRelation (cmd : ObjectPrivileges) (selected : List Selected) (out : State)
    (r : Relation) : Relation :=
  match selected.find? (fun sel => sel.row.catalog == "pg_class" && sel.row.oid == r.oid) with
  | none => r
  | some sel =>
    {r with defaultAcl := r.defaultAcl && !relationWrite cmd
            columns := r.columns.map fun a => {a with acl := grants out sel.id (some a.name)}}

def patch (inp : Input) (cmd : ObjectPrivileges) (selected : List Selected) (out : State) : Input :=
  {owners := {inp.owners with objects := inp.owners.objects.map (patchRow cmd selected out)}
   relations := inp.relations.map (List.map (patchRelation cmd selected out))}

def coherent (inp : Input) :=
  ObjectOwnerContract.legal inp.owners && inp.relations.all (fun rows =>
    (rows.map (·.oid)).Nodup && rows.all (relationOK inp.owners))

structure Transition (source : String) (cmd : ObjectPrivileges) where
  input : Input
  supplied : input? source = some input
  selected : List Selected
  resolved : selection? input cmd = some selected
  next : State
  valid : Valid (projection input selected) cmd next
  legal : coherent (patch input cmd selected next) = true
  result : List Selected
  picked : selection? (patch input cmd selected next) cmd = some result
  same : {projection (patch input cmd selected next) result with acl := next.acl} = next
  entries : ((projection (patch input cmd selected next) result).acl).Perm next.acl

def Transition.output (t : Transition source cmd) := patch t.input cmd t.selected t.next

theorem Transition.successor (t : Transition source cmd) {rows}
    (seen : selection? t.output cmd = some rows) :
    ∃ next, Valid (projection t.input t.selected) cmd next ∧
      {projection t.output rows with acl := next.acl} = next ∧
      ∀ e, e ∈ (projection t.output rows).acl ↔ e ∈ next.acl := by
  rw [Option.some.inj (seen.symm.trans t.picked)]
  exact ⟨t.next,t.valid,t.same,fun _ => t.entries.mem_iff⟩

theorem Transition.unchanged (t : Transition source cmd) {row}
    (known : row ∈ t.input.owners.objects) (other : t.selected.find? (matchKey row) = none) :
    row ∈ t.output.owners.objects := by
  exact List.mem_map.mpr ⟨row,known,by simp [patchRow,other]⟩

theorem Transition.untouched_columns (t : Transition source cmd) {rs row}
    (known : t.input.relations = some rs) (registered : row ∈ rs)
    (other : t.selected.find? (fun sel => sel.row.catalog == "pg_class" && sel.row.oid == row.oid) = none) :
    row ∈ t.output.relations.getD [] := by
  simp only [Transition.output,patch,known,Option.map_some,Option.getD_some]
  exact List.mem_map.mpr ⟨row,registered,by simp [patchRelation,other]⟩

theorem deterministic (a : PrivilegeContract.Valid s cmd t₁)
    (b : PrivilegeContract.Valid s cmd t₂) : t₁ = t₂ := by
  obtain ⟨_,_,_,first,_,_,_,left⟩ := a.transition
  obtain ⟨_,_,_,second,_,_,_,right⟩ := b.transition
  rw [left,right,Option.some.inj (first.symm.trans second)]

theorem Transition.permutation (first second : Transition source cmd) :
    (projection first.output first.result).acl.Perm (projection second.output second.result).acl := by
  have prior := Option.some.inj (first.supplied.symm.trans second.supplied)
  have slots := first.resolved
  rw [prior] at slots
  have keys := Option.some.inj (slots.symm.trans second.resolved)
  have left := first.valid
  rw [prior,keys] at left
  have same := deterministic left second.valid
  exact first.entries.trans (same.symm ▸ second.entries.symm)

theorem revoke_column (stored : Entry) (col : Name) (cascade : Bool)
    (kind : stored.object.kind = .table ∨ stored.object.kind = .sequence)
    (attr : stored.column = some col)
    (acl : List Entry) :
    stored ∉ applyOne (.revoke false cascade) acl {stored with column := none} := by
  have slot : sameSlot stored stored = true := by
    have identical : (stored.object == stored.object) = true := by
      cases stored.object with
      | mk k n schema =>
        change ((k == k && (n == n && schema == schema)) = true)
        simp
        cases k <;> rfl
    simp [sameSlot,identical]
  have affectedField : affected {stored with column := none} stored = true := by
    rcases kind with table | seq
    · simp [affected,table,attr]
      rw [← attr]
      exact Or.inr ⟨Or.inl rfl,slot⟩
    · simp [affected,seq,attr]
      rw [← attr]
      exact Or.inr ⟨Or.inr rfl,slot⟩
  simp [applyOne,affectedField]

def check? (source : String) (cmd : ObjectPrivileges) (fuel : Nat) : Option (Transition source cmd) := do
  let ⟨inp,supplied⟩ ← (input? source).attach
  let ⟨selected,resolved⟩ ← (selection? inp cmd).attach
  let proof ← (PrivilegeContract.check (some (projection inp selected)) cmd fuel).toOption
  let out := proof.after
  let changed := patch inp cmd selected out
  if legal : coherent changed then
    let ⟨rows,seen⟩ ← (selection? changed cmd).attach
    let post := projection changed rows
    if same : {post with acl := out.acl} = out then
      if entries : post.acl.Perm out.acl then
        have aligned := Option.some.inj proof.supplied
        return ⟨inp,supplied,selected,resolved,out,aligned.symm ▸ proof.valid,legal,rows,seen,same,entries⟩
  none


/-- Only the first physical object can give an unconditional field error.
The lookup prefix includes every later relation and every grantee. -/
inductive SelectionIssue where
  | column | tableMask | columnMask | unknownPrivilege

/-- Check the object-level mask before processing the ordered column
privilege list. An unobserved column blocks later errors. A complete
inventory makes the same missing name a definite error. Sequence
UPDATE, INSERT and REFERENCES are ignored on existing columns, but
PostgreSQL still resolves their names. -/
def fieldIssue? (cmd : ObjectPrivileges) (actual : PrivilegeObjectKind)
    (known : List Name) (complete : Bool) : Option SelectionIssue := Id.run do
  let missing := fun ns : List Name => ns.any fun n => !known.contains n
  let absent := if complete then some SelectionIssue.column else none
  match cmd.privileges with
  | .all cols => return if missing cols then absent else none
  | .listed items =>
    if actual == .table && items.any (fun x => x.columns.isEmpty && x.name == "usage") then
      return some .tableMask
    for x in items do
      unless x.columns.isEmpty do
        if x.name != "rule" && !columnMask.contains x.name then
          let probe := {cmd with privileges := .listed [{x with columns := []}]}
          return some (if maskError probe == some "42601" then .unknownPrivilege else .columnMask)
        if missing x.columns then return absent
    return none

def firstObject? (inp : Input) (cmd : ObjectPrivileges) : Option (Object × SelectionIssue) := do
  let .objects .table (ref::_) := cmd.targets | none
  guard ((Partial.probes cmd).dropLast.all (fun p => p.inspect inp.owners cmd == .pass))
  let row ← Partial.target inp.owners .table ref
  let actual ← kind? row
  guard (row.owner == inp.owners.actor && row.schema.any (fun n => !n.startsWith "pg_"))
  let cols := attributeNames inp row
  let issue ← fieldIssue? cmd actual (cols.getD (fixedAttributes row)) cols.isSome
  -- For partial inventories test the mask with *all* written names
  -- available. A privilege error must persist even in this case.
  let obj : Object := ⟨⟨actual,row.name,row.schema⟩,row.owner,cols.getD (names cmd.privileges)⟩
  return (obj,issue)

private theorem mapM_transfer {xs : List α} {f g : α → Option β}
    (same : ∀ x ∈ xs, ∀ y, f x = some y → g x = some y)
    (prior : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact prior
  | cons x xs ih =>
    cases h : f x <;> simp [List.mapM_cons,h] at prior
    cases left : xs.mapM f <;> simp [left] at prior
    subst ys
    simp [List.mapM_cons,same x (by simp) _ h,ih (fun a ha => same a (by simp [ha])) left]

-- This is the single-item arm of privileges, exposed to the induction.
private def expandItem (obj : Object) (x : AccessPrivilege) :
    Option (List (Name × Option Name)) := do
  let p := if x.name == "temp" then "temporary" else x.name
  guard ((mask obj.id.kind).contains p)
  if x.columns.isEmpty then return [(p,none)]
  guard ((attributeMask obj).contains p && x.columns.all obj.columns.contains)
  return x.columns.map (fun n => (p,some n))

/-- A mask that fails even when every requested name is present cannot
be repaired by supplying further attributes or a different ACL. -/
theorem privileges_maximal (obj : Object) (pick : PrivilegeSelection)
    (success : privileges obj pick = some requests) :
    privileges {obj with columns := names pick} pick = some requests := by
  have fail : (failure : Option Unit) = none := rfl
  cases pick with
  | all cols =>
    cases cols with
    | nil => exact success
    | cons n rest =>
      have yes : (n :: rest).all (n :: rest).contains = true :=
        List.all_eq_true.mpr fun x hx => by simpa using hx
      cases h : (attributeMask obj).isEmpty <;>
        simp [privileges,names,show attributeMask {obj with columns := n::rest} = attributeMask obj from rfl,
          h,guard,fail,yes] at success ⊢
      split at success <;> simp_all
  | listed items =>
    let other := {obj with columns := names (.listed items)}
    change (do guard (!items.isEmpty); return (← items.mapM (expandItem obj)).flatten) = some requests at success
    change (do guard (!items.isEmpty); return (← items.mapM (expandItem other)).flatten) = some requests
    cases h : items.isEmpty <;> simp [h,guard,fail] at success ⊢
    cases old : items.mapM (expandItem obj) <;> simp [old] at success
    have moved : ∀ x ∈ items, ∀ y, expandItem obj x = some y → expandItem other x = some y := by
      intro x member y prior
      have cols : x.columns.all other.columns.contains = true := by
        refine List.all_eq_true.mpr fun n hn => ?_
        exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨x,member,hn⟩)
      have sameMask : attributeMask other = attributeMask obj := rfl
      have sameId : other.id = obj.id := rfl
      cases a : x.columns.isEmpty
      · cases hcol : x.columns.all obj.columns.contains
        · simp only [expandItem,a,hcol,Bool.and_false] at prior
          simp [guard,fail] at prior
        · simpa only [expandItem,a,hcol,cols,sameId,sameMask] using prior
      · simpa [expandItem,a,sameId] using prior
    simp [mapM_transfer moved old,success]

structure SelectionError (inp : Input) (cmd : ObjectPrivileges) where
  ref : ConstraintRef
  rest : List ConstraintRef
  explicit : cmd.targets = .objects .table (ref :: rest)
  first : Object
  issue : SelectionIssue
  identified : firstObject? inp cmd = some (first,issue)
  unavailable : privileges first cmd.privileges = none

private theorem SelectionError.excludes_for (m : SelectionError inp cmd)
    (known : grantTarget s .table m.ref = some obj)
    (absent : privileges obj cmd.privileges = none) : ¬ Valid s cmd after := by
  intro valid
  obtain ⟨os,changes,found,expanded,_⟩ := valid.transition
  have first := found
  rw [m.explicit] at first
  cases t : m.rest.mapM (grantTarget s .table) <;> simp [targets,List.mapM_cons,known,t] at first
  subst os
  cases r : cmd.grantees.mapM (grantee s) with
  | none => simp [edits,found,r] at expanded
  | some recipients =>
    cases recipients <;> simp [edits,found,r,List.mapM_cons,absent] at expanded

theorem SelectionError.excludes (m : SelectionError inp cmd)
    (known : grantTarget s .table m.ref = some m.first) : ¬ Valid s cmd after :=
  m.excludes_for known m.unavailable

theorem SelectionError.excludes_any_columns (m : SelectionError inp cmd)
    (maximal : m.first.columns = names cmd.privileges)
    (known : grantTarget s .table m.ref = some {m.first with columns := cols}) :
    ¬ Valid s cmd after := by
  apply m.excludes_for known
  cases ok : privileges {m.first with columns := cols} cmd.privileges with
  | none => rfl
  | some _ =>
    have lifted := privileges_maximal _ _ ok
    rw [← maximal] at lifted
    change privileges m.first cmd.privileges = some _ at lifted
    rw [m.unavailable] at lifted
    contradiction

def selectionError? (inp : Input) (cmd : ObjectPrivileges) : Option (SelectionError inp cmd) := do
  let .objects .table (ref::rest) ← some cmd.targets | none
  let ⟨(obj,issue),known⟩ ← (firstObject? inp cmd).attach
  if explicit : cmd.targets = .objects .table (ref::rest) then
    if absent : privileges obj cmd.privileges = none then
      return ⟨ref,rest,explicit,obj,issue,known,absent⟩
  none

structure PublicOption (inp : Input) (cmd : ObjectPrivileges) where
  selected : List Selected
  resolved : selection? inp cmd = some selected
  input : wellFormed (projection inp selected) = true
  changes : List Entry
  expanded : edits (projection inp selected) cmd = some changes
  forbidden : changes.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = false

theorem PublicOption.excludes (h : PublicOption inp cmd) : ¬ Valid (projection inp h.selected) cmd after := by
  intro valid
  obtain ⟨_,changes,_,written,_,_,ok,_⟩ := valid.transition
  rw [Option.some.inj (written.symm.trans h.expanded),h.forbidden] at ok
  contradiction

def publicOption? (inp : Input) (cmd : ObjectPrivileges) : Option (PublicOption inp cmd) := do
  guard (cmd.edit == .grant true && cmd.grantees.contains .publicRole &&
    (Partial.probes cmd).dropLast.all (fun p => p.inspect inp.owners cmd == .pass))
  let ⟨selected,found⟩ ← (selection? inp cmd).attach
  let s := projection inp selected
  if ok : wellFormed s then
    let ⟨changes,expanded⟩ ← (edits s cmd).attach
    if bad : changes.all (fun e => !(cmd.edit == .grant true) || e.grantee.isSome) = false then
      return ⟨selected,found,ok,changes,expanded,bad⟩
  none

/-- A nonzero relation ACL update takes place before any column
privilege is expanded. RULE and table-only rights on a sequence do not
contribute to this mask. A table's USAGE error still comes first. -/
def relationOption (inp : Input) (cmd : ObjectPrivileges) : Bool := Id.run do
  let .objects .table (ref :: _) := cmd.targets | return false
  let .listed xs := cmd.privileges | return false
  unless cmd.edit == .grant true && cmd.grantees.contains .publicRole &&
      xs.any (fun x => !x.columns.isEmpty) &&
      (Partial.probes cmd).dropLast.all (fun p => p.inspect inp.owners cmd == .pass) do
    return false
  let some row := Partial.target inp.owners .table ref | return false
  let some k := kind? row | return false
  unless row.owner == inp.owners.actor && row.schema.any (fun n => !n.startsWith "pg_") do
    return false
  if k == .table && xs.any (fun x => x.columns.isEmpty && x.name == "usage") then
    return false
  return xs.any fun x => x.columns.isEmpty && (mask k).contains x.name

private theorem mapM_member {xs : List α} {f : α → Option β}
    (h : xs.mapM f = some ys) (mem : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a tail ih =>
    cases v : f a <;> simp [List.mapM_cons,v] at h
    cases rest : tail.mapM f <;> simp [rest] at h
    subst ys
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨_,List.mem_cons_self,v⟩
    obtain ⟨y,m,e⟩ := ih rest inside
    exact ⟨y,List.mem_cons_of_mem _ m,e⟩

private theorem relation_request (ok : privileges obj (.listed xs) = some requests)
    (r : AccessPrivilege) (present : r ∈ xs) (whole : r.columns = []) :
    ∃ key, (key,none) ∈ requests := by
  change (do guard (!xs.isEmpty); return (← xs.mapM (expandItem obj)).flatten) = some requests at ok
  cases nonempty : xs.isEmpty <;> simp [nonempty,guard] at ok
  case true => contradiction
  cases es : xs.mapM (expandItem obj) <;> simp [es] at ok
  subst requests
  obtain ⟨ys,mem,single⟩ := mapM_member es present
  simp [expandItem,whole,guard] at single
  split at single <;> split at single <;> try contradiction
  all_goals
    simp at single
    subst ys
    exact ⟨_,List.mem_flatten.mpr ⟨_,mem,List.mem_cons_self⟩⟩

structure RelationOption (inp : Input) (cmd : ObjectPrivileges) : Prop where
  priority : relationOption inp cmd = true
  granting : cmd.edit = .grant true
  publicRole : SchemaRole.publicRole ∈ cmd.grantees
  target : ∃ ref rest, cmd.targets = .objects .table (ref :: rest)
  rights : ∃ xs, cmd.privileges = .listed xs ∧ ∃ x ∈ xs, x.columns = []

theorem RelationOption.excludes (bad : RelationOption inp cmd) : ¬ Valid s cmd out := by
  intro valid
  obtain ⟨_,changes,found,effect,_,_,possible,_⟩ := valid.transition
  obtain ⟨ref,rest,explicit⟩ := bad.target
  obtain ⟨items,listed,x,member,whole⟩ := bad.rights
  have first := found
  rw [explicit] at first
  cases r : grantTarget s .table ref <;> simp [targets,List.mapM_cons,r] at first
  cases tail : rest.mapM (grantTarget s .table) <;> simp [tail] at first
  rename_i objects firstObj others
  subst_vars
  cases recipients : cmd.grantees.mapM (grantee s) with
  | none => simp [edits,found,recipients] at effect
  | some rs =>
    obtain ⟨p,m,v⟩ := mapM_member recipients bad.publicRole
    simp [grantee] at v
    subst p
    cases rs with
    | nil => contradiction
    | cons a as =>
      simp [edits,found,recipients,List.mapM_cons,listed,guard,Option.bind_eq_some_iff] at effect
      obtain ⟨_,⟨_,⟨req,foundReq,rfl⟩,_,_,rfl⟩,rfl⟩ := effect
      obtain ⟨key,hkey⟩ := relation_request foundReq x member whole
      let entry : Entry := ⟨firstObj.id,none,key,none,s.currentUser,false⟩
      have forbidden : (!(cmd.edit == .grant true) || entry.grantee.isSome) = false := by
        rw [bad.granting]
        rfl
      refine Bool.noConfusion ((List.all_eq_true.mp possible entry ?_).symm.trans forbidden)
      apply List.mem_flatten.mpr
      refine ⟨_,List.mem_cons_self,List.mem_flatMap.mpr ⟨_,hkey,?_⟩⟩
      rcases List.mem_cons.mp m with rfl | rest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨none,rest,rfl⟩)

def relationOption? (inp : Input) (cmd : ObjectPrivileges) : Option (PLift (RelationOption inp cmd)) := do
  if priority : relationOption inp cmd then
    if granting : cmd.edit = .grant true then
      if listed : cmd.grantees.any (fun g => g matches .publicRole) then
        have recipient : SchemaRole.publicRole ∈ cmd.grantees := by
          obtain ⟨g,mem,isPublic⟩ := List.any_eq_true.mp listed
          cases g <;> first | contradiction | exact mem
        let .objects .table (ref :: rest) ← some cmd.targets | none
        let .listed items ← some cmd.privileges | none
        if target : cmd.targets = .objects .table (ref :: rest) then
          if rights : cmd.privileges = .listed items then
            if written : ∃ x ∈ items, x.columns = [] then
              return ⟨⟨priority,granting,recipient,⟨ref,rest,target⟩,⟨items,rights,written⟩⟩⟩
  none

inductive Rejection (inp : Input) (cmd : ObjectPrivileges) where
  | lookup (code : String) (failed : Partial.Reject inp.owners cmd (Partial.probes cmd) code)
  | objectOption (bad : RelationOption inp cmd)
  | field (bad : SelectionError inp cmd)
  | recipient (bad : PublicOption inp cmd)

def Rejection.reason : Rejection inp cmd → String × String
  | .lookup code _ => (code,"privilege-lookup")
  | .objectOption _ => ("0LP01","privilege-public")
  | .field bad => match bad.issue with
    | .column => ("42703","privilege-column")
    | .tableMask => ("0LP01","privilege-table")
    | .columnMask => ("0LP01","privilege-column-mask")
    | .unknownPrivilege => ("42601","privilege-column-name")
  | .recipient _ => ("0LP01","privilege-public")

def reject? (inp : Input) (cmd : ObjectPrivileges) : Option (Rejection inp cmd) := do
  if let some failed := Partial.first? inp.owners cmd (Partial.probes cmd) then
    return .lookup _ failed.property
  if let some early := relationOption? inp cmd then return .objectOption early.down
  if let some bad := selectionError? inp cmd then return .field bad
  return .recipient (← publicOption? inp cmd)

def conditions := Partial.conditions ++ [
  "An expanded ACL is supplied at each edited object. If relationAclColumns is present, each entry covers every live attribute, including system columns, and defaultAcl identifies physical NULL relacl. Column ACLs are expanded sets. Catalog effects beyond the selected ACLs are external."]

end SQLean.PrivilegeContract.OwnerEdits
