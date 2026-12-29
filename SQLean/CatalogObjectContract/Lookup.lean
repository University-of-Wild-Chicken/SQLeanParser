import SQLean.SchemaMoveContract.Checker

/-! Lookup and authorization from a closed owner or rename inventory.
A comment writes one address regardless of the old description. An
extension membership write still needs the dependency and ACL rows. -/
namespace SQLean.CatalogObjectContract.Lookup
open Advanced
open Lean (Json)

def single (source field : String) : Bool := Id.run do
  let some doc := (Json.parse source).toOption | return false
  let some fields := doc.getObj?.toOption | return false
  return (doc.getObjVal? "tables").toOption == some (.arr #[]) &&
    fields.contains field && fields.toList.all fun (k,v) =>
      k == "tables" || k == field || (k == "rawModeVariables" && v == Json.arr #[])

private def active (s : ObjectOwnerContract.State) : Bool :=
  s.closedNames?.isSome && s.searchPath.all (fun ns => !ns.startsWith "pg_temp_" && ns != "pg_temp")

/-- Feed the unchanged owner checker only an actual nested owner state.
The enclosing registration must itself be legal. -/
def projectedOwner? (source : String) : Option ObjectOwnerContract.State := do
  if single source "renameState" then
    let some s ← (RenameContract.decode source).toOption | none
    guard (RenameContract.legal s && active s.owners)
    return s.owners
  guard (single source "catalogObjects")
  let some s ← (decode source).toOption | none
  guard (legal s && active s.inventory.owners)
  return s.inventory.owners

/-- The raw type parser also accepts a direct owner snapshot. An
alternate inventory must be the sole registration and cover the
effective search path, including pg_catalog. -/
def typeOwner? (source : String) : Option ObjectOwnerContract.State := do
  let s ← if single source "objectOwners" then do
    let some s ← (ObjectOwnerContract.decode source).toOption | none
    guard (ObjectOwnerContract.legal s && active s)
    pure s
  else projectedOwner? source
  guard (s.searchPath.contains "pg_catalog")
  return s

def inventory? (source : String) : Option (Bool × State) := do
  let (only,inv) ← if single source "renameState" then do
    let some s ← (RenameContract.decode source).toOption | none
    pure (false,s)
  else do
    guard (single source "objectOwners")
    let some s ← (ObjectOwnerContract.decode source).toOption | none
    pure (true,RenameContract.State.mk s [] [] [])
  guard (active inv.owners)
  let keys ← inv.owners.closedNames?
  return (only,⟨inv,keys,[],[],false,[],[],none,none⟩)

/-- Equality of slices forgets descriptions, membership, pair tables,
large object settings and, for owner-only input, all rename metadata. -/
def slice (only : Bool) (s : State) : State :=
  let inv := RenameContract.State.mk s.inventory.owners
    (if only then [] else s.inventory.relations) (if only then [] else s.inventory.members)
    (if only then [] else s.inventory.signatures)
  ⟨inv,s.closedNames,[],[],false,[],[],none,none⟩

def covered (only : Bool) : ObjectReference → Bool
  | .cast .. | .transform .. | .largeObject .. => false
  | .constraint .. | .attached .. => !only
  | .routine k _ ds os => !only || k == .function || k == .aggregate || (os.isNone && (ds.getD []).isEmpty)
  | .writtenRoutine k _ ds os => !only || k == .function || k == .aggregate || (os.isNone && (ds.getD []).isEmpty)
  | _ => true

theorem resolve_slice (s : State) (ok : covered only t = true) :
    resolve (slice only s) t = resolve s t := by
  cases t <;> cases only <;> first | rfl | contradiction | skip
  case routine.true k _ ds os | writtenRoutine.true k _ ds os =>
    cases k <;> first | rfl | skip
    all_goals cases os <;> first | contradiction | skip
    all_goals cases ds <;> first | rfl | skip
    all_goals rename_i xs; cases xs <;> first | rfl | contradiction

theorem resolve_same {s f : State} (same : slice only s = slice only f)
    (ok : covered only t = true) : resolve s t = resolve f t := by
  rw [← resolve_slice s ok, ← resolve_slice f ok, same]

/-- For an owner-only registration, try the lookup without proallargtypes.
The full signature check deliberately returns outside whenever it reaches
a candidate without the corresponding signature row. -/
def routineTarget : ObjectReference → Bool
  | .routine .. | .writtenRoutine .. => true
  | _ => false

def routineKnown (f : State) (t : ObjectReference) : Bool :=
  routineTarget t && f.inventory.signatures.isEmpty &&
    match resolve f t with
    | .error .outside => false
    | _ => true

theorem resolve_routine (s : State) (isRoutine : routineTarget t = true) :
    RenameContract.Refines (resolve (slice true s) t) (resolve s t) := by
  cases t <;> try contradiction
  case routine k ns ds os =>
    unfold resolve
    apply RenameContract.Refines.prefix
    intro _
    exact (RenameContract.routine_refine s.inventory k ns ds os).bind
  case writtenRoutine k ns ds os =>
    unfold resolve
    apply RenameContract.Refines.prefix
    intro _
    exact (RenameContract.written_refine s.inventory k ns ds os).bind

theorem resolve_known {s f : State} (same : slice only s = slice only f)
    (h : routineKnown f t = true) : resolve s t = resolve f t := by
  simp only [routineKnown,Bool.and_eq_true,List.isEmpty_iff] at h
  have rows : slice true s = slice true f := by
    have eq := congrArg (slice true) same
    exact eq
  have p := resolve_routine s h.1.1
  have eq : resolve (slice true f) t = resolve f t := by
    have e : resolve f t = resolve {f with inventory := {f.inventory with signatures := []}} t := by
      rw [← h.1.2]
    rw [e]
    have ok := h.1.1
    cases t <;> first | rfl | contradiction
  rw [rows,eq] at p
  exact p.settled (by intro bad; rw [bad] at h; exact Bool.noConfusion h.2)

def determined (only : Bool) (f : State) (t : ObjectReference) : Bool :=
  covered only t || (fixedByOwners f t || routineKnown f t)

theorem resolve_determined {s f : State} (same : slice only s = slice only f)
    (ok : determined only f t = true) : resolve s t = resolve f t := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact resolve_same same h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have names := congrArg State.closedNames same
    have owners := congrArg (fun u => u.inventory.owners) same
    exact resolve_fixed owners names h
  · exact resolve_known same h

inductive Decision where
  | refused (code : String)
  | comment (addr : Address) (value : Option String)

def extension (s : State) (n : Name) :=
  ObjectOwnerContract.lookup s.inventory.owners "pg_extension" false [n] (fun _ => true)

inductive Judgment (only : Bool) (f : State) : CatalogObjectCommand → Decision → Prop where
  | comment (ok : determined only f t = true) (found : resolve f t = .ok b)
      (access : b.authorized = true) (text : v.all (fun value : String => !value.contains (Char.ofNat 0)) = true)
      (positive : 0 < b.address.oid) : Judgment only f (.comment t v) (.comment b.address v)
  | missing (ok : determined only f t = true) (failed : resolve f t = .error (.sql code)) :
      Judgment only f (.comment t v) (.refused code)
  | denied (ok : determined only f t = true) (found : resolve f t = .ok b) (bad : b.authorized = false) :
      Judgment only f (.comment t v) (.refused "42501")
  | absent (miss : extension f n = none) (closed : f.closedNames.contains ("pg_extension",n) = true) :
      Judgment only f (.extensionMember n add t) (.refused "42704")
  | forbidden (found : extension f n = some e) (bad : owns f e = false) :
      Judgment only f (.extensionMember n add t) (.refused "42501")
  | memberMissing (ext : extension f n = some e) (auth : owns f e = true)
      (ok : determined only f t = true) (failed : resolve f t = .error (.sql code)) :
      Judgment only f (.extensionMember n add t) (.refused code)
  | memberDenied (ext : extension f n = some e) (auth : owns f e = true)
      (ok : determined only f t = true) (found : resolve f t = .ok b) (bad : b.authorized = false) :
      Judgment only f (.extensionMember n add t) (.refused "42501")

structure Checked (source : String) (cmd : CatalogObjectCommand) where
  only : Bool
  facts : State
  supplied : inventory? source = some (only,facts)
  consistent : legal facts = true
  action : actionError cmd = none
  result : Decision
  checked : Judgment only facts cmd result

theorem Checked.excludes {source cmd} (c : Checked source cmd) {s : State}
    (same : slice c.only s = slice c.only c.facts) (bad : c.result = .refused code) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  have names : s.closedNames = c.facts.closedNames := by have h := congrArg State.closedNames same; exact h
  have ext : extension s = extension c.facts := by have h := congrArg extension same; exact h
  have owner : owns s = owns c.facts := by have h := congrArg owns same; exact h
  have proof := c.checked
  rw [bad] at proof
  apply noCertificate (e := .sql code)
  cases proof with
  | missing ok failed => simp [evaluate,resolve_determined same ok,failed]
  | denied ok found blocked => simp [evaluate,resolve_determined same ok,found,blocked]
  | absent miss closed => simp only [evaluate, ← extension.eq_1,ext,miss,names,closed,ite_true]
  | forbidden found blocked => simp [evaluate, ← extension.eq_1,ext,found,owner,blocked]
  | memberMissing found auth ok failed =>
    simp [evaluate, ← extension.eq_1,ext,found,owner,auth,resolve_determined same ok,failed]
  | memberDenied found auth ok bound blocked =>
    simp [evaluate, ← extension.eq_1,ext,found,owner,auth,resolve_determined same ok,bound,blocked]

private def derive? (only : Bool) (f : State) :
    (cmd : CatalogObjectCommand) → Option {d // Judgment only f cmd d}
  | .comment t v => do
    if ok : determined only f t then
      match h : resolve f t with
      | .error (.sql _) => return ⟨_,.missing ok h⟩
      | .ok b =>
        if auth : b.authorized then
          if text : v.all (fun value => !value.contains (Char.ofNat 0)) then
            if pos : 0 < b.address.oid then return ⟨_,.comment ok h auth text pos⟩
          none
        else return ⟨_,.denied ok h (by simpa using auth)⟩
      | _ => none
    else none
  | .extensionMember n _ t => do
    match h : extension f n with
    | none =>
      if closed : f.closedNames.contains ("pg_extension",n) then return ⟨_,.absent h closed⟩
      none
    | some e =>
      if auth : owns f e then
        if ok : determined only f t then
          match r : resolve f t with
          | .error (.sql _) => return ⟨_,.memberMissing h auth ok r⟩
          | .ok b =>
            if bad : b.authorized = false then return ⟨_,.memberDenied h auth ok r bad⟩
            none
          | _ => none
        else none
      else return ⟨_,.forbidden h (by simpa using auth)⟩

def inspect? (source : String) (cmd : CatalogObjectCommand) : Option (Checked source cmd) := do
  let ⟨(only,s),h⟩ ← (inventory? source).attach
  if valid : legal s then
    if action : actionError cmd = none then
      let ⟨d,p⟩ ← derive? only s cmd
      return ⟨only,s,h,valid,action,d,p⟩
  none

def conditions := [
  "Stable PostgreSQL 16.15 names, overloads, registered parent members, encoding-compatible collations, search path and effective ownership.",
  "A comment changes only the resolved description. Its prior value and extension membership are not supplied."]


private theorem beq_self (a : Address) : (a == a) = true := by
  cases a
  simp [BEq.beq,SecurityLabelContract.instBEqAddress.beq]

private def sound (d : Description) : Bool :=
  !d.value.isEmpty && !d.value.contains (Char.ofNat 0) && d.address.oid > 0

private theorem preserve (s : State) (a : Address) (v : Option String)
    (pos : 0 < a.oid) (text : v.all (fun value => !value.contains (Char.ofNat 0)) = true)
    (unique : (s.descriptions.map Description.address).Nodup)
    (clean : s.descriptions.all sound = true) :
    let ds := (storeComment s a v).descriptions
    (ds.map Description.address).Nodup ∧ ds.all sound = true := by
  rw [List.all_eq_true] at clean
  simp only [storeComment,List.all_eq_true]
  cases val : v.filter (!·.isEmpty) with
  | none =>
    exact ⟨unique.sublist (List.filter_sublist.map _), fun d h => clean d (List.mem_filter.mp h).1⟩
  | some value =>
    obtain ⟨rfl,nonempty⟩ := Option.filter_eq_some_iff.mp val
    change (!value.contains (Char.ofNat 0)) = true at text
    dsimp only
    split
    next =>
      constructor
      · rw [List.map_map]
        refine (List.map_congr_left ?_ : _ = s.descriptions.map Description.address) ▸ ?_
        · intro d _
          simp only [Function.comp_apply]
          split <;> rfl
        exact unique
      · intro d h
        obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp h
        have old := clean orig mem
        split
        · simp only [sound,Bool.and_eq_true] at old ⊢
          exact ⟨⟨nonempty,text⟩,old.2⟩
        exact old
    next fresh =>
      constructor
      · rw [List.map_append,List.nodup_append]
        refine ⟨unique, by simp, ?_⟩
        intro b hb c hc eq
        have ca : c = a := by simpa using hc
        obtain ⟨d,hd,db⟩ := List.mem_map.mp hb
        exact fresh (List.any_eq_true.mpr ⟨d,hd,by rw [db,eq,ca]; exact beq_self _⟩)
      · intro d h
        rcases List.mem_append.mp h with old|new
        · exact clean d old
        obtain rfl := List.mem_singleton.mp new
        simp only [sound,Bool.and_eq_true]
        exact ⟨⟨nonempty,text⟩,decide_eq_true pos⟩

theorem legal_comment (s : State) (a : Address) (v : Option String)
    (wf : legal s = true) (pos : 0 < a.oid)
    (text : v.all (fun value => !value.contains (Char.ofNat 0)) = true) :
    legal {s with descriptions := (storeComment s a v).descriptions} = true := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at wf ⊢
  obtain ⟨⟨⟨⟨rest,unique⟩,clean⟩,members⟩,acl⟩ := wf
  obtain ⟨uniq,ok⟩ := preserve s a v pos text unique clean
  exact ⟨⟨⟨⟨rest,uniq⟩,ok⟩,members⟩,acl⟩

/-- Every legal completion has a certificate with the same address and
the same single-row write, including replacement and deletion. -/
theorem Checked.certificate {source cmd} (c : Checked source cmd) {s : State}
    (same : slice c.only s = slice c.only c.facts) (ok : c.result = .comment a v)
    (valid : legal s = true) :
    ∃ cert : Certificate (some s) cmd, cert.address = a ∧ cert.after = storeComment s a v := by
  have proof := c.checked
  rw [ok] at proof
  cases proof with
  | comment cover found access text pos =>
    have lookup := (resolve_determined same cover).trans found
    exact ⟨⟨s,rfl,valid,c.action,_,_,.comment lookup access text,
      legal_comment s _ _ valid pos text⟩,rfl,rfl⟩

/-- Resolving a schema move consumes no pg_namespace dependency or
location rows. Operator classes and families also consult access methods,
so they cannot use this projection. -/
def relocationTarget : SchemaMoveTarget → Bool
  | .catalog (.operatorGroup ..) => false
  | _ => true

def relocationFacts (s : State) : SchemaMoveContract.State :=
  ⟨s,[],[],[],[],[]⟩

theorem relocation_resolution (s : SchemaMoveContract.State) (ok : relocationTarget t = true) :
    SchemaMoveContract.resolve (relocationFacts s.catalog) t = SchemaMoveContract.resolve s t := by
  cases t with
  | typePath => rfl
  | catalog ref => cases ref <;> first | rfl | contradiction

private def relocation? (source : String) : Option State := do
  guard (single source "catalogObjects")
  let some s ← (decode source).toOption | none
  guard (active s.inventory.owners)
  return s

/-- Schema moves can also start from sole ownership and rename
inventories. Distinguish omitted overload metadata from an empty list. -/
def moveInput? (source : String) : Option (Bool × State) := do
  if let some s := relocation? source then
    guard (s.closedNames.all fun (cat,n) => ObjectOwnerContract.closed s.inventory.owners cat n)
    return (false,s)
  inventory? source

structure Refused (source : String) (cmd : SchemaMove) where
  catalog : State
  supplied : relocation? source = some catalog
  consistent : legal catalog = true
  action : SchemaMoveContract.actionError cmd = none
  covered : relocationTarget cmd.target = true
  code : String
  failed : SchemaMoveContract.resolve (relocationFacts catalog) cmd.target = .error (.sql code)

theorem Refused.excludes {source cmd} (r : Refused source cmd) {s : SchemaMoveContract.State}
    (same : s.catalog = r.catalog) : ¬ Nonempty (SchemaMoveContract.Certificate (some s) cmd) := by
  apply SchemaMoveContract.noSource (e := .sql r.code)
  rw [← relocation_resolution s r.covered, same]
  exact r.failed

def inspectMove? (source : String) (cmd : SchemaMove) : Option (Refused source cmd) := do
  let ⟨s,h⟩ ← (relocation? source).attach
  if valid : legal s then
    if action : SchemaMoveContract.actionError cmd = none then
      if cover : relocationTarget cmd.target then
        match failed : SchemaMoveContract.resolve (relocationFacts s) cmd.target with
        | .error (.sql _) => return ⟨s,h,valid,action,cover,_,failed⟩
        | _ => none
  none

end SQLean.CatalogObjectContract.Lookup
