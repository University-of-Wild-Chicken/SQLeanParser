import SQLean.SchemaMoveContract.Partial

/-! Single-row SET SCHEMA from owner, rename or address facts. The old OID
and all unrelated locations can be left to the physical catalog. -/
namespace SQLean.SchemaMoveContract.Relocation
open Advanced Partial
open CatalogObjectContract.Lookup
open ObjectOwnerContract (validKeys registered)
open CatalogObjectContract (address)

private theorem address_eq (a b : Address) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp [BEq.beq,SecurityLabelContract.instBEqAddress.beq]

private theorem loc_eq (a b : Location) : (a == b) = true ↔ a = b := by
  change (a.address == b.address && a.schemaOid == b.schemaOid) = true ↔ a = b
  cases a; cases b
  simp [address_eq]

local instance : LawfulBEq Location where
  eq_of_beq h := (loc_eq _ _).mp h
  rfl := (loc_eq _ _).mpr rfl

/-- A logical update to an object key. No location list or pg_depend
list is synthesized from the owner rows. -/
def shifted (a : Address) (dst : Object) (x : Object) : Option Name :=
  if x.schema.isNone then none else if address x == a then some dst.name else x.schema

def admissible (c : CatalogObjectContract.State) (a : Address) (dst : Object) : Bool :=
  validKeys ((registered c.inventory.owners).map fun x => {x with schema := shifted a dst x})

def place (s : State) (out : Output) (x : Object) : Option Name :=
  if x.schema.isNone then x.schema else
    match out.locations.find? (·.address == address x) with
    | none => x.schema
    | some l => (schema? s l.schemaOid).map ObjectOwnerContract.Object.name

def Aligned (s : State) : Prop :=
  ∀ x ∈ s.catalog.inventory.owners.objects, place s (project s) x = x.schema

private theorem pointwise {s : State} {dst : Object}
    (known : schema? s dst.oid = some dst) (a : Address)
    (present : ∃ l, s.locations.find? (·.address == a) = some l)
    (aligned : Aligned s) {x : Object} (h : x ∈ s.catalog.inventory.owners.objects) :
    place s (relocate s dst.oid [a]) x = shifted a dst x := by
  have old := aligned x h
  simp only [place,relocate,project,List.find?_map,shifted] at old ⊢
  cases sch : x.schema
  · simp
  simp only [Option.isNone_some,Bool.false_eq_true,ite_false,sch] at old ⊢
  let move := fun l : Location => if [a].contains l.address then {l with schemaOid := dst.oid} else l
  have fixed : (fun l : Location => l.address == address x) ∘ move = (fun l => l.address == address x) := by
    funext l
    simp only [Function.comp_apply,move]
    split <;> rfl
  rw [fixed]
  change (match (s.locations.find? (·.address == address x)).map move with
     | none => _
     | some l => (schema? s l.schemaOid).map ObjectOwnerContract.Object.name) = _
  cases found : s.locations.find? (·.address == address x) with
  | none =>
    have diff : address x ≠ a := by
      intro eq
      obtain ⟨l,seen⟩ := present
      rw [eq,seen] at found
      contradiction
    simp [address_eq,diff]
  | some l =>
    have key := List.find?_some found
    rw [address_eq] at key
    rw [found] at old
    by_cases same : address x = a
    · simp [move,key,same,known,List.contains_cons,address_eq]
    · have rev := Ne.symm same
      simpa [move,key,List.contains_cons,address_eq,same,rev] using old

private theorem update_eq {s : State} {dst : Object}
    (known : schema? s dst.oid = some dst) (a : Address)
    (present : ∃ l, s.locations.find? (·.address == a) = some l)
    (aligned : Aligned s) :
    successor s (relocate s dst.oid [a]) =
      {s with
        catalog := CatalogObjectContract.relabel s.catalog (shifted a dst),
        locations := (relocate s dst.oid [a]).locations,
        dependencies := (relocate s dst.oid [a]).dependencies} := by
  simp only [successor,CatalogObjectContract.relabel,ObjectOwnerContract.relabel]
  congr 4
  apply List.map_congr_left
  intro x hx
  rw [← pointwise known a present aligned hx]
  simp only [place]
  split
  · rfl
  cases (relocate s dst.oid [a]).locations.find? (·.address == address x) <;> rfl

private theorem post {s : State} {dst : Object} {a : Address}
    (known : schema? s dst.oid = some dst)
    (present : ∃ l, s.locations.find? (·.address == a) = some l)
    (aligned : Aligned s) (ordinaryRow : a.catalog ≠ "pg_namespace")
    (valid : legal s = true) (ok : admissible s.catalog a dst = true) :
    legal (successor s (relocate s dst.oid [a])) = true := by
  rw [update_eq known a present aligned]
  simp only [legal,Bool.and_eq_true] at valid ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨methods,cat⟩,locs⟩,rows⟩,deps⟩,contained⟩,exts⟩,ext⟩,convs⟩,conv⟩ := valid
  have owns := CatalogObjectContract.legal_owners cat
  have addresses : (Location.address ∘ fun l : Location =>
      if [a].contains l.address then {l with schemaOid := dst.oid} else l) = Location.address := by
    funext l
    simp only [Function.comp_apply]
    split <;> rfl
  have stable : ∀ x : Object, x.catalog = "pg_namespace" → shifted a dst x = x.schema := by
    intro x h
    have no : address x ≠ a := fun eq => ordinaryRow ((congrArg SecurityLabelContract.Address.catalog eq).symm.trans h)
    cases e : x.schema <;> simp [shifted,e,address_eq,no]
  have newCat := CatalogObjectContract.legal_relabel cat _ (ObjectOwnerContract.legal_relabel owns _ stable ok)
  simp only [CatalogObjectContract.relabel_id]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨methods,newCat⟩,?_⟩,?_⟩,?_⟩,?_⟩,exts⟩,ext⟩,convs⟩,conv⟩
  · rw [relocate,List.map_map,addresses]
    exact locs
  · simp only [relocate,List.all_map,List.all_eq_true] at rows ⊢
    intro l member
    have prior := rows l member
    simp only [Function.comp_apply,schema?,CatalogObjectContract.relabel_id]
    split
    · simp only [Bool.and_eq_true] at prior ⊢
      exact ⟨prior.1,by rw [show RenameContract.object? s.catalog.inventory "pg_namespace" dst.oid = some dst from known];rfl⟩
    · exact prior
  · rw [relocate,List.map_map,addresses]
    exact deps
  · simp only [relocate,List.all_eq_true,List.contains_iff_mem] at contained ⊢
    intro l mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map_of_mem (contained x hx)

/-- A source schema need not have an owner row in the input. In particular
public can be on the effective path with its physical OID unreported. -/
def sourceScope (s : State) (name : Name) : Bool :=
  match s.catalog.inventory.owners.objects.find? (fun x => x.catalog == "pg_namespace" && x.name == name) with
  | none => name == "public" && !s.catalog.closedNames.contains ("pg_namespace",name)
  | some row => ordinary row

structure Binding (source : String) (cmd : SchemaMove) where
  only : Bool
  catalog : CatalogObjectContract.State
  supplied : moveInput? source = some (only,catalog)
  consistent : CatalogObjectContract.legal catalog = true
  action : actionError cmd = none
  usable : supported only catalog = true
  closed : closedMethod catalog cmd.target = true
  b : CatalogObjectContract.Bound
  o : Object
  dst : Object
  resolved : resolve (facts catalog) cmd.target = .ok b
  allowed : destination (facts catalog) cmd = .ok dst
  located : addressed (facts catalog) b = .ok o
  sameAddress : b.address = address o
  nonNamespace : b.address.catalog ≠ "pg_namespace"
  target : ordinary dst = true
  observed : o.schema.any (sourceScope (facts catalog)) = true

/-- The full state can include additional unregistered schema rows.
It agrees on name resolution, keys and the candidate overloads in the
destination. Physical locations and dependencies are deliberately absent. -/
structure Binding.Agrees (r : Binding source cmd) (s : State) : Prop where
  sourceRow : resolve s cmd.target = resolve (facts r.catalog) cmd.target
  access : destination s cmd = destination (facts r.catalog) cmd
  row : addressed s r.b = addressed (facts r.catalog) r.b
  closed : s.catalog.closedNames = r.catalog.closedNames
  others : peers s r.o r.dst = peers (facts r.catalog) r.o r.dst
  keys : registered s.catalog.inventory.owners = registered r.catalog.inventory.owners

theorem Binding.agrees (r : Binding source cmd) (s : State)
    (same : focus r.only cmd.target s = focus r.only cmd.target (facts r.catalog)) :
    r.Agrees s := by
  have owners : s.catalog.inventory.owners = r.catalog.inventory.owners :=
    congrArg (fun x => x.catalog.inventory.owners) same
  refine ⟨?_,?_,?_,congrArg (fun x => x.catalog.closedNames) same,?_,by rw [owners]⟩
  · exact Partial.resolve_same same r.usable (by rw [r.resolved]; simp)
  · rw [← destination_focus (only := r.only) s, ← destination_focus (only := r.only) (facts r.catalog),same]
  · rw [← addressed_focus (only := r.only) (t := cmd.target) s,
        ← addressed_focus (only := r.only) (t := cmd.target) (facts r.catalog),same]
  · unfold peers
    rw [owners]
    rfl

structure Physical (r : Binding source cmd) (s : State) (old : Object) : Prop where
  source : Located s r.o old
  sameName : r.o.schema = some old.name
  physical : schema? s old.oid = some old
  current : ordinary old = true
  target : schema? s r.dst.oid = some r.dst
  identity : old.name = r.dst.name ↔ old.oid = r.dst.oid

theorem Binding.plan_eq (r : Binding source cmd) (reg : r.Agrees s) (physical : Physical r s old)
    (done : primary (facts r.catalog) r.o r.dst r.b.authorized = result)
    (settled : result ≠ .error .outside) : plan s cmd r.b = primaryResult r.o r.dst result := by
  have collision : collisions s r.o r.dst = collisions (facts r.catalog) r.o r.dst := by
    unfold collisions
    rw [reg.closed,reg.others]
    rfl
  apply primary_plan (reg.row.trans r.located) (reg.access.trans r.allowed) physical.source
    physical.sameName physical.identity
    (scope_ordinary physical.physical physical.target physical.current r.target) _ settled
  rw [← done]
  simp only [primary,collision]

inductive Checked (source : String) (cmd : SchemaMove) where
  | refused (r : Binding source cmd) (code : String)
      (proof : primary (facts r.catalog) r.o r.dst r.b.authorized = .error (.sql code))
  | changed (r : Binding source cmd)
      (proof : primary (facts r.catalog) r.o r.dst r.b.authorized = .ok ())
      (keys : admissible r.catalog r.b.address r.dst = true)

theorem excludes (r : Binding source cmd) (reg : r.Agrees s) (physical : Physical r s old)
    (proof : primary (facts r.catalog) r.o r.dst r.b.authorized = .error (.sql code)) :
    ¬ Nonempty (Certificate (some s) cmd) :=
  noMove (e := .sql code) (reg.sourceRow.trans r.resolved) (r.plan_eq reg physical proof (by simp))

theorem certificate (r : Binding source cmd) (reg : r.Agrees s) (physical : Physical r s old)
    (proof : primary (facts r.catalog) r.o r.dst r.b.authorized = .ok ())
    (keys : admissible r.catalog r.b.address r.dst = true)
    (valid : legal s = true) (aligned : Aligned s) :
    ∃ c : Certificate (some s) cmd, c.target = r.b ∧ c.destination = r.dst.oid ∧
      c.moved = [r.b.address] ∧ c.after = relocate s r.dst.oid [r.b.address] := by
  have ok := r.plan_eq reg physical proof (by simp)
  simp only [primaryResult,← r.sameAddress] at ok
  have present := physical.source.present
  rw [← r.sameAddress] at present
  have after := post physical.target present aligned r.nonNamespace valid (by unfold admissible; rw [reg.keys]; exact keys)
  exact ⟨⟨s,r.action,rfl,valid,r.b,reg.sourceRow.trans r.resolved,r.dst.oid,[r.b.address],ok,
    relocate s r.dst.oid [r.b.address],rfl,after⟩,rfl,rfl,rfl,rfl⟩

private def observed? (e : Result α) : Option {x : α // e = .ok x} :=
  match e with
  | .ok x => some ⟨x,rfl⟩
  | _ => none

def inspect? (source : String) (cmd : SchemaMove) : Option (Checked source cmd) := do
  let ⟨(only,c),input⟩ ← (moveInput? source).attach
  if valid : CatalogObjectContract.legal c then
    if action : actionError cmd = none then
      if use : supported only c then
        if closed : closedMethod c cmd.target then
          let ⟨b,h⟩ ← observed? (resolve (facts c) cmd.target)
          let ⟨dst,t⟩ ← observed? (destination (facts c) cmd)
          let ⟨o,row⟩ ← observed? (addressed (facts c) b)
          guard (o.oid ≥ 16384)
          if same : b.address = address o then
            if nonNamespace : b.address.catalog ≠ "pg_namespace" then
              if dstOk : ordinary dst then
                if srcOk : o.schema.any (sourceScope (facts c)) then
                  let r : Binding source cmd :=
                    ⟨only,c,input,valid,action,use,closed,b,o,dst,h,t,row,same,nonNamespace,dstOk,srcOk⟩
                  match result : primary (facts c) o dst b.authorized with
                  | .error (.sql code) => return .refused r code result
                  | .ok () =>
                    if keys : admissible c b.address dst then return .changed r result keys
                    none
                  | _ => none
  none

/-- The older ALTER inventory explicitly admits input-only routines.
Only in that profile can positional argument types replace modes. -/
def inputOnly? (cmd : SchemaMove) : Option AlterObject := do
  let .catalog (.routine kind path (some (first :: rest)) none) := cmd.target | none
  guard ((first :: rest).all fun arg => arg.mode == .input || arg.mode == .unspecified)
  let k ← match kind with
    | .procedure => some DroppedRoutineKind.procedure
    | .routine => some DroppedRoutineKind.routine
    | _ => none
  let (sc,n) ← match path with
    | [n] => some (none,n)
    | [ns,n] => some (some ns,n)
    | _ => none
  return ⟨.routine k ⟨sc,n,some ((first :: rest).map (·.type))⟩,.setSchema cmd.destination⟩

def conditions := Partial.conditions ++ [
  "The registered keys cover destination collisions and all compatible collations. Physical namespace rows agree with the observed names and OIDs.",
  "The source and destination are ordinary permanent schemas. Apply the change to the identified row and its normal namespace dependency if present."]

end SQLean.SchemaMoveContract.Relocation
