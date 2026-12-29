import SQLean.EnumContract.Prerequisites
import SQLean.IndexContract.Lookup

/-! An enum edit records how to compute the successor once the effective
namespace and type identities are supplied. Check an existing label before
looking for a neighbor, since a guarded addition can skip that lookup. -/
namespace SQLean.EnumContract.Actions
open Advanced NominalContract
open Lean (Json toJson)

def atNeighbor (b : Bool) (n : String) : Option EnumPlacement :=
  some (if b then .before n else .after n)

private theorem insert_cons (x new n : String) (xs : List String) (b : Bool) :
    insertLabel (x :: xs) new (atNeighbor b n) =
      if x == n then some (if b then new :: x :: xs else x :: new :: xs)
      else (insertLabel xs new (atNeighbor b n)).map (x :: ·) := by
  cases b <;> rfl

/-- An insertion changes only the gap on the indicated side of the first
matching label. In particular all previously ordered pairs stay ordered. -/
theorem ordered (labels : List String) (new n : String) (before : Bool)
    (h : insertLabel labels new (atNeighbor before n) = some result) :
    ∃ left right, n ∉ left ∧ labels = left ++ n :: right ∧
      result = left ++ (if before then new :: n :: right else n :: new :: right) := by
  induction labels generalizing result with
  | nil => cases before <;> contradiction
  | cons x xs ih =>
    rw [insert_cons] at h
    split at h
    · rename_i eq
      have := eq_of_beq eq
      subst x
      exact ⟨[],xs,by simp,rfl,(Option.some.inj h).symm⟩
    · rename_i miss
      cases tail : insertLabel xs new (atNeighbor before n) with
      | none => rw [tail] at h; contradiction
      | some ys =>
        rw [tail] at h
        obtain ⟨left,right,absent,src,dst⟩ := ih tail
        refine ⟨x :: left,right,?_,?_,?_⟩
        · simp [absent,Ne.symm (mt beq_iff_eq.mpr miss)]
        · rw [src]; rfl
        · cases h
          rw [dst]; rfl

/-- The existing label occurs once in a well-formed enum. Replacing it
leaves both the prefix and suffix in their original positions. -/
theorem rename_position (left right : List String) (old new : String)
    (missingLeft : old ∉ left) (missingRight : old ∉ right) :
    (left ++ old :: right).map (fun x => if x == old then new else x) = left ++ new :: right := by
  have unchanged (xs : List String) (missing : old ∉ xs) :
      xs.map (fun x => if x == old then new else x) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ne : x ≠ old := fun eq => missing (List.mem_cons.mpr (.inl eq.symm))
      rw [List.map_cons,ih (fun h => missing (List.mem_cons.mpr (.inr h)))]
      simp [ne]
  rw [List.map_append,List.map_cons,unchanged left missingLeft,unchanged right missingRight]
  simp

private def binding (s : Snapshot) (ns : Option Name) (name : Name) : Option EnumType :=
  match lookupBase s ns name with
  | some (.enumeration e) => some e
  | _ => none

private theorem binding_iff : binding s ns name = some e ↔
    lookupBase s ns name = some (.enumeration e) := by
  unfold binding
  cases lookupBase s ns name with
  | none => simp
  | some b => cases b <;> simp

private def applyLocal (s : Snapshot) (ns : Option Name) (name : Name) :
    EnumEdit → Option Snapshot
  | .create labels => do
    let id ← destination s ns name
    if simpleCreate s id = true ∧ labels.all labelOK = true ∧ labels.Nodup then
      return created s id labels
    none
  | .add label guarded placement => do
    let e ← binding s ns name
    if label ∈ e.labels then
      if guarded then return s
      none
    else
      if labelOK label then return withLabels s e.id (← insertLabel e.labels label placement)
      none
  | .rename old new => do
    let e ← binding s ns name
    if old ∈ e.labels ∧ new ∉ e.labels ∧ labelOK new = true then
      return withLabels s e.id (e.labels.map (fun x => if x == old then new else x))
    none

private theorem local_iff (s t : Snapshot) (ns : Option Name) (name : Name) (edit : EnumEdit) :
    applyLocal s ns name edit = some t ↔ Transition s ⟨ns,name,edit,none⟩ t := by
  constructor
  · intro hit
    cases edit with
    | create labels =>
      simp only [applyLocal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
      obtain ⟨id,resolved,changed⟩ := hit
      split at changed
      · rename_i ready
        cases changed
        exact .create resolved ready.1 ready.2.1 ready.2.2
      · contradiction
    | add label guarded placement =>
      simp only [applyLocal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
      obtain ⟨e,resolved,changed⟩ := hit
      split at changed
      · rename_i present
        split at changed
        · rename_i yes
          cases changed
          exact yes ▸ Transition.already (binding_iff.mp resolved) present
        · contradiction
      · rename_i absent
        split at changed
        · rename_i valid
          simp only [Option.bind_eq_some_iff] at changed
          obtain ⟨_,inserted,changed⟩ := changed
          cases changed
          exact .add (binding_iff.mp resolved) absent valid inserted
        · contradiction
    | rename old new =>
      simp only [applyLocal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
      obtain ⟨e,resolved,changed⟩ := hit
      split at changed
      · rename_i ready
        cases changed
        exact .rename (binding_iff.mp resolved) ready.1 ready.2.1 ready.2.2
      · contradiction
  · intro step
    cases step with
    | qualified present _ _ _ => contradiction
    | create resolved space valid unique => simp [applyLocal,resolved,space,valid,unique]
    | already resolved present => simp [applyLocal,binding_iff.mpr resolved,present]
    | add resolved fresh valid inserted =>
      simp [applyLocal,binding_iff.mpr resolved,fresh,valid,inserted]
    | rename resolved present fresh valid =>
      simp [applyLocal,binding_iff.mpr resolved,present,fresh,valid]

def applyEdit (s : Snapshot) (cmd : EnumDDL) : Option Snapshot :=
  match cmd.database with
  | none => applyLocal s cmd.schema cmd.name cmd.edit
  | some db =>
    if s.database = some db ∧ cmd.schema.isSome = true then
      applyLocal s cmd.schema cmd.name cmd.edit
    else none

theorem apply_iff (s t : Snapshot) (cmd : EnumDDL) :
    applyEdit s cmd = some t ↔ Transition s cmd t := by
  rcases cmd with ⟨ns,name,edit,_ | db⟩
  · exact local_iff s t ns name edit
  · simp only [applyEdit]
    constructor
    · intro hit
      split at hit
      · rename_i same
        exact .qualified rfl same.1 same.2 ((local_iff ..).mp hit)
      · contradiction
    · intro step
      cases step with
      | qualified present same schema sub =>
        cases present
        rw [ite_eq_left ⟨same,schema⟩]
        exact (local_iff ..).mpr sub

private def bounded (cmd : EnumDDL) : Bool :=
  nameOK cmd.name && cmd.schema.all userNamespace &&
    cmd.database.all (fun db => nameOK db && cmd.schema.isSome) &&
    match cmd.edit with
    | .create _ => nameOK ("_" ++ cmd.name)
    | .rename old _ => labelOK old
    | .add label guarded placement =>
      labelOK label && (guarded || placement.all (fun
        | .before near | .after near => labelOK near))

structure Plan (source : String) (cmd : EnumDDL) where
  inspection : Inspection source cmd
  compact : IndexContract.Lookup.compact source = true
  empty : Advanced.decodeCatalogJson source = .ok []
  feasible : possibleEdit cmd.edit = true
  exact : bounded cmd = true

def plan? (i : Inspection source cmd) : Option (Plan source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : Advanced.decodeCatalogJson source with
    | .ok [] =>
      if feasible : i.possible then
        if exact : bounded cmd then
          return ⟨i,compact,empty,i.checked.trans feasible,exact⟩
      none
    | _ => none
  else none

def Plan.run (_ : Plan source cmd) (s : Snapshot) : Option Snapshot := do
  let t ← applyEdit s cmd
  if WellFormed s ∧ WellFormed t then return t
  none

/-- For every completion, the plan returns exactly the successor certified
by the concrete rules. An unknown target or unsafe namespace stays open. -/
theorem Plan.run_iff (p : Plan source cmd) :
    p.run s = some t ↔ ∃ c : Certificate (some s) cmd, c.output = t := by
  constructor
  · intro hit
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,applied,result⟩ := hit
    split at result
    · rename_i legal
      cases result
      exact ⟨⟨s,rfl,_,legal.1,legal.2,(apply_iff ..).mp applied⟩,rfl⟩
    · contradiction
  · rintro ⟨⟨_,declared,_,legal,valid,step⟩,rfl⟩
    cases declared
    simp [run,(apply_iff ..).mpr step,legal,valid]

/-- An existing guarded label needs no neighbor premise, even if the
neighbor is the label itself or absent from the catalog. -/
theorem guarded_skip (p : Plan source ⟨ns,name,.add label true placement,none⟩)
    (legal : WellFormed s) (found : lookupBase s ns name = some (.enumeration e))
    (present : label ∈ e.labels) : p.run s = some s :=
  p.run_iff.mpr ⟨⟨s,rfl,s,legal,legal,.already found present⟩,rfl⟩

def conditions := [
  "PostgreSQL 16.15 UTF8 with effective search path, complete type identities, ordered enum labels and a writable autocommit session. Any database qualifier names the current database.",
  "CREATE requires CREATE on the resolved user schema, a closed namespace and two free type names. ALTER requires a visible enum and effective ownership. Supply schema USAGE and legal input and output inventories.",
  "This conditional edit describes label order after successful commit. OIDs, sort keys, concurrent changes, hooks and locking remain external."]

private def positionJson : Option EnumPlacement → Json
  | none => Json.mkObj [("kind",toJson "append")]
  | some (.before n) => Json.mkObj [("kind",toJson "before"),("neighbor",toJson n)]
  | some (.after n) => Json.mkObj [("kind",toJson "after"),("neighbor",toJson n)]

private def effectJson (cmd : EnumDDL) : Json :=
  match cmd.edit with
  | .create labels => Json.mkObj [
      ("kind",toJson "createEnum"), ("resolve",toJson "creation-schema"),
      ("arrayName",toJson ("_" ++ cmd.name)), ("labels",toJson labels)]
  | .add label guarded placement => Json.mkObj [
      ("kind",toJson "addEnumLabel"), ("resolve",toJson "visible-enum"),
      ("label",toJson label), ("onDuplicate",toJson (if guarded then "skip" else "reject")),
      ("whenAbsent",positionJson placement)]
  | .rename old new => Json.mkObj [
      ("kind",toJson "renameEnumLabel"), ("resolve",toJson "visible-enum"),
      ("old",toJson old), ("new",toJson new), ("preservePosition",toJson true)]

def Plan.json (p : Plan source cmd) : Json :=
  let j := p.inspection.json
  let fields := [("status",toJson "valid"),("resolution",toJson "conditional-enum"),
                 ("effect",effectJson cmd),("conditions",toJson conditions)]
  fields.foldl (fun x kv => x.setObjVal! kv.1 kv.2) j

end SQLean.EnumContract.Actions
