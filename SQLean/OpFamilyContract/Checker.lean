import SQLean.OpFamilyContract.Spec
import SQLean.SelectContract.ExpressionChecker

namespace SQLean.OpFamilyContract
open Advanced SelectContract

private def outside := unsupported "opfamily.stock" "This profile requires the pinned stock integer strategies and support signatures"
private def snapshot := unsupported "opfamily.catalog" "Supply a closed inventory of names, access methods, operator family entries and dependencies"
private def denied := invalid "opfamily.privilege" "The effective user lacks the required privilege"
private def missing := invalid "opfamily.missing" "The requested operator class, family or member is absent"
private def duplicate := invalid "opfamily.duplicate" "The requested class, family, default or strategy slot already exists"
private def dependency := invalid "opfamily.dependent" "A dependency prevents this removal"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def addItems (f : Key) (i : Option Nat) (s : State) :
    (xs : List (OpFamilyItem DataType)) → Except Failure {out // Added f i s xs out}
  | [] => .ok ⟨s,.nil⟩
  | x :: xs => do
    match hp : prototype s f.method i x with
    | none => throw outside
    | some p =>
      let ⟨fresh⟩ ← need ((!haveSlot s f p.slot) = true) duplicate
      match hb : binding s f p.slot with
      | none => throw snapshot
      | some ref =>
        let ⟨out,rest⟩ ← addItems f i (addMember s f p ref) xs
        return ⟨out,.cons hp fresh hb rest⟩

private def removeItems (f : Key) (s : State) :
    (xs : List (DropFamilyItem DataType)) → Except Failure {out // Removed f s xs out}
  | [] => .ok ⟨s,.nil⟩
  | x :: xs => do
    match hd : dropSlot f.method x with
    | none => throw outside
    | some d =>
      unless haveSlot s f d do throw missing
      let ⟨loose⟩ ← need (s.members.any (fun x => x.family == f && x.slot == d && x.boundClass.isNone) = true) dependency
      let ⟨out,rest⟩ ← removeItems f (eraseMember s f d) xs
      return ⟨out,.cons hd loose rest⟩

private def address (s : State) (r : OpMemberRef) (m : Name) :
    Except Failure {k // destination s m r = some k ∧ createAllowed s k = true} := do
  match h : destination s m r with
  | none => throw missing
  | some k =>
    unless s.schemas.contains k.schema do throw missing
    unless s.superuser && s.createSchemas.contains k.schema do throw denied
    let ⟨allowed⟩ ← need (createAllowed s k = true) outside
    return ⟨k,h,allowed⟩

private def closed (s : State) (r : OpMemberRef) : Except Failure Unit := do
  unless s.closedNames.contains r.name do throw snapshot
  if r.schema.any (fun ns => s.schemas.contains ns && !s.usableSchemas.contains ns) then throw denied

private def editable (s : State) (f : Key) : Except Failure Unit := do
  unless s.families.any (fun x => x.key == f && !x.protectedObject) do throw outside

private def classFamily (s : State) (k : Key) :
    (ref : Option OpMemberRef) → Except Failure (Σ f, {mid // ClassFamily s k ref f mid})
  | none => do
    if h : (familyKeys s).contains k then
      editable s k
      return ⟨k,s,.existing h⟩
    else return ⟨k,addFamily s k,.implicitFamily (by simpa using h)⟩
  | some r => do
    closed s r
    match found : existingFamily s k.method r with
    | none => throw missing
    | some f => editable s f; return ⟨f,s,.named found⟩

private def step (s : State) : (cmd : Cmd) → Except Failure {out // Transition s cmd out}
  | ⟨r,m,.createFamily⟩ => do
    let ⟨k,addr,can⟩ ← address s r m
    let ⟨fresh⟩ ← need ((!(familyKeys s).contains k) = true) duplicate
    return ⟨_,.createFamily addr can fresh⟩
  | ⟨r,m,.createClass d ty ref xs⟩ => do
    let ⟨k,addr,can⟩ ← address s r m
    let ⟨fresh⟩ ← need ((!(classKeys s).contains k) = true) duplicate
    match ht : integerOid ty with
    | none => throw outside
    | some i =>
      let ⟨valid⟩ ← need ((!d || !s.defaults.contains (m,i)) = true) duplicate
      let ⟨f,mid,fam⟩ ← classFamily s k ref
      let ⟨nonempty⟩ ← need (xs ≠ []) outside
      let ⟨out,members⟩ ← addItems f (some i) (addClass mid k f i d) xs
      let ⟨complete⟩ ← need (classComplete out f i = true) outside
      return ⟨out,.createClass addr can fresh ht valid fam nonempty members complete⟩
  | ⟨r,m,.add xs⟩ => do
    let ⟨admin⟩ ← need (s.superuser = true) denied
    match found : existingFamily s m r with
    | none => throw missing
    | some f =>
      editable s f
      let ⟨out,h⟩ ← addItems f none s xs
      return ⟨out,.add admin found h⟩
  | ⟨r,m,.remove xs⟩ => do
    let ⟨admin⟩ ← need (s.superuser = true) denied
    match found : existingFamily s m r with
    | none => throw missing
    | some f =>
      editable s f
      let ⟨out,h⟩ ← removeItems f s xs
      return ⟨out,.remove admin found h⟩
  | ⟨r,m,.drop cls guarded cascade⟩ => do
    let ⟨coverage⟩ ← need (s.closedNames.contains r.name = true) snapshot
    let ⟨method⟩ ← need (s.methods.contains m = true) outside
    match found : resolveKey s m r (if cls then classKeys s else familyKeys s) with
    | none =>
      let ⟨g⟩ ← need (guarded = true) missing
      return ⟨s,g ▸ Transition.absent coverage method found⟩
    | some k =>
      match hcls : cls with
      | true =>
        match hc : s.classes.find? (·.key == k) with
        | none => throw snapshot
        | some c =>
          let ⟨owned⟩ ← need (dropOwned s k c.owner = true) denied
          if c.protectedObject then throw outside
          let ⟨clear⟩ ← need ((!c.protectedObject && !c.normalDependents) = true) (if cascade then outside else dependency)
          return ⟨_,hcls ▸ Transition.dropClass (by simpa [existingClass,hcls] using found) hc owned clear⟩
      | false =>
        match hf : s.families.find? (·.key == k) with
        | none => throw snapshot
        | some f =>
          let ⟨owned⟩ ← need (dropOwned s k f.owner = true) denied
          if f.protectedObject || s.classes.any (fun c => c.family == k && c.protectedObject) then throw outside
          let ⟨clear⟩ ← need (canDropFamily s f = true) (if cascade then outside else dependency)
          return ⟨_,hcls ▸ Transition.dropFamily (by simpa [existingFamily,hcls] using found) hf owned clear⟩

def check (input : Option State) (cmd : Cmd) (fuel : Nat := 1024) : Except Failure (Certificate input cmd) := do
  if fuel == 0 then throw exhausted
  match h : input with
  | none => throw snapshot
  | some s =>
    let ⟨valid⟩ ← need (legal s = true) snapshot
    closed s cmd.object
    unless supportedMethod cmd.method && s.methods.contains cmd.method do throw outside
    let ⟨out,ht⟩ ← step s cmd
    let ⟨validOut⟩ ← need (legal out = true) snapshot
    return ⟨s,h,valid,out,ht,validOut⟩

end SQLean.OpFamilyContract
