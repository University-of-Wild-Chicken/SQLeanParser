import SQLean.PostgresGrammar.TypedModes.TypeRequirements
import SQLean.ObjectOwnerContract.Spec

/-! A closed pg_type name in the object-ownership inventory supplies
the same lookup to the raw type parser as to an object command. Only
observed type rows can contribute a concrete OID. -/
namespace SQLean.PostgresGrammar.TypedModes.OwnerTypes
open Advanced ObjectOwnerContract
abbrev Plan := TypeRequirements.Plan

def path? (p : Plan) : Option (List Name) := do
  let (ns,n) ← lookupSpelling? p.target.base.name
  guard (Initial.nameOK n && ns.all Initial.nameOK && p.leading.all Initial.nameOK)
  guard (p.leading.isEmpty || (p.leading.length == 1 && ns.isSome))
  guard (ns.all fun sc => sc != "pg_temp" && !sc.startsWith "pg_temp_" && !sc.startsWith "pg_toast_temp_")
  return p.leading ++ ns.toList ++ [n]

inductive Outcome where
  | rejected (code : String)
  | found (row : Object) (setOf : Bool)

def wantsArray (p : Plan) := p.target.arrayKeyword || !p.target.bounds.isEmpty

/-- Generated array names need not be an underscore followed by the
base name. Match the OID link in the original namespace. -/
def array? (s : State) (base : Object) : Option Object := do
  let oid ← base.arrayOid
  s.objects.find? fun a => a.catalog == "pg_type" && a.oid == oid && a.schema == base.schema &&
    a.implicitArray && a.kind == "b" && a.oid != base.oid && a.oid < 4294967296 && Initial.nameOK a.name

def plainKind (o : Object) := ["c","d","e","r","m"].contains o.kind && !o.implicitArray

/-- This projection lacks typmodin for arbitrary base types. A shell
or a missing array row does not prove that a usable type exists. -/
def project (s : State) (p : Plan) (base : Object) : Option Outcome :=
  if !p.args.isEmpty || !p.target.base.modifiers.isEmpty then
    if plainKind base then some (.rejected "42601") else none
  else if plainKind base || (base.kind == "b" && base.implicitArray) ||
      (["b","p"].contains base.kind && base.oid < 16384) then
    if wantsArray p then
      if base.implicitArray && base.arrayOid.isNone then some (.rejected "42704")
      else (array? s base).map (fun row => .found row p.target.setOf)
    else some (.found base p.target.setOf)
  else none

inductive Resolution (s : State) (p : Plan) (path : List Name) : Outcome → Prop where
  | missing (denied : closedObject s "pg_type" true path = .error (.sql code)) :
      Resolution s p path (.rejected code)
  | bound (known : closedObject s "pg_type" true path = .ok base)
      (result : project s p base = some out) : Resolution s p path out

theorem Resolution.unique (a : Resolution s p path x) (b : Resolution s p path y) : x = y := by
  cases a <;> cases b <;> grind

/-- No valid result can use an invented array OID, even when the
array has a different name from its element. -/
theorem Resolution.array_link (proof : Resolution s p path (.found row many))
    (array : wantsArray p = true) :
    ∃ base, closedObject s "pg_type" true path = .ok base ∧
      row ∈ s.objects ∧ row.implicitArray = true ∧ row.schema = base.schema ∧
      base.arrayOid = some row.oid ∧ many = p.target.setOf := by
  cases proof with
  | bound known result =>
    rename_i base
    refine ⟨base,known,?_⟩
    simp only [project,array,↓reduceIte] at result
    split at result
    · split at result <;> simp at result
    split at result
    · split at result
      · simp at result
      · simp only [Option.map_eq_some_iff] at result
        obtain ⟨a,found,same⟩ := result
        cases same
        unfold array? at found
        cases link : base.arrayOid <;> simp [link] at found
        have detail := List.find?_some found
        simp only [Bool.and_eq_true,beq_iff_eq] at detail
        exact ⟨List.mem_of_find?_eq_some found,by grind,by grind,by grind,rfl⟩
    · contradiction

structure Checked (s : State) (t : RoutineTargetType) where
  consistent : legal s = true
  plan : Plan
  extracted : TypeRequirements.extract t = some plan
  path : List Name
  spelling : path? plan = some path
  outcome : Outcome
  proof : Resolution s plan path outcome

theorem Checked.unique (a b : Checked s t) : a.outcome = b.outcome := by
  obtain ⟨_,p,ap,x,ax,_,left⟩ := a
  obtain ⟨_,q,bp,y,byPath,_,right⟩ := b
  have equal := Option.some.inj (ap.symm.trans bp)
  subst q
  have paths := Option.some.inj (ax.symm.trans byPath)
  subst y
  exact left.unique right

def decide? (s : State) (t : RoutineTargetType) : Option (Checked s t) := do
  if h : legal s then
    let ⟨p,hp⟩ ← (TypeRequirements.extract t).attach
    let ⟨path,hs⟩ ← (path? p).attach
    match checked : closedObject s "pg_type" true path with
    | .error (.sql _) => return ⟨h,p,hp,path,hs,_,.missing checked⟩
    | .ok o =>
      let ⟨_,out⟩ ← (project s p o).attach
      return ⟨h,p,hp,path,hs,_,.bound checked out⟩
    | _ => none
  else none

end SQLean.PostgresGrammar.TypedModes.OwnerTypes
