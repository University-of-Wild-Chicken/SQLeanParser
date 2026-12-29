import SQLean.TypeDefinitionContract.Json
import SQLean.IndexContract.Lookup

/-! Standalone composites whose stock fields are determined before the
application supplies the creation namespace and the effective privileges. -/
namespace SQLean.TypeDefinitionContract.CompositeCreation
open Advanced
open Lean (Json toJson)

structure Slot where
  field : Attribute
  element : Option Name

def Slot.allowed (s : State) (slot : Slot) : Bool :=
  s.builtinUsage.contains slot.field.type.name && slot.element.all s.builtinUsage.contains

def requiredUsage (slots : List Slot) : List Name :=
  (slots.flatMap fun x => x.element.toList ++ [x.field.type.name]).eraseDups

/-- The distinct list supplied to clients omits no usage prerequisite. -/
theorem usage_iff (slots : List Slot) (s : State) :
    (requiredUsage slots).all s.builtinUsage.contains = true ↔ slots.all (Slot.allowed s) = true := by
  simp only [requiredUsage,List.all_eq_true,List.mem_eraseDups,List.mem_flatMap,List.mem_append,
    Option.mem_toList,List.mem_singleton,Slot.allowed,Bool.and_eq_true,Option.all_eq_true]
  constructor
  · intro h x hx
    exact ⟨h _ ⟨x,hx,.inr rfl⟩,fun _ e => h _ ⟨x,hx,.inl e⟩⟩
  · rintro h n ⟨x,hx,e | rfl⟩
    · exact (h x hx).2 n e
    · exact (h x hx).1

/-- Keep the source order, including empty declarations. The array element
is a distinct usage requirement even though only the array occupies a slot. -/
inductive Projected : List (Name × DataType) → List Slot → Prop where
  | nil : Projected [] []
  | cons (exact : DDLContract.exactName n = true)
      (typed : attributeDescriptor t = some (ty,element))
      (rest : Projected fs slots) :
      Projected ((n,t) :: fs) (⟨⟨n,ty⟩,element⟩ :: slots)

def project : (fs : List (Name × DataType)) → Option {slots // Projected fs slots}
  | [] => some ⟨[],.nil⟩
  | (n,t) :: fs => do
    if exact : DDLContract.exactName n then
      match typed : attributeDescriptor t with
      | some _ =>
        let ⟨_,tail⟩ ← project fs
        return ⟨_,.cons exact typed tail⟩
      | none => none
    else none

/-- At every completion the projected field list is exact. No choice of
permissions can change the type, collation or physical order of a slot. -/
theorem Projected.eval (h : Projected fs slots) (s : State) :
    fs.mapM (buildAttribute s) =
      if slots.all (Slot.allowed s) then some (slots.map Slot.field) else none := by
  induction h with
  | nil => simp
  | @cons n t ty element fs slots exact typed _ ih =>
    rw [List.mapM_cons,ih]
    cases used : s.builtinUsage.contains ty.name <;>
      cases el : element.all s.builtinUsage.contains <;>
        cases rest : slots.all (Slot.allowed s) <;>
          simp only [buildAttribute,typed,Option.bind_eq_bind,Option.bind_some,used,exact,el,
            List.all_cons,Slot.allowed,rest] <;> rfl

def locationOK (cmd : TypeDefinition) : Bool :=
  DDLContract.exactName cmd.name && DDLContract.exactName ("_" ++ cmd.name) &&
    cmd.schema.all fun ns => DDLContract.exactName ns && !ns.startsWith "pg_" && ns != "information_schema"

structure Plan (cmd : TypeDefinition) where
  location : locationOK cmd = true
  fields : List (Name × DataType)
  creation : cmd.action = .createComposite fields
  slots : List Slot
  projection : Projected fields slots
  unique : ((slots.map Slot.field).map (·.name)).Nodup
  capacity : (slots.map Slot.field).length ≤ 1600

def inspect? (cmd : TypeDefinition) : Option (Plan cmd) := do
  if location : locationOK cmd then
    match creation : cmd.action with
    | .createComposite fs =>
      let ⟨slots,projection⟩ ← project fs
      if unique : ((slots.map Slot.field).map (·.name)).Nodup then
        if size : (slots.map Slot.field).length ≤ 1600 then
          return ⟨location,fs,creation,slots,projection,unique,size⟩
      none
    | _ => none
  else none

def install (s : State) (id : Id) (slots : List Slot) : State :=
  {s with
    otherTypes := s.otherTypes ++ [arrayId id]
    composites := s.composites ++ [⟨id,s.actor,(slots.map Slot.field).map some,true⟩]}

/-- The fresh-name requirement includes the relation, type and array
inventories. An occupied array name can force a different generated name
in PostgreSQL, which lies outside the fresh branch. -/
def Effect (cmd : TypeDefinition) (slots : List Slot) (s after : State) : Prop :=
  ∃ id, target s cmd.schema cmd.name = some id ∧ fresh s id true = true ∧
    (requiredUsage slots).all s.builtinUsage.contains = true ∧ after = install s id slots

theorem Plan.transition_iff {cmd : TypeDefinition} (p : Plan cmd) :
    Transition s cmd after ↔ Effect cmd p.slots s after := by
  have projection := p.projection.eval s
  change Transition s ⟨cmd.schema,cmd.name,cmd.action⟩ after ↔ _
  rw [p.creation]
  constructor
  · intro step
    cases step with
    | composite addr space fields _ _ =>
      rw [projection] at fields
      split at fields
      · rename_i allowed
        cases fields
        exact ⟨_,addr,space,(usage_iff _ _).mpr allowed,rfl⟩
      · contradiction
  · rintro ⟨id,addr,space,used,rfl⟩
    rw [ite_eq_left ((usage_iff _ _).mp used)] at projection
    exact .composite addr space projection p.unique p.capacity

structure Checked (source : String) (cmd : TypeDefinition) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  plan : Plan cmd

def check? (source : String) (cmd : TypeDefinition) : Option (Checked source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] => return ⟨compact,empty,← inspect? cmd⟩
    | _ => none
  else none

def conditions := [
  "PostgreSQL 16.15 standalone composite in a writable session. Resolve the creation schema and require CREATE. The current user owns the new type.",
  "Supply a complete type and relation inventory with vacant names for the composite and its implicit array. Both the input and resulting inventory must be legal.",
  "Use stock pg_catalog type bindings without shadowing, with USAGE on each listed type and array element. Default privileges, hooks, locks and concurrent DDL are external."]

def Checked.json {source cmd} (c : Checked source cmd) (base : Json) : Json :=
  let slots := c.plan.slots
  let effect := Json.mkObj [
    ("kind",toJson "createComposite"),("owner",toJson "current-user"),
    ("slots",toJson (slots.map Slot.field)),("independent",toJson true),
    ("arrayName",toJson ("_" ++ cmd.name)),("builtinUsage",toJson (requiredUsage slots))]
  let fields := [
    ("status",toJson "valid"),("resolution",toJson "conditional-creation"),
    ("effect",effect),("conditions",toJson conditions)]
  fields.foldl (fun j p => j.setObjVal! p.1 p.2) base

end SQLean.TypeDefinitionContract.CompositeCreation
