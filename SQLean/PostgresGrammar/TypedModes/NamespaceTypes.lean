import SQLean.PostgresGrammar.TypedModes.BoundTypes
import SQLean.TableNamespace

/-! The CREATE TABLE namespace registration supplies names but no OIDs.
In a searched namespace its absence evidence applies equally to domains,
enums, row types and arrays. A present name still needs its type identity. -/
namespace SQLean.PostgresGrammar.TypedModes.NamespaceTypes
open Advanced NominalContract
abbrev Plan := TypeRequirements.Plan
deriving instance ReflBEq, LawfulBEq for NominalContract.Identity

def absent (s : TableNamespace.State) (n ns : Name) : Bool :=
  s.searchPath.contains ns && !s.types.contains (ns,n) && !s.relations.contains (ns,n) &&
    !(ns == "pg_catalog" && InitialCatalog.catalogNames.contains n) &&
    !(ns == "information_schema" && InitialCatalog.informationSchemaNames.contains n)

/-- A completion can add details about every registered object. It
must preserve the order of namespaces and cover the same names. -/
structure Extends (s : TableNamespace.State) (c : Snapshot) : Prop where
  path : c.searchPath = s.searchPath
  closed : ∀ ns ∈ s.searchPath, ns ∈ c.closedNamespaces
  other : ∀ id ∈ c.otherTypes, id.schema ∈ s.searchPath → (id.schema,id.name) ∈ s.types
  relation : ∀ id ∈ c.relations, id.schema ∈ s.searchPath → (id.schema,id.name) ∈ s.relations
  enumeration : ∀ e ∈ c.enums, e.id.schema ∈ s.searchPath → (e.id.schema,e.id.name) ∈ s.types

theorem Extends.absent (h : Extends s c) (vacant : absent s n ns = true) :
    BoundTypes.absent c n ns = true := by
  simp only [NamespaceTypes.absent,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem] at vacant
  obtain ⟨⟨⟨⟨visible,noType⟩,noRelation⟩,stock⟩,info⟩ := vacant
  simp at noType noRelation stock info
  have other : (⟨ns,n⟩ : Identity) ∉ c.otherTypes := fun mem => noType (h.other _ mem visible)
  have rel : (⟨ns,n⟩ : Identity) ∉ c.relations := fun mem => noRelation (h.relation _ mem visible)
  have enums : ¬ ∃ e ∈ c.enums, e.id = ⟨ns,n⟩ := by
    rintro ⟨e,mem,eq⟩
    have included := h.enumeration e mem (by rw [eq]; exact visible)
    rw [eq] at included
    exact noType included
  simp [BoundTypes.absent,h.closed _ visible]
  grind

theorem missing (h : Extends s c) (p : Plan) (clear : path.all (absent s n) = true) :
    SuppliedTypes.search c p.target n p.args path = some (.rejected "42704") := by
  induction path with
  | nil => rfl
  | cons ns rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true _ _ |>.mp clear
    have absent := h.absent head
    simp only [BoundTypes.absent,Bool.and_eq_true,Bool.not_eq_true'] at absent
    obtain ⟨⟨⟨⟨⟨closed,stock⟩,info⟩,other⟩,rel⟩,enums⟩ := absent
    simp [SuppliedTypes.search,enums,ih tail,guard]
    grind

structure Refusal (s : TableNamespace.State) (t : RoutineTargetType) where
  plan : Plan
  extracted : TypeRequirements.extract t = some plan
  schema : Option Name
  name : Name
  spelling : lookupSpelling? plan.target.base.name = some (schema,name)
  localName : plan.leading = []
  exactName : (Initial.nameOK name && schema.all Initial.nameOK) = true
  permanent : schema.all (fun ns => ns != "pg_temp" && !ns.startsWith "pg_temp_" &&
    !ns.startsWith "pg_toast_temp_") = true
  empty : ((schema.map List.singleton).getD s.searchPath).all (absent s name) = true

theorem Refusal.excludes (r : Refusal s t) (h : Extends s c) :
    SuppliedTypes.lookup c none t = some (.rejected "42704") := by
  rw [← TypeRequirements.specializes r.extracted]
  have clear := missing h r.plan r.empty
  have names := r.exactName
  have ok := r.permanent
  unfold TypeRequirements.Plan.resolve SuppliedTypes.named
  simp only [r.spelling,r.localName,h.path]
  cases sc : r.schema <;> simp [sc,guard] at names ok clear ⊢ <;> simp_all

def decide? (s : TableNamespace.State) (t : RoutineTargetType) : Option (Refusal s t) := do
  let ⟨p,hp⟩ ← (TypeRequirements.extract t).attach
  let ⟨(sc,n),sp⟩ ← (lookupSpelling? p.target.base.name).attach
  if loc : p.leading = [] then
    if names : Initial.nameOK n && sc.all Initial.nameOK then
      if ok : sc.all (fun ns => ns != "pg_temp" && !ns.startsWith "pg_temp_" &&
          !ns.startsWith "pg_toast_temp_") then
        if clear : ((sc.map List.singleton).getD s.searchPath).all (absent s n) then
          return ⟨p,hp,sc,n,sp,loc,names,ok,clear⟩
  none

end SQLean.PostgresGrammar.TypedModes.NamespaceTypes
