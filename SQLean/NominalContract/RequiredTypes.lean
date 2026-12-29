import SQLean.SelectContract.ScopedInputs

/-! Necessary type lookups during SELECT analysis. Binding a written
array type also requires its element type. A CTE can introduce a range
name but cannot install a new pg_type entry. -/
namespace SQLean.NominalContract.RequiredTypes
open Advanced SelectContract.Dependencies SelectContract.ScopedInputs

abbrev Inventory := Identity → Prop

def path (s : Snapshot) (ns : Option Name) : List Name :=
  (ns.map List.singleton).getD s.searchPath

/-- This necessary condition permits any choice of matching type.
It makes no promise about the first match or whether coercion works. -/
def Resolved (types : Inventory) (s : Snapshot) (t : DataType) : Prop :=
  ∀ ns n, t.name.scalarBase = .named ns n → ∃ k ∈ path s ns, types ⟨k,n⟩

/-- Further expression operands that undergo parse analysis, including
the alternatives of CASE and overloaded operators on extension types.
The lookup does not depend on the eventual choice of operator. -/
def operands : Advanced.Expr → List Advanced.Expr
  | .concat l r | .overlap l r | .containment l r _ | .regex l r .. | .pattern l r _
  | .jsonAccess _ l r | .jsonExistence _ l r | .quantifiedComparison _ _ l r
  | .distinctFrom l r _ | .nullIf l r | .filteredAggregate l r => [l,r]
  | .pgScalar (.operatorCall ..) es | .pgScalar (.quantifiedOperator ..) es
  | .pgScalar (.jsonTest ..) es | .pgScalar (.booleanTest ..) es | .pgScalar (.document _) es
  | .pgScalar (.escapedLike ..) es | .pgScalar (.similar ..) es | .pgScalar (.symmetricBetween _) es
  | .coalesce es | .greatest es | .least es | .substring _ es => es
  | .collate e _ | .extract _ e | .fieldSelect e _ | .subscript e _
  | .inQuery e _ | .quantifiedQuery _ _ e _ => [e]
  | .caseExpr test arms fallback =>
    test.toList ++ arms.flatMap (fun p => [p.1,p.2]) ++ fallback.toList
  | .between e l r _ => [e,l,r]
  | _ => []

inductive Edge : List Name → Fragment → List Name → Fragment → Prop where
  | through (step : Step scope parent inner part) : Edge scope parent inner part
  | operand (member : arg ∈ operands e) : Edge scope (.term e) scope (.term arg)

inductive Analyzed (types : Inventory) (s : Snapshot) : List Name → Fragment → Prop where
  | intro (target : ∀ e t, part = .term (.cast e t) → Resolved types s t)
      (children : ∀ inner child, Edge scope part inner child → Analyzed types s inner child) :
      Analyzed types s scope part

/-- A witness only follows operands that must be analyzed. The operand
of an unreachable runtime expression can still have a type obligation. -/
inductive Required (ns : Option Name) (n : Name) : List Name → Fragment → Prop where
  | cast (spelling : t.name.scalarBase = .named ns n) :
      Required ns n scope (.term (.cast e t))
  | via (edge : Edge scope root inner child) (needed : Required ns n inner child) :
      Required ns n scope root

theorem necessary (need : Required ns n scope root) (ok : Analyzed types s scope root) :
    ∃ k ∈ path s ns, types ⟨k,n⟩ := by
  induction need with
  | cast spelling =>
    cases ok with
    | intro target => exact target _ _ rfl _ _ spelling
  | via edge _ ih =>
    cases ok with
    | intro _ children => exact ih (children _ _ edge)

/-- The stock names, table row types and explicit type identities give
an upper bound. Conservatively allow a row type in every namespace. -/
def Covers (types : Inventory) (s : Snapshot) (stock : List Name) (tables : Catalog) : Prop :=
  ∀ id, types id → id.schema ∈ s.closedNamespaces →
    id.name ∈ stock ∨ id ∈ s.enums.map EnumType.id ∨ id ∈ s.otherTypes ∨
    id ∈ s.relations ∨ id.name ∈ tables.map (·.name)

private theorem equal (a b : Identity) : (a == b) = true ↔ a = b := by
  cases a; cases b
  change (_ == _ && _ == _) = true ↔ _
  simp

local instance : LawfulBEq Identity where
  eq_of_beq := (equal _ _).mp
  rfl := (equal _ _).mpr rfl

def Free (s : Snapshot) (k n : Name) : Prop :=
  let key : Identity := ⟨k,n⟩
  k ∈ s.closedNamespaces ∧ key ∉ s.enums.map EnumType.id ∧ key ∉ s.otherTypes ∧ key ∉ s.relations

instance (s k n) : Decidable (Free s k n) := by
  unfold Free
  dsimp only
  infer_instance

def Absent (s : Snapshot) (stock : List Name) (tables : Catalog) (ns : Option Name) (n : Name) :=
  n ∉ stock ∧ n ∉ tables.map (·.name) ∧
  (path s ns).all (fun k => decide (Free s k n)) = true

instance (s stock tables ns n) : Decidable (Absent s stock tables ns n) := by
  unfold Absent
  infer_instance

theorem excludes (need : Required ns n scope root) (absent : Absent s stock tables ns n)
    (complete : Covers types s stock tables) : ¬ Analyzed types s scope root := by
  intro ok
  obtain ⟨k,mem,found⟩ := necessary need ok
  have missing := List.all_eq_true.mp absent.2.2 k mem
  obtain ⟨closed,enum,other,rel⟩ := of_decide_eq_true missing
  rcases complete ⟨k,n⟩ found closed with h | h | h | h | h
  · exact absent.1 h
  · exact enum h
  · exact other h
  · exact rel h
  · exact absent.2.1 h


/-- The existing nominal projection judgment is stronger than this
necessary condition. Only the built-in regclass and declared enums
can supply successful lookups in that judgment. -/
private def nominal (s : Snapshot) : Inventory :=
  fun id => id.name = "regclass" ∨ id ∈ s.enums.map EnumType.id

private theorem baseFound (ok : lookupBase s ns n = some t) :
    ∃ k ∈ path s ns, nominal s ⟨k,n⟩ := by
  unfold lookupBase at ok
  obtain ⟨k,mem,hit⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨k,List.mem_of_find?_eq_some mem,?_⟩
  split at hit
  · rename_i h
    exact Or.inl (eq_of_beq (by simp only [Bool.and_eq_true] at h; exact h.2))
  · obtain ⟨e,found,_⟩ := Option.map_eq_some_iff.mp hit
    have matchId := List.find?_some found
    exact Or.inr (List.mem_map.mpr ⟨e,List.mem_of_find?_eq_some found,eq_of_beq matchId⟩)

private theorem namedFound (ok : resolveName s name = some result)
    (written : name.scalarBase = .named ns n) : ∃ k ∈ path s ns, nominal s ⟨k,n⟩ := by
  induction name using resolveName.induct generalizing result with
  | case1 =>
    simp only [Advanced.TypeName.scalarBase,Advanced.TypeName.named.injEq] at written
    obtain ⟨rfl,rfl⟩ := written
    rw [resolveName] at ok
    obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp ok
    exact baseFound h
  | case2 elem ih | case3 elem _ _ ih =>
    rw [resolveName] at ok
    obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp ok
    exact ih h written
  | case4 t _ _ _ => cases t <;> simp_all [resolveName]

private theorem atom (ok : AtomValid s ps t e nullable) :
    Analyzed (nominal s) s scope (.term e) := by
  cases ok <;> refine .intro (by intro x y h; cases h) ?_ <;>
    intro inner child edge <;> cases edge with
    | operand h => simp [operands] at h
    | through h => cases h with | ordinary e => cases e

private theorem input (ok : InputValid s ps t e nullable) :
    Analyzed (nominal s) s scope (.term e) := by
  cases ok with
  | atom h => exact atom h
  | array elements =>
    refine .intro (by intro x y h; cases h) ?_
    intro inner child edge
    cases edge with
    | operand h => simp [operands] at h
    | through h =>
      cases h with | ordinary r =>
        cases r with | array mem =>
          obtain ⟨_,valid⟩ := elements _ mem
          exact atom valid

private theorem item (items : ItemsValid s ps xs output)
    (member : Advanced.SelectItem.expression e a ∈ xs) :
    Analyzed (nominal s) s scope (.term e) := by
  induction items with
  | nil => cases member
  | cons resolved ok _ ih =>
    cases member with
    | tail _ h => exact ih h
    | head =>
      refine .intro ?_ ?_
      · intro e t shape ns n written
        cases shape
        unfold resolve at resolved
        split at resolved
        · exact namedFound resolved written
        · contradiction
      · intro inner child edge
        cases edge with
        | operand h => simp [operands] at h
        | through h =>
          cases h with | ordinary r => cases r; exact input ok

private theorem projection (cert : NominalContract.Certificate s ps q) :
    Analyzed (nominal s) s [] (.query q) := by
  obtain ⟨items,shape,_,valid⟩ := cert.valid
  unfold projection? at shape
  split at shape <;> try contradiction
  cases shape
  refine .intro (by intro x y h; cases h) ?_
  intro inner child edge
  cases edge with | through h =>
    cases h with
    | body present => exact (present rfl).elim
    | definition mem => cases mem
    | ordinary r =>
      cases r
      refine .intro (by intro x y h; cases h) ?_
      intro scope part step
      cases step with | through h =>
        cases h with | ordinary r =>
          cases r with
          | project mem => exact item valid mem
          | _ => contradiction

theorem noCertificate (need : Required ns n [] (.query q)) (absent : Absent s stock tables ns n)
    (system : "regclass" ∈ stock) (cert : NominalContract.Certificate s ps q) : False := by
  apply excludes need absent (types := nominal s) _ (projection cert)
  intro id registered _
  rcases registered with h | h
  · exact Or.inl (h ▸ system)
  · exact Or.inr (.inl h)

end SQLean.NominalContract.RequiredTypes
