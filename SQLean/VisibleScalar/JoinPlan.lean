import SQLean.VisibleScalar.Composition

/-! Resolve each joined expression at the point where PostgreSQL exposes
its inputs. A qualified name may refer to a leaf hidden from unqualified
lookup. At the top of ON each child has its own columns namespace. -/
namespace SQLean.VisibleScalar.Join
open Advanced SelectContract Composition

open SystemAttributeContract (exposed)

structure Task where
  readFrom : Advanced.From
  bare : Option (List Name)
  slot : Slot
  duplicates : List Name := []

structure Source where
  relation : Advanced.From
  conditions : List Task
  missingKey : Option Name := none
  duplicates : List Name := []

/-- When a column is missing PostgreSQL searches the non-join range
table entries for a hint. A repeated exact name within one entry can
raise ambiguity during this search. Equal names in different entries
do not cause that error. The alias list replaces only a prefix. -/
def duplicateLabels (items : List Advanced.SelectItem) (aliases : List Name) : List Name :=
  let labels := aliases ++ (items.drop aliases.length).filterMap fun
    | .expression e label => some (outputName e label)
    | _ => none
  if labels.Nodup then [] else labels.eraseDups.filter fun n => labels.count n > 1

def diagnostic (duplicates : List Name) (arg : E) (code : String) : String :=
  match arg with
  | .column _ key _ =>
    if code == "42703" && duplicates.contains key then "42702" else code
  | _ => code

theorem diagnostic_preserves {code : String} (other : code ≠ "42703") :
    diagnostic duplicates arg code = code := by
  cases arg <;> simp [diagnostic, other]

theorem diagnostic_ambiguous {duplicates : List Name} (repeated : key ∈ duplicates) :
    diagnostic duplicates (.column q key ns) "42703" = "42702" := by
  simp [diagnostic, repeated]

/-- A typed TRUE predicate preserves the output descriptor of a join.
The independent tasks retain the original ON conditions and check their
types in the two input scopes, before this join adds nullable rows.
A missing USING key fails at its own join before later clauses. -/
def source? : Nat → Advanced.From → Option Source
  | 0,_ => none
  | fuel+1,src => do
    match src with
    | .table n a [] ns =>
      guard (TableNamespace.idOK n && a.all TableNamespace.idOK && ns.all TableNamespace.idOK)
      return ⟨src,[],none,[]⟩
    | .derived q alias columns false =>
      -- An independent literal subquery contributes ordinary output
      -- columns, even when an output happens to be named ctid or xmin.
      let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
      guard (TableNamespace.idOK alias && columns.all TableNamespace.idOK &&
        !items.isEmpty && items.all fun
          | .expression (.literal _) a | .expression (.decimal _) a | .expression .null a =>
            a.all TableNamespace.idOK
          | _ => false)
      return ⟨src,[],none,duplicateLabels items columns⟩
    | .join kind l r condition =>
      let lhs ← source? fuel l
      let rhs ← source? fuel r
      guard (lhs.missingKey.isNone && rhs.missingKey.isNone)
      -- While analyzing ON the hint search sees range table entries
      -- already introduced, including those outside the join namespace.
      let earlier := lhs.conditions ++ rhs.conditions.map fun t =>
        {t with duplicates := lhs.duplicates ++ t.duplicates}
      let duplicates := lhs.duplicates ++ rhs.duplicates
      let merge := fun k c => Advanced.From.join k lhs.relation rhs.relation c
      match condition with
      | .on e =>
        guard (kind != .cross)
        let scope := merge .cross .none
        let bare := (exposed l).bind fun x => (exposed r).map (x ++ ·)
        let task : Task := ⟨scope,bare,⟨e,.predicate,true⟩,duplicates⟩
        return ⟨merge kind (.on (.literal (.bool true))),earlier ++ [task],none,duplicates⟩
      | .using [n] =>
        guard (kind != .cross && TableNamespace.idOK n)
        if (SystemAttributeContract.attribute? n).isSome then
          guard earlier.isEmpty
          return ⟨merge .cross .none,earlier,some n,duplicates⟩
        return ⟨merge kind condition,earlier,none,duplicates⟩
      | .using names =>
        guard (!names.isEmpty && names.all TableNamespace.idOK && kind != .cross)
        return ⟨merge kind condition,earlier,none,duplicates⟩
      | .natural | .none | .comma =>
        guard ((kind == .cross) == (condition matches .none | .comma))
        return ⟨merge kind condition,earlier,none,duplicates⟩
    | .decorated child@(.join ..) (.alias name cols) [] =>
      guard (TableNamespace.idOK name && cols.all TableNamespace.idOK)
      let base ← source? fuel child
      guard base.missingKey.isNone
      -- Only the ordinary columns pass through the join alias. This
      -- descriptor projection also removes the child relation names.
      let q : Q := {body := .select {items := [.all none none],source := some base.relation}}
      return ⟨.derived q name cols false,base.conditions,none,base.duplicates⟩
    | .decorated child@(.join _ _ _ (.using _)) (.usingAlias name) [] =>
      guard (TableNamespace.idOK name)
      let base ← source? fuel child
      guard base.missingKey.isNone
      return ⟨.decorated base.relation (.usingAlias name) [],base.conditions,none,base.duplicates⟩
    | _ => none

def systemArgument (e : E) : Option E := do
  let a ← SystemCall.access? e
  let .column alias key ns := a.arg | none
  -- Qualified derived fields participate in the same exact-name
  -- search, even if the spelling is not a system attribute.
  guard ((SystemAttributeContract.attribute? key).isSome ||
    (alias.isSome && ns.isNone && TableNamespace.idOK key))
  return a.arg

/-- An EXISTS level introduces a fresh namespace even if FROM is absent.
The target is a closed integer literal. A literal derived table is
independent of all outer levels, so checking its source separately is safe. -/
def existsLayer? (e : E) : Option (Option Advanced.From × E) := do
  let .exists ⟨.select ⟨[.expression (.literal (.int n)) label],src,some pred,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ :=
    (match e with | .unary .not child => child | _ => e) | none
  guard (n ≤ 2147483647 && label.all TableNamespace.idOK)
  if let some localSource := src then
    guard (localSource matches .table .. | .derived ..)
    let _ ← source? 1 localSource
  return (src,pred)

def nestedSystem : Nat → E → Bool
  | 0,_ => false
  | fuel+1,e => (existsLayer? e).any fun (_,pred) =>
    (systemArgument pred).isSome || nestedSystem fuel pred

def usesSystem : Nat → E → Bool
  | 0,_ => false
  | fuel+1,e =>
    (systemArgument e).isSome || nestedSystem fuel e ||
      (frame? e).any (fun f => f.slots.any fun t => usesSystem fuel t.expr)

structure Plan where
  source : Source
  projection : Frame Q
  tasks : List Task

def plan? (q : Q) : Option Plan := do
  let .select sel := q.body | none
  let some fromClause := sel.source | none
  guard (fromClause matches .table .. | .derived .. | .join .. | .decorated (.join ..) ..)
  let src ← source? 256 fromClause
  let lifted := {q with body := .select {sel with source := some src.relation}}
  let (_,f) ← queryFrame? lifted true
  let inputs := f.slots.map (fun slot => Task.mk src.relation (exposed fromClause) slot src.duplicates)
  let tasks := src.conditions ++ inputs
  if fromClause matches .table .. then
    guard (tasks.any fun t => nestedSystem 256 t.slot.expr)
  else
    guard (tasks.any fun t => usesSystem 256 t.slot.expr)
  return ⟨src,f,tasks⟩

/-- The argument must resolve before candidate selection. A joined
relation name is a whole-row namespace only after column lookup fails.
The original scope determines the owner of an implicit attribute. -/
def prepare? (s : Snapshot) (scope : SelectContract.Scope) (t : Task) : Option (Answer Slot) := do
  let some arg := systemArgument t.slot.expr | return .ok t.slot
  if let some code := columnFailure? s scope arg then return .error code
  if let .column (some q) _ ns := arg then
    if let [rel] := scope.matchingRelations q ns then
      if rel.origin == .derived then
        let localScope := {scope with relations := [rel], output := rel.columns}
        if let some code := columnFailure? s localScope arg then return .error code
    return .ok t.slot
  let .column none name none := arg | return .ok t.slot
  match ← SystemAttributeContract.lookup? scope (← t.bare) name with
  | .missing => return .error "42703"
  | .ambiguous => return .error "42702"
  | .ordinary _ => none
  | .table alias =>
    -- Only the bare child contributes implicit attributes. A sibling
    -- join still exposes its leaf aliases for qualified references.
    let arg := Advanced.Expr.column (some alias) name none
    let expr ← match t.slot.expr with
      | .call path [_] => some (.call path [arg])
      | .cast (.call path [_]) ty => some (.cast (.call path [arg]) ty)
      | .aggregate fn _ false => some (.aggregate fn arg false)
      | .cast (.aggregate fn _ false) ty => some (.cast (.aggregate fn arg false) ty)
      | _ => none
    let _ ← SystemCall.bind? s scope expr
    return .ok {t.slot with expr}

end SQLean.VisibleScalar.Join
