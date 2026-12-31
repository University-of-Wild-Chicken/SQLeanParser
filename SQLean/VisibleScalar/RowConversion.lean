import SQLean.VisibleScalar.RowField

/-! A VALUES relation contributes an anonymous RECORD. Resolving its
row argument requires a separate check of the selected table type. -/
namespace SQLean.VisibleScalar.RowField
open Advanced SelectContract

/-- Distinct composite input types compete before PostgreSQL checks the
fields of an anonymous record. The path can discard duplicate signatures
but cannot choose between two distinct table identities. -/
def recordCandidates (s : Snapshot) (ref : NamedAccess) : List RelationIdentity :=
  (((ref.lookup s).rows.filter fun r => r.name == ref.name && r.unary).map RowEntry.row).eraseDups

def recordEligible (s : Snapshot) (ref : NamedAccess) (r : RelationNamespace) : Bool :=
  r.origin == .derived && ref.available r && clear (ref.lookup s) ref.name &&
    (ref.application s ||
      ((ref.explicitCall.bind ExplicitCall.schema).isNone && (RowStock.lookup ref.name).isNone &&
        ref.name != "record"))

def recordInputs (r : RelationNamespace) := r.columns.map (fun c => ScalarInput.known c.type)

/-- Candidate selection is independent of the subsequent field conversions.
A selected input has exactly one target relation in the supplied catalog. -/
inductive Conversion (s : Snapshot) (ref : NamedAccess) (r : RelationNamespace) where
  | selected (id : RelationIdentity) (sole : recordCandidates s ref = [id])
      (choice : Choice (ref.lookup s) ref.name id)
      (table : CatalogTable) (identified : s.tables.filter (·.identity == id) = [table])
      (targets : List ScalarType) (declared : table.columns.mapM (concreteType ·.type) = some targets)
      (closed : (r.columns.all (fun c => rankingInput c.type.base.unmodified) &&
        targets.all (fun t => rankingInput t.unmodified)) = true)
  | ambiguous (a b : RelationIdentity) (more : List RelationIdentity)
      (multiple : recordCandidates s ref = a :: b :: more)

def Conversion.outcome {s ref r} : Conversion s ref r → Option (Except String OutputColumn)
  | .ambiguous .. => some (.error (if ref.explicitCall.isSome then "42725" else "42703"))
  | .selected _ _ choice _ _ targets _ _ =>
    choice.outcome ref (acceptsCatalogInputs (recordInputs r) targets)

theorem converted_width {r : RelationNamespace} {targets : List ScalarType}
    (fits : acceptsCatalogInputs (recordInputs r) targets = true) :
    targets.length = r.columns.length := by
  simp only [acceptsCatalogInputs, Bool.and_eq_true, beq_iff_eq, recordInputs, List.length_map] at fits
  exact fits.1

structure Converted (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : NamedAccess
  relation : RelationNamespace
  syntaxMatches : namedAccess? term = some ref
  source : source? scope ref.qualifier ref.schema = some relation
  eligible : recordEligible s ref relation = true
  conversion : Conversion s ref relation

def conversion? (s : Snapshot) (ref : NamedAccess) (r : RelationNamespace) :
    Option (Conversion s ref r) := do
  match candidates : recordCandidates s ref with
  | [] => none
  | a :: b :: more => return .ambiguous a b more candidates
  | [id] =>
    let choice ← choose? (ref.lookup s) ref.name id
    match found : s.tables.filter (·.identity == id) with
    | [table] =>
      match declared : table.columns.mapM (concreteType ·.type) with
      | some targets =>
        if safe : r.columns.all (fun c => rankingInput c.type.base.unmodified) &&
            targets.all (fun t => rankingInput t.unmodified) then
          return .selected id candidates choice table found targets declared safe
        else none
      | none => none
    | _ => none

def converted? (s : Snapshot) (scope : SelectContract.Scope) (term : E) :
    Option (Converted s scope) := do
  guard (!s.declaredRows.isEmpty)
  match parsed : namedAccess? term with
  | none => none
  | some ref =>
    match src : source? scope ref.qualifier ref.schema with
    | none => none
    | some r =>
      if suited : recordEligible s ref r then
        return ⟨term,ref,r,parsed,src,suited,← conversion? s ref r⟩
      else none

end SQLean.VisibleScalar.RowField
