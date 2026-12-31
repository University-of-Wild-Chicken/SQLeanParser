import SQLean.SchemaJson
import SQLean.LateralContract.Checker
import SQLean.SystemAttributeContract.Spec

/-! A range function can supply the local input of a LATERAL projection
or accompany a table whose row is referenced in a scalar subquery.
The source and subqueries use the same lexical LATERAL derivation.
DISTINCT and ORDER BY are checked against the actual projected columns. -/
namespace SQLean.SuppliedLateralSeries
open Advanced SelectContract
open LateralContract (SourceIn DerivationIn deriveIn)

def profileName := "sqlean-pg16-supplied-lateral-series-v0.1"

def conditions := [
  "The supplied descriptors give the visible ordinary tables. PostgreSQL 16.15 operators, functions, types, collations and casts have their stock signatures and precedence.",
  "The judgment covers parse analysis and output columns. Cardinality of scalar subqueries, function evaluation and permissions are external."]

private abbrev Q := Advanced.Query
private abbrev S := SelectContract.Scope
private abbrev Items := List Advanced.SelectItem
private abbrev Cols := List OutputColumn
private abbrev Orders := List Advanced.OrderBy
private abbrev Child (ts : Catalog) (s : S) := LateralContract.children (DerivationIn ts 32) [s]

private def subquery (ts : Catalog) (s : S) : SubqueryChecker (Child ts s) [] := fun q => do
  let checked ← deriveIn ts 32 [s] q
  return ⟨checked.output,[],rfl,_,checked.valid⟩

private def series : Advanced.From → Bool
  | .rangeFunction (.call path _) .. => builtinName path == some "generate_series"
  | _ => false

private def hasSeries : Advanced.From → Bool
  | .join _ (.table ..) (.derived ⟨.select inner,_,_,_,_,_,_,_⟩ _ _ true) _ => inner.source.any series
  | .join _ (.table ..) rhs _ => series rhs
  | _ => false

/-- The scalar checker still decides the md5 overload, coercion,
nullability and collation. Its argument must bind as a local column. -/
private def bound (scope : S) : Advanced.SelectItem → Bool
  | .expression (.call path [x]) label =>
    builtinName path == some "md5" && label.all LateralContract.normalized &&
      LateralContract.localAttribute scope x
  | item => LateralContract.safeItems scope [] [item]

def positionError : Diagnostic :=
  ⟨"postgresql.42P10","ORDER BY position is outside the projected columns"⟩

/-- A syntactic integer ordinal cannot fall through to a column name,
a computed expression, or another position. -/
theorem invalidPosition {output : Cols} (tag : sortSyntax expr = .integer n)
    (bad : ¬ (0 < n ∧ n.toNat ≤ output.length)) :
    ¬ SortValidCore children profile params env scope projection output distinct expr uses := by
  intro valid
  cases valid with
  | ordinal constant positive inside _ =>
    rw [constant] at tag
    cases tag
    exact bad ⟨positive,inside⟩
  | expression _ _ category _ =>
    rw [category.1] at tag
    contradiction
  | _ => simp [sortSyntax] at tag

inductive Ordering (ts : Catalog) (s : S) (items : Items) (out : Cols) (pending : List PendingColumn)
    (distinct : Bool) (orders : Orders) : Option Diagnostic → Prop where
  | valid (keys : OrdersValidCore (Child ts s) .basicV37 [] [] s items out distinct orders [])
      (collations : OrdersCollationValidCore (Child ts s) .basicV37 [] [] s pending orders) :
      Ordering ts s items out pending distinct orders none
  | rejected (head : orders = o :: rest)
      (tag : sortSyntax o.expr = .integer n) (outside : ¬ (0 < n ∧ n.toNat ≤ out.length))
      (excludes : ∀ uses, ¬ SortValidCore (Child ts s) .basicV37 [] [] s items out distinct o.expr uses) :
      Ordering ts s items out pending distinct orders (some positionError)

private def ordering? (ts : Catalog) (s : S) (items : Items) (out : Cols) (pending : List PendingColumn)
    (distinct : Bool) (orders : Orders) :
    Option {issue // Ordering ts s items out pending distinct orders issue} := do
  if let .ok keys := checkOrdersCore _ [] (subquery ts s) 1024 .basicV37 [] s items out distinct orders then
    let colls ← (checkOrdersCollationCore _ [] (subquery ts s) 1024 .basicV37 [] s pending orders).toOption
    if closed : keys.val = [] then return ⟨none,.valid (closed ▸ keys.property) colls.property⟩
  match head : orders with
  | o :: _ =>
    match tag : sortSyntax o.expr with
    | .integer n =>
      if bad : ¬ (0 < n ∧ n.toNat ≤ out.length) then
        return ⟨_,.rejected head tag bad (fun _ => invalidPosition tag bad)⟩
      none
    | _ => none
  | [] => none

inductive Decision (ts : Catalog) : Q → Cols → Option Diagnostic → Prop where
  | query (applies : hasSeries src = true)
      (input : SourceIn ts (DerivationIn ts 32) [] .empty (some src) s)
      (names : items.all (bound s) = true)
      (targets : ItemsValidCore (Child ts s) .basicV37 [] [] s items out [])
      (inputs : ItemsInputValidCore (Child ts s) .basicV37 [] [] s items pending [])
      (width : 0 < out.length ∧ out.length ≤ 1664)
      (visible : filter.all (LateralContract.scalar [s] true 256) = true)
      (predicate : PredicateValidCore (Child ts s) .basicV37 [] [] s filter [])
      (comparable : DistinctAllowed distinct out) (determinate : DistinctCollations distinct pending)
      (safe : LateralContract.safeOrders [s] false out orders = true)
      (ordering : Ordering ts s items out pending distinct orders issue) :
      Decision ts ⟨.select ⟨items,some src,filter,[],none,distinct,[]⟩,[],false,orders,none,none,[],false⟩
        (if issue.isSome then [] else out) issue

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : Advanced.decodeCatalogJson schema = .ok tables
  ordinary : SystemAttributeContract.ordinary tables = true
  environment : EnvironmentEvidence .basicV37 tables []
  columns : Cols
  issue : Option Diagnostic
  valid : Decision tables q columns issue

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  match shape : q with
  | ⟨.select ⟨items,some src,filter,[],none,distinct,[]⟩,[],false,orders,none,none,[],false⟩ =>
    if applicable : hasSeries src then
      let fields ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
      guard (fields.size == 1 && fields.contains "tables")
      let .ok _ := RenderContract.inspectQuery q | none
      match supplied : Advanced.decodeCatalogJson schema with
      | .ok ts =>
        if ordinary : SystemAttributeContract.ordinary ts then
          let env ← (checkEnvironment .basicV37 ts []).toOption
          let input ← (LateralContract.checkFromIn ts (deriveIn ts 32) [] 1024 .empty (some src)).toOption
          let s := input.val
          if safe : items.all (bound s) = true ∧ filter.all (LateralContract.scalar [s] true 256) = true then
            let cols ← (checkItemsCore _ [] (subquery ts s) 1024 .basicV37 [] s items).toOption
            let pred ← (checkPredicateCore _ [] (subquery ts s) 1024 .basicV37 [] s filter).toOption
            if clean : cols.uses = [] ∧ pred.val = [] ∧ 0 < cols.output.length ∧ cols.output.length ≤ 1664 then
              if valid : DistinctAllowed distinct cols.output ∧ DistinctCollations distinct cols.inputs ∧
                  LateralContract.safeOrders [s] false cols.output orders = true then
                let ord ← ordering? ts s items cols.output cols.inputs distinct orders
                let typed := Decision.query (s := s) (pending := cols.inputs) (out := cols.output) applicable input.property safe.1
                  (clean.1 ▸ cols.valid) (clean.1 ▸ cols.inputValid) clean.2.2 safe.2
                  (clean.2.1 ▸ pred.property) valid.1 valid.2.1 valid.2.2 ord.property
                return ⟨ts,supplied,ordinary,env.down,_,ord.val,shape.symm ▸ typed⟩
        none
      | .error _ => none
    none
  | _ => none

end SQLean.SuppliedLateralSeries
