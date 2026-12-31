import SQLean.LateralContract.Spec
import SQLean.AggregateContract.Checker
import SQLean.SetReturningContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.LateralContract
open Advanced SelectContract
open CorrelatedContract (overlay)

set_option maxHeartbeats 1000000

structure Analysis (rule : Judgment) (parents : Levels) (q : Advanced.Query) where
  output : List OutputColumn
  pending : List PendingColumn
  valid : rule parents q output pending

abbrev Check (rule : Judgment) := (parents : Levels) → (q : Advanced.Query) →
  Except Failure (Analysis rule parents q)

private def gap := unsupported "lateral_scope" "A scoped query needs additional PostgreSQL binding or type rules"

private def subqueries (check : Check prior) (levels : Levels) : SubqueryChecker (children prior levels) [] :=
  fun child => do
    let checked ← check levels child
    return ⟨checked.output, [],rfl,_,checked.valid⟩

private def predicate (check : Check prior) (levels : Levels) (e : Option Advanced.Expr) : Except Failure
    (PLift (PredicateValidCore (children prior levels) .basicV37 [] [] (overlay levels) e [])) := do
  let typed ← checkPredicateCore _ [] (subqueries check levels) 1024 .basicV37 [] (overlay levels) e
  if clean : typed.val = [] then return ⟨clean ▸ typed.property⟩
  throw gap

private def checkCount (scope : SelectContract.Scope) (parents : Levels) :
    (expr : Option Advanced.Expr) → Except Failure (PLift (Count scope parents expr))
  | none => .ok ⟨.none⟩
  | some e => do
    if outer : outerCount scope e = true then
      if safe : scalar parents false 256 e = true then
        let arg ← checkCompleteExpr 1024 .basicV37 [] (overlay parents) e
        if clean : arg.uses = [] then
          let close := fun (coercion : RowCountCoercion arg.type) =>
            PLift.up (Count.some outer safe (clean ▸ arg.valid) arg.collationValid coercion)
          match ht : arg.type with
          | none => return close (ht.symm ▸ .unknownNull)
          | some ⟨.int32,n⟩ => return close (ht.symm ▸ .int32Widen n)
          | some ⟨.int64,n⟩ => return close (ht.symm ▸ .int64Identity n)
          | some ⟨.smallInt,n⟩ => return close (ht.symm ▸ .smallIntWiden n)
          | _ => throw gap
    throw gap

private def checkCells (check : Check prior) (parents : Levels) :
    (row : List Advanced.Expr) → Except Failure {out // Cells prior parents row out}
  | [] => .ok ⟨[],.nil⟩
  | e :: es => do
    if safe : scalar (.empty :: parents) true 256 e = true then
      let cell ← checkCompleteExprCore _ [] (subqueries check (.empty :: parents))
        1024 .basicV37 [] (overlay (.empty :: parents)) e
      if clean : cell.uses = [] then
        let tail ← checkCells check parents es
        return ⟨_,.cons safe (clean ▸ cell.valid) cell.collationValid tail.property⟩
    throw gap

private def checkRows (check : Check prior) (parents : Levels) :
    (rows : List (List Advanced.Expr)) → Except Failure {out // Rows prior parents rows out}
  | [] => .ok ⟨[],.nil⟩
  | row :: rest => do
    let head ← checkCells check parents row
    let tail ← checkRows check parents rest
    return ⟨_,.cons head.property tail.property⟩

private def checkJoin (check : Check prior) (parents : Levels) (a b : SelectContract.Scope)
    (kind : JoinKind) : (qual : JoinCondition) → Except Failure (PLift (Join prior parents a b kind qual))
  | .none => do
    if cross : kind = .cross then return ⟨cross.symm ▸ Join.cross⟩
    throw gap
  | .comma => do
    if cross : kind = .cross then return ⟨cross.symm ▸ Join.comma⟩
    throw gap
  | .on e => do
    if ordinary : kind ≠ .cross then
      if safe : scalar (onLevels a b parents) true 256 e = true then
        let condition ← predicate check (onLevels a b parents) (some e)
        return ⟨.on ordinary safe condition.down⟩
    throw gap
  | _ => throw gap

def checkFromIn (catalog : Catalog) (check : Check prior) (parents : Levels) : (fuel : Nat) → (preceding : SelectContract.Scope) →
    (source : Option Advanced.From) → Except Failure {scope // SourceIn catalog prior parents preceding source scope}
  | 0, _, _ => throw exhausted
  | _+1, _, none => .ok ⟨.empty,.empty⟩
  | n+1, _, some (.table name alias names schema) => do
    let binding ← SelectContract.checkSource (n+1) .basicV37 catalog [] [] (some (.table name alias names schema))
    if clean : binding.uses = [] then return ⟨_,.table (clean ▸ binding.valid)⟩
    throw gap
  | _+1, preceding, some (.derived q alias names lateral) => do
    let child ← check (derivedLevels lateral preceding parents) q
    if name : normalized alias = true then
      if columns : ColumnAliasesValid names child.output then
        if ids : names.all normalized = true then return ⟨_,.derived child.valid name columns ids⟩
    throw gap
  | _+1, preceding, some (.derivedAnonymous q lateral) => do
    let child ← check (derivedLevels lateral preceding parents) q
    return ⟨_,.anonymous child.valid⟩
  | _+1, preceding, some (.rangeFunction (.call path args) alias names lateral ord) => do
    if safe : args.all (scalar (preceding :: parents) false 256) = true then
      let visible := overlay (preceding :: parents)
      if stock : builtinName path = some "generate_series" then
        let typed ← checkExprList 1024 [] visible args
        let cs ← checkCollationList 1024 .basicV37 [] visible args
        if clean : typed.uses = [] then
          if same : cs.types = typed.types then
            match overload : seriesElement? typed.types with
            | none => throw gap
            | some base =>
              match shape : seriesScope? base alias names ord with
              | none => throw gap
              | some _ => return ⟨_,.series stock safe (clean ▸ typed.valid) (same ▸ cs.valid) overload shape⟩
      if stock : builtinName path = some "unnest" then
        let result ← checkFunctionTable 1024 .basicV37 [] visible
          (plainFunctionTable alias names lateral ord) [.call path args]
        if clean : result.val.2 = [] then
          return ⟨result.val.1,by
            obtain ⟨_,calls,shape⟩ := result.property
            exact .unnest stock safe (clean ▸ calls) shape⟩
    throw gap
  | n+1, preceding, some (.join kind l r qual) => do
    let a ← checkFromIn catalog check parents n preceding (some l)
    -- A bare table has no expressions that can refer to a forbidden
    -- left-hand name, even when a preceding source shares a column.
    if visible : rightSafe kind preceding a.val parents = true ∨ bareTable r = true then
      let b ← checkFromIn catalog check parents n (rightScope kind preceding a.val) (some r)
      if distinct : JoinAliasesDistinct a.val b.val then
        let bound ← checkJoin check parents a.val b.val kind qual
        return ⟨_,.join a.property visible b.property distinct bound.down⟩
    throw gap
  | _, _, _ => throw gap

private def checkTargets (check : Check prior) (scope : SelectContract.Scope) (parents : Levels)
    (items : List Advanced.SelectItem) (groups : List Advanced.Expr) :
    Except Failure ((out : List OutputColumn) × {pending // Targets prior scope parents items groups out pending}) := do
  let levels := scope :: parents
  if safe : groupSafe scope parents groups items = true then
    let selected ← AggregateContract.checkGroups .basicV37 [] [] (overlay levels) 1024 groups
    let ⟨_,uses,typed⟩ ← AggregateContract.checkItems .basicV37 [] [] (overlay levels) selected.val 1024 items
    if clean : uses = [] then return ⟨_,_,.grouped safe selected.property (clean ▸ typed)⟩
    throw gap
  if safe : safeItems scope parents items = true then
    let out ← checkItemsCore _ [] (subqueries check levels) 1024 .basicV37 [] (overlay levels) items
    if clean : out.uses = [] then
      if shape : groups = [] ∨ positionalGroups scope items groups out.output = true then
        return ⟨_,_,.simple safe (clean ▸ out.valid) (clean ▸ out.inputValid) shape⟩
  throw gap

def stepIn (catalog : Catalog) (check : Check prior) : Check (StepIn catalog prior) := fun parents q => do
  if closed : closedSeries q = true then
    let cert ← SetReturningContract.analyze 1024 .basicV37 [] [] [] q
    if clean : cert.uses = [] then return ⟨_,_,.series closed (clean ▸ cert.valid)⟩
    throw gap
  match eq : q with
  | ⟨.select ⟨[.expression (.call path args) alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if (builtinName path).any (·.startsWith "pg_ls_") then
      let typed ← checkExprList 1024 [] .empty args
      let cs ← checkCollationList 1024 .basicV37 [] .empty args
      if clean : typed.uses = [] then
        if same : cs.types = typed.types then
          match fact : listingColumn path args typed.types alias with
          | some _ => return ⟨_,_,eq.symm ▸ StepIn.listing (clean ▸ typed.valid) (same ▸ cs.valid) fact⟩
          | none => throw gap
      throw gap
  | _ => pure ()
  match eq : q with
  | ⟨.select ⟨items,src,filter,groups,none,false,[]⟩,[],false,orders,limit,offset,[],_⟩ =>
    let scope ← checkFromIn catalog check parents 1024 .empty src
    let levels := scope.val :: parents
    let ⟨output,pending,targets⟩ ← checkTargets check scope.val parents items groups
    if safe : filter.all (scalar (scope.val :: parents) true 256) = true then
      let pred ← predicate check levels filter
      if sorts : safeOrders levels (!groups.isEmpty || groupSafe scope.val parents groups items) output orders = true then
        let keys ← checkOrdersCore _ [] (subqueries check levels) 1024 .basicV37 [] (overlay levels) items output false orders
        let sortColl ← checkOrdersCollationCore _ [] (subqueries check levels) 1024 .basicV37 [] (overlay levels) pending orders
        let count ← checkCount scope.val parents limit
        let skip ← checkCount scope.val parents offset
        if clean : keys.val = [] then
          return ⟨output,pending,eq.symm ▸ StepIn.select scope.property targets safe pred.down sorts
            (clean ▸ keys.property) sortColl.property count.down skip.down⟩
    throw gap
  | ⟨.values rows,[],false,[],none,none,[],false⟩ =>
    if shape : valuesShape rows = true then
      let cells ← checkRows check parents rows
      let cols ← checkValuesColumns 1024 0 (valuesTranspose cells.val)
      return ⟨_,_,eq.symm ▸ StepIn.values shape cells.property cols.property⟩
    throw gap
  | ⟨.set op all a b,[],false,[],none,none,[],false⟩ =>
    let l ← check parents a
    let r ← check parents b
    let cols ← checkSetColumns 1024 op all l.pending r.pending
    return ⟨_,_,eq.symm ▸ StepIn.set l.valid r.valid cols.property⟩
  | _ => throw gap

def deriveIn (catalog : Catalog) : (depth : Nat) → Check (DerivationIn catalog depth)
  | 0 => fun _ _ => throw exhausted
  | n+1 => fun parents q => do
    let child ← stepIn catalog (deriveIn catalog n) parents q
    if bound : child.output.length ≤ 1664 then
      return ⟨child.output,child.pending,bound,child.valid⟩
    throw gap

abbrev checkFrom (check : Check prior) := checkFromIn [] check
abbrev step (check : Check prior) := stepIn [] check
abbrev derive := deriveIn []

/-- Uncertified failures of a child, including exhausted nesting depth,
cannot refute the query. A rejection requires an explicit refutation. -/
def checkIn (catalog : Catalog) (q : Advanced.Query) : Option {out // ValidIn catalog q out} := do
  let .ok _ := RenderContract.inspectQuery q | none
  let .ok a := deriveIn catalog 128 [] q | none
  return ⟨a.output,128,a.pending,a.valid⟩

def check (q : Advanced.Query) : Option {out // Valid q out} := checkIn [] q

end SQLean.LateralContract
