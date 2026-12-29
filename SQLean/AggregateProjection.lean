import SQLean.AggregateContract.Checker
import SQLean.ExplainContract.Spec

/-! Scalar operations on grouped values. The row below the aggregation and
the row available to the final projection are distinct namespaces. -/
namespace SQLean.AggregateProjection
open Advanced SelectContract

def profileName := "sqlean-pg16-aggregate-projection-v0.1"

private def aggregate : Advanced.Expr → Bool
  | .aggregate .. | .countAll | .filteredAggregate .. => true
  | e => (AggregateContract.invocation e).isSome

private def parts : Nat → Advanced.Expr → List Advanced.Expr
  | 0,_ => []
  | n+1,e =>
    if aggregate e then [e] else
    match e with
    | .binary _ l r | .concat l r => parts n l ++ parts n r
    | .isNull a _ | .cast a _ | .unary _ a => parts n a
    | .call _ es | .pgScalar _ es => es.flatMap (parts n)
    | _ => []

private def slot (i : Nat) : Name := "c" ++ toString i

/-- Reuse an already certified grouping expression or aggregate as one
typed value. No input variable or subquery can cross the grouping boundary
via the residual expression. -/
private def residual (inputs : List Advanced.Expr) : Nat → Advanced.Expr → Option Advanced.Expr
  | 0,_ => none
  | n+1,e => do
    if let some i := inputs.findIdx? (· == e) then
      return .column (some "grouped") (slot i)
    let child := residual inputs n
    match e with
    | .literal _ | .decimal _ | .null => return e
    | .concat l r => return .concat (← child l) (← child r)
    | .binary op l r => return .binary op (← child l) (← child r)
    | .isNull a b => return .isNull (← child a) b
    | .cast a t => return .cast (← child a) t
    | .unary op a => return .unary op (← child a)
    | .call f es =>
      let args ← es.mapM child
      if builtinName f == some "pg_collation_for" then return .pgScalar .collationFor args
      return .call f args
    | .pgScalar f es => return .pgScalar f (← es.mapM child)
    | .caseExpr operand branches other =>
      return .caseExpr (← operand.mapM child)
        (← branches.mapM fun (a,b) => do return (← child a,← child b)) (← other.mapM child)
    | _ => none

private def groupKey (targets : List Advanced.Expr) (e : Advanced.Expr) : Option Advanced.Expr := do
  let expr ← match sortSyntax e with
    | .integer p => do guard (p > 0); targets[p.toNat-1]?
    | .expression => some e
    | _ => none
  guard (expr matches .binary .. | .concat .. | .call .. | .column ..)
  return expr

structure Plan where
  keys : List Advanced.SelectItem
  values : List Advanced.SelectItem
  projection : List Advanced.SelectItem

private def labelOf : Advanced.Expr → Nat × Name
  | .countAll => (2,"count")
  | .aggregate fn .. => (2,AggregateContract.name fn)
  | .filteredAggregate e _ | .pgScalar (.withinGroup ..) (e :: _) => labelOf e
  | .pgScalar (.jsonAggregate (.array ..)) _ => (2,"json_arrayagg")
  | .pgScalar (.jsonAggregate (.object ..)) _ => (2,"json_objectagg")
  | .pgScalar (.quantifiedCall _ path ..) _ | .pgScalar (.orderedCall path ..) _ => (2,path.getLastD "?column?")
  | .cast e t =>
    let label := labelOf e
    if label.1 == 2 then label else (1,typeNameLabel t.name)
  | .caseExpr _ _ (some e) =>
    let label := labelOf e
    if label.1 == 2 then label else (1,"case")
  | e => outputLabel e

def factor (items : List Advanced.SelectItem) (groupBy : List Advanced.Expr) : Option Plan := do
  let targets ← items.mapM fun item => match item with
    | .expression e _ => some e
    | _ => none
  let keys ← groupBy.mapM (groupKey targets)
  let values := targets.flatMap (parts 256)
  guard (!values.isEmpty && (keys.length + values.length) ≤ 1664)
  let inputs := keys ++ values
  let targets ← items.mapM fun item => do
    let .expression e a := item | none
    let label := a.getD (labelOf e).2
    guard (!label.isEmpty && label.utf8ByteSize < 64)
    return Advanced.SelectItem.expression (← residual inputs 256 e) (some label)
  return ⟨keys.map (fun e => .expression e none), values.map (fun e => .expression e none), targets⟩

def grouped (keys values : List OutputColumn) : SelectContract.Scope :=
  .ofOutput "grouped" ((keys ++ values).zipIdx.map fun (c,i) => {c with name := slot i})

private def orderKeys (plan : Plan) : List WindowColumn :=
  plan.keys.filterMap fun item => match item with
    | .expression (.column q n ns) _ => some ⟨n,q,ns⟩
    | _ => none

/-- Group keys must have equality and a usable collation. Aggregates are
local to the original row and may not assume any additional direct inputs.
The scalar projection is then closed over the resulting slots. -/
inductive Valid (p : Profile) (t : Catalog) : Advanced.Query → List OutputColumn → Prop where
  | grouped (split : factor items groups = some plan)
      (source : SourceValid p t [] [] src s su)
      (predicate : CorrelatedContract.Condition p t [] [s] filterExpr pu)
      (keys : ItemsValidCore NoSubqueries p [] [] s plan.keys ks ku)
      (comparable : ks.all AggregateContract.sortable = true)
      (aggs : AggregateContract.ItemsValid p t [] s [] plan.values vs vu)
      (output : ItemsValidCore NoSubqueries p [] [] (AggregateProjection.grouped ks vs) plan.projection out ou)
      (ordering : AggregateContract.OrdersValid p t [] s (orderKeys plan) out orders ru) :
      Valid p t ⟨.select ⟨items,src,filterExpr,groups,none,false,[]⟩,[],false,orders,none,none,[],first⟩ out

def check (p : Profile) (t : Catalog) (q : Advanced.Query) (fuel : Nat) :
    Except Failure {out // Valid p t q out} := do
  let gap := unsupported "aggregate_projection" "The scalar projection needs additional grouping evidence"
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ => gap)
  let _ ← checkEnvironment p t []
  match eq : q with
  | ⟨.select ⟨items,src,filterExpr,groups,none,false,[]⟩,[],false,orders,none,none,[],_⟩ =>
    match split : factor items groups with
    | none => throw gap
    | some plan =>
      let src ← checkSource fuel p t [] [] src
      let pred ← CorrelatedContract.checkCondition p t [] [src.scope] fuel filterExpr
      let keys ← checkStoredItems fuel p src.scope plan.keys
      if cmp : keys.output.all AggregateContract.sortable then
        let ⟨vs,_,aggs⟩ ← AggregateContract.checkItems p t [] src.scope [] fuel plan.values
        let out ← checkStoredItems fuel p (grouped keys.output vs) plan.projection
        let sort ← AggregateContract.checkOrders p t [] src.scope (orderKeys plan) out.output fuel orders
        return ⟨out.output,eq.symm ▸ Valid.grouped split src.valid pred.property keys.valid cmp aggs out.valid sort.property⟩
      else throw gap
  | _ => throw gap

inductive Result where
  | projected (output : List OutputColumn)
  | explained (output : List ExplainContract.PlanColumn)

inductive StatementValidIn (tables : Catalog) : Advanced.Statement → Result → Prop where
  | select (valid : Valid .basicV37 tables q output) : StatementValidIn tables (.query q) (.projected output)
  | explain (options : ExplainContract.OptionsValid opts) (valid : Valid .basicV37 tables q output) :
      StatementValidIn tables (.explain opts q) (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])

def statementIn? (tables : Catalog) : (s : Advanced.Statement) → Option {r // StatementValidIn tables s r}
  | .query q => do
    let .ok c := check .basicV37 tables q 1024 | none
    return ⟨_,.select c.property⟩
  | .explain opts q => do
    if h : ExplainContract.OptionsValid opts then
      let .ok c := check .basicV37 tables q 1024 | none
      return ⟨_,.explain h c.property⟩
    none
  | _ => none

-- The original entry points use the closed table environment.
abbrev StatementValid := StatementValidIn []
abbrev statement? := statementIn? []

end SQLean.AggregateProjection
