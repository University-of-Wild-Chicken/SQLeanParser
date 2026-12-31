import SQLean.VisibleScalar.Grouping
import SQLean.WindowContract.Spec

/-! Lower both PostgreSQL window representations to the same ordered
analysis. OVER arguments belong to the expression, but the window keys
are transformed after GROUP BY. An unreferenced WINDOW declaration must
still be checked. Retain the original clause for placement errors. -/
namespace SQLean.VisibleScalar.Window
open Advanced SelectContract Composition

structure Spec where
  shape : WindowSpecification
  args : List E
  deriving BEq

/-- Compact windows contain column keys outside the expression vector.
Reinsert those keys before splitting the window into clauses. -/
def compact (keys : RowNumberWindow) (frame : Option WindowFrame) (offsets : List E) : Spec :=
  let ordering := keys.orderBy.map fun o => WindowSortClause.mk (.basic o.descending) o.nullsFirst
  let fields := keys.partitionBy ++ keys.orderBy.map (·.column)
  ⟨⟨none,keys.partitionBy.length,ordering,frame⟩,
    fields.map (fun c => .column c.qualifier c.name c.schema) ++ offsets⟩

inductive Function where
  | builtin (fn : WindowFn)
  | positional (name : Name)
  | scalar (expr : E)

def Function.name? : Function → Option Name
  | .builtin fn => some fn.label
  | .positional n => some n
  | .scalar _ => none

def Function.aggregate : Function → Bool
  | .builtin .countStar | .builtin (.aggregate ..) => true
  | _ => false

inductive Over where
  | ordinary
  | named (name : Name)
  | inline (spec : Spec)

structure Application where
  fn : Function
  args : List E
  predicate : Option E
  over : Over

def Application.windowed (a : Application) : Bool :=
  !(a.over matches .ordinary)

def application? (over : Over) (expr : E) : Option Application := do
  let (e,filter) := match expr with
    | .filteredAggregate call test => (call,some test)
    | _ => (expr,none)
  match e with
  | .countAll => return ⟨.builtin .countStar,[],filter,over⟩
  | .aggregate fn arg distinct => return ⟨.builtin (.aggregate fn distinct),[arg],filter,over⟩
  | .call path [] =>
    let fn ← match ← builtinName path with
      | "row_number" => some WindowFn.rowNumber
      | "rank" => some .rank
      | "dense_rank" => some .denseRank
      | "percent_rank" => some .percentRank
      | "cume_dist" => some .cumeDist
      | _ => none
    return ⟨.builtin fn,[],filter,over⟩
  | .call .. =>
    if let some (n,args) := WindowContract.stockArgs e then
      guard (["ntile","lead","lag","first_value","last_value","nth_value"].contains n)
      return ⟨.positional n,args,filter,over⟩
    return ⟨.scalar e,[e],filter,over⟩
  | _ => none

def special? : E → Option Application
  | .rowNumber keys => some ⟨.builtin .rowNumber,[],none,.inline (compact keys none [])⟩
  | .pgScalar (.windowed w) es => do
    guard (w.arity == es.length)
    let args := es.take w.function.argCount
    let rest := es.drop args.length
    let over := Over.inline (compact w.window w.frame (rest.drop (if w.filtered then 1 else 0)))
    return ⟨.builtin w.function,args,if w.filtered then rest.head? else none,over⟩
  | .pgScalar (.appliedWindow (.inline spec)) (call :: keys) =>
    application? (.inline ⟨spec,keys⟩) call
  | .pgScalar (.appliedWindow (.reference n)) [call] => application? (.named n) call
  | e@(.filteredAggregate ..) | e@(.aggregate ..) | e@(.countAll) => application? .ordinary e
  | _ => none

inductive Place where
  | target (label : Name)
  | condition
  | having
  | grouping
  | ordering
  | key (sorted : Bool)
  | offset (mode : WindowMode)
  | filter
  deriving DecidableEq

inductive Op where
  | atom (slot : Slot)
  | wrap (expr : E)
  | apply (a : Application) (place : Place)
  | requirePredicate
  | emit (place : Place) (original : E)
  | reference (place : Place) (name : Option Name) (index : Option Nat)
  | startSpec (name : Option Name) (spec : Spec)
  | checkKeys (spec : Spec)
  | bindSpec (name : Option Name) (spec : Spec)

def Op.inline? : Op → Option Spec
  | .apply {over := .inline spec, ..} _ => some spec
  | _ => none

def Op.inScope (s : Snapshot) (scope : SelectContract.Scope) : Op → Bool
  | .atom slot => s.extended.isEmpty || registrySafe s scope 256 slot.expr
  | .apply {fn := .scalar e, ..} _ =>
    (SystemCall.bind? s scope e).any fun b => b.selected.all (·.kind == .scalar)
  | .apply a _ => a.fn.name?.all fun n => !s.allNames.contains n
  | .wrap (.call [n] _) => !s.allNames.contains n
  | .wrap (.call ..) => false
  | _ => true

/-- Keep scalar subtrees intact so the ordinary expression checker
retains its own evaluation order and complete call evidence. -/
def expression? : Nat → Place → E → Option (List Op)
  | 0,_,_ => none
  | fuel+1,place,e => do
    if let some a := special? e then
      let parts ← a.args.mapM (expression? fuel place)
      let filter ← a.predicate.toList.mapM (expression? fuel .filter)
      return parts.flatten ++ filter.flatten ++ [.apply a place]
    if let some f := frame? e then
      let children ← f.slots.mapM fun c => do
        let part ← expression? fuel place c.expr
        -- Boolean coercion of a WHEN or AND operand precedes the
        -- transformation of the next operand, even on an error path.
        return if c.role == .predicate then part ++ [.requirePredicate] else part
      if children.any (fun part => part.any fun | .apply .. => true | _ => false) then
        return children.flatten ++ [.wrap e]
    return [.atom ⟨e,.scalar,place == .condition || place == .filter⟩]

def clause? (place : Place) (e : E) : Option (List Op) := do
  if place == .ordering || place == .grouping then
    match sortSyntax e with
    | .integer n => return [.reference place none (some n.toNat)]
    | .numericConstant | .otherConstant => return [.reference place none none]
    | .expression =>
      if let .column none n none := e then return [.reference place (some n) none]
  return (← expression? 256 place e) ++ [.emit place e]

/-- Only the outer ORDER BY and GROUP BY interpret names or positions
as SELECT references. Window sort keys use the ordinary input scope. -/
def declaration? (name : Option Name) (spec : Spec) : Option (List Op) := do
  let s := spec.shape
  guard (s.arity == spec.args.length && s.ordering.all (·.direction.stock))
  let rest := spec.args.drop s.partitionCount
  let orders ← (rest.take s.ordering.length).mapM (clause? (.key true))
  let partition ← (spec.args.take s.partitionCount).mapM (clause? (.key false))
  let offsets ← (rest.drop s.ordering.length).mapM fun e => do
    clause? (.offset (← s.frame).mode) e
  return [.startSpec name spec] ++ orders.flatten ++ partition.flatten ++ [.checkKeys spec] ++
    offsets.flatten ++ [.bindSpec name spec]

/-- Strong function labels survive casts and ELSE expressions. -/
private def functionLabel : Nat → E → Option Name
  | 0,_ => none
  | fuel+1,e => match e with
    | .cast child _ | .caseExpr _ _ (some child) => functionLabel fuel child
    | _ => (special? e).bind (·.fn.name?)

def label (fuel : Nat) (e : E) : Name :=
  (functionLabel fuel e).getD (outputName e none)

structure Plan where
  source : Advanced.From
  declarations : List Name
  grouped : Bool
  ops : List Op

/-- Ordinary aggregates and outer sorts can use the ordered judgment
as a fallback. They do not select the window-specific routine-body
rules, which would lose the original grouping-set operand structure. -/
def plan? (q : Q) (includeOrdinary := false) : Option Plan := do
  let ⟨body,[],false,order,none,none,[],false⟩ := q | none
  let (sel,defs,operands) ← match body with
    | .select s => some (s,[],[])
    | .namedWindows s ds es => some (s,ds,es)
    | _ => none
  let some src@(.table _ _ [] _) := sel.source | none
  guard (!sel.items.isEmpty && sel.items.length ≤ 1664 && !sel.distinct &&
    sel.distinctOn.isEmpty && order.all (·.direction.stock))
  let targets ← sel.items.mapM fun item => do
    let .expression e alias := item | none
    guard (alias.all TableNamespace.idOK)
    clause? (.target (alias.getD (label 256 e))) e
  let wh ← sel.whereClause.toList.mapM (clause? .condition)
  let having ← sel.having.toList.mapM (clause? .having)
  let sorts ← order.mapM fun o => clause? .ordering o.expr
  let groups ← sel.groupBy.mapM (clause? .grouping)
  let base := targets.flatten ++ wh.flatten ++ having.flatten ++ sorts.flatten ++ groups.flatten
  guard (!defs.isEmpty || (includeOrdinary && !order.isEmpty) || base.any fun
    | .apply a _ => includeOrdinary || a.windowed || a.predicate.isSome
    | _ => false)
  let mut rest := operands
  let mut ops := base
  for d in defs do
    guard (TableNamespace.idOK d.name)
    let len := d.specification.arity
    ops := ops ++ (← declaration? (some d.name) ⟨d.specification,rest.take len⟩)
    rest := rest.drop len
  guard rest.isEmpty
  for spec in (base.filterMap Op.inline?).eraseDups do
    ops := ops ++ (← declaration? none spec)
  return ⟨src,defs.map (·.name),!sel.groupBy.isEmpty || sel.having.isSome,ops⟩

end SQLean.VisibleScalar.Window
