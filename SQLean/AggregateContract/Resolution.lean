import SQLean.AggregateContract.Checker

/-! First aggregate analysis errors for an explicitly described relation.
Resolve FROM and check the table environment before using the local scope.
Unregistered overloads, additional clauses and unknown key facts cannot
establish a negative verdict. -/
namespace SQLean.AggregateContract.Resolution
open Advanced SelectContract

inductive Fault where
  | unknownInput | noOperator | noSignature | misplaced | ungrouped | doubleName | noName | lock | position | aggregateKey
  deriving DecidableEq

def Fault.issue : Fault → Diagnostic
  | .unknownInput => ⟨"postgresql.42725","An untyped NULL leaves multiple stock aggregate signatures"⟩
  | .noOperator => ⟨"postgresql.42883","DISTINCT needs a comparison operator for this input type"⟩
  | .noSignature => ⟨"postgresql.42883","This input type has no matching stock aggregate"⟩
  | .misplaced => ⟨"postgresql.42803","An aggregate cannot appear at this query level in the given clause"⟩
  | .ungrouped => ⟨"postgresql.42803","The input column is outside the aggregate and is not grouped"⟩
  | .doubleName => ⟨"postgresql.42702","The name denotes multiple distinct columns"⟩
  | .noName => ⟨"postgresql.42703","HAVING cannot reference this result label"⟩
  | .lock => ⟨"postgresql.0A000","An aggregate or grouped query cannot lock its input rows"⟩
  | .position => ⟨"postgresql.42P10","GROUP BY position is outside the projection"⟩
  | .aggregateKey => ⟨"postgresql.42803","GROUP BY position or label identifies an aggregate"⟩

private def plain : Option Advanced.From → Bool
  | some (.table ..) => true
  | _ => false

private def localColumn (scope : Scope) : Advanced.Expr → Bool
  | .column qual n ns => ((scope.columns qual ns).filter (·.name == n)).length == 1
  | _ => false

private def countTest : Advanced.Expr → Bool
  | .binary op .countAll (.literal (.int n)) => numericComparison op && n ≤ 2147483647
  | _ => false

private def noSystemName (scope : Scope) (n : Name) : Bool :=
  !(scope.output.any (·.name == n)) && (scope.matchingRelations n).isEmpty &&
    !["ctid","tableoid","cmin","cmax","xmin","xmax"].contains n

/-- The primary key is relevant even if every projection has scalar type.
A supplied primary key may justify a functional dependency. -/
def withoutPrimary (cat : Catalog) (src : Option Advanced.From) : Bool := Id.run do
  let some (.table n _ [] ns) := src | return false
  let [table] := cat.filter (·.matchesReference n ns) | return false
  return table.primaryKey.isEmpty && table.columns.all (!·.primaryKey)

private def pair? (cat : Catalog) (scope : Scope) (s : Advanced.Select) (order : List Advanced.OrderBy)
    (col : Advanced.Expr) (label count : Option Name) : Option Fault := do
  guard (localColumn scope col && s.whereClause.isNone)
  match s.groupBy, s.having, order with
  | [],none,[] => return .ungrouped
  | [.column none n none],none,[] =>
    let cols := scope.output.filter (·.name == n)
    if cols.length > 1 then return .doubleName
    let .column _ m _ := col | none
    let [key] := cols | none
    guard (key.type.base.orderable && !key.type.base.collatable && n != m && withoutPrimary cat s.source)
    return .ungrouped
  | [g],some (.binary op (.column none n none) (.literal (.int x))),[] =>
    guard (plain s.source && g == col && numericComparison op && x ≤ 2147483647 &&
      (label == some n || count == some n) && noSystemName scope n)
    return .noName
  | [g],none,[⟨.column none n none,dir,_⟩] =>
    guard (g == col && dir.stock && label == some n && count == some n)
    return .doubleName
  | [g],none,[] =>
    let .literal (.int k) := g | none
    guard (k != 1)
    return if k == 2 then .aggregateKey else .position
  | _,_,_ => none

private def lone? (scope : Scope) (e : Advanced.Expr) : Option Fault := do
  match e with
  | .aggregate .sum .countAll _ | .aggregate .avg .countAll _
  | .aggregate .min .countAll _ | .aggregate .max .countAll _
  | .aggregate .count .countAll _ => return .misplaced
  | .filteredAggregate .countAll pred =>
    guard (countTest pred)
    return .misplaced
  | .binary op a (.aggregate .sum b _) | .binary op (.aggregate .sum b _) a =>
    let .column q n ns := a | none
    let [v] := (scope.columns q ns).filter (·.name == n) | none
    guard (a == b && numericOperation op && v.type.base == .int32)
    return .ungrouped
  | _ => none

def fault? (stock : Bool) (cat : Catalog) (scope : Scope) (q : Advanced.Query) : Option Fault := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && q.limit.isNone && q.offset.isNone &&
    !s.distinct && s.distinctOn.isEmpty)
  match s.items with
  | [.expression col label,.expression .countAll count] =>
    guard (q.locking.isEmpty && (plain s.source || (s.source matches some (.join ..))))
    pair? cat scope s q.orderBy col label count
  | [.expression e _] =>
    guard (s.having.isNone && q.orderBy.isEmpty)
    if stock && q.locking.isEmpty && s.groupBy.isEmpty && s.whereClause.isNone &&
        (s.source.isNone || plain s.source) then
      match e with
      | .aggregate .sum .null _ | .aggregate .avg .null _ => return .unknownInput
      | .aggregate .min (.literal (.bool _)) _ | .aggregate .max (.literal (.bool _)) _ =>
        return .noSignature
      | .aggregate .count (.column qual n ns) true =>
        let [x] := (scope.columns qual ns).filter (·.name == n) | none
        guard (x.type.base == .json)
        return .noOperator
      | _ => pure ()
    guard (plain s.source)
    if e == .countAll && q.locking.isEmpty && s.groupBy.isEmpty && s.whereClause.any countTest then
      return .misplaced
    guard s.whereClause.isNone
    if e == .countAll && q.locking.isEmpty then
      if let [.literal (.int k)] := s.groupBy then return if k == 1 then .aggregateKey else .position
    guard s.groupBy.isEmpty
    if e == .countAll && q.locking.length == 1 && q.locking.all (·.targets.isEmpty) then return .lock
    guard q.locking.isEmpty
    lone? scope e
  | _ => none

structure Witness (stock : Bool) (profile : Profile) (cat : Catalog) (q : Advanced.Query) where
  environment : EnvironmentEvidence profile cat []
  projection : Advanced.Select
  shape : q.body = .select projection
  scope : Scope
  uses : List Parameter
  binding : SourceValid profile cat [] [] projection.source scope uses
  fault : Fault
  derivation : fault? stock cat scope q = some fault

def refute? (stock : Bool) (p : Profile) (cat : Catalog) (fuel : Nat) (q : Advanced.Query) : Option (Witness stock p cat q) := do
  guard (fuel ≥ 32 && (stock || !cat.isEmpty))
  match shape : q.body with
  | .select s =>
    guard (s.items.any direct)
    let .ok _ := RenderContract.inspectQuery q | none
    let ⟨env⟩ ← (checkEnvironment p cat []).toOption
    let src ← (checkSource fuel p cat [] [] s.source).toOption
    match h : fault? stock cat src.scope q with
    | some f => return ⟨env,s,shape,_,_,src.valid,f,h⟩
    | none => none
  | _ => none

def extended (q : Advanced.Query) : Bool :=
  match q.body with
  | .select s =>
    handles q && ((s.having matches some (.literal (.bool _)) | some .null) ||
      s.groupBy.any (fun k => k matches .literal (.int _) | .column none _ none) ||
      q.orderBy.any (fun o => o.expr matches .binary ..))
  | _ => false

end SQLean.AggregateContract.Resolution
