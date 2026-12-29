import SQLean.NestedAggregateContract.Checker
import SQLean.ExplainContract.Spec

/-! Aggregate arguments, FILTER predicates and nested scalar or ARRAY
subqueries. The nearest argument variable determines the aggregate level.
WHERE contributes bindings to the subquery, but never to that level. -/
namespace SQLean.OrderedAggregateContract
open Advanced SelectContract
open CorrelatedContract (overlay agrees)

def profileName := "sqlean-pg16-aggregate-levels-v0.1"

inductive Vars where
  | constant | parent | current
  deriving BEq, DecidableEq, Repr

def Vars.merge : Vars → Vars → Vars
  | .current,_ | _,.current => .current
  | .parent,_ | _,.parent => .parent
  | _,_ => .constant

private def nameOK (n : Name) := !n.isEmpty && n.utf8ByteSize < 64

private def binds (s : SelectContract.Scope) (q : Option Name) (n : Name) : Bool :=
  ((s.columns q).filter (·.name == n)).length == 1

/-- The overlay supplies types only after verifying agreement with lexical
lookup. A matching local qualifier with no matching attribute hides the
outer qualifier, just as a locally ambiguous attribute hides outer ones. -/
def columnVars (s parent : SelectContract.Scope) : Advanced.Expr → Option Vars
  | .column q n none => do
    guard (nameOK n && q.all nameOK && agrees [s,parent] q n none)
    let combined := overlay [s,parent]
    guard (binds combined q n)
    if binds s q n then return .current
    guard (binds parent q n)
    return .parent
  | _ => none

def variables (s parent : SelectContract.Scope) : Advanced.Expr → Option Vars
  | .literal (.int _) | .literal (.bool _) | .decimal _ => some .constant
  | .binary op a b => do
    guard (AggregateContract.numericOperation op || op == .and || op == .or)
    return (← variables s parent a).merge (← variables s parent b)
  | .cast a _ | .unary _ a | .isNull a _ => variables s parent a
  | e => columnVars s parent e

def bareVars (s parent : SelectContract.Scope) : Advanced.Expr → Option Vars
  | .countAll => some .constant
  | .aggregate _ a _ => variables s parent a
  | _ => none

def aggregateVars (s parent : SelectContract.Scope) : Advanced.Expr → Option Vars
  | .filteredAggregate arg pred => do
    return (← bareVars s parent arg).merge (← variables s parent pred)
  | .pgScalar (.withinGroup [ordering]) [.call path [arg],key] => do
    guard (ordering.direction.stock &&
      (builtinName path).any (["percentile_disc","percentile_cont"].contains ·))
    guard (columnVars s parent key == some .current)
    guard (columnVars s parent arg == some .current || (arg matches .literal (.int _) | .decimal _))
    return .current
  | e => bareVars s parent e

private def named (alias : Option Name) (col : OutputColumn) : OutputColumn :=
  {col with name := alias.getD col.name}

private def ordersOK (out : OutputColumn) (orders : List Advanced.OrderBy) : Bool :=
  orders.all fun o => o.direction.stock &&
    (AggregateContract.sortTarget [out] o.expr).any AggregateContract.sortable

/-- A promoted aggregate can account for the only outer projection, but
cannot itself occur in another aggregate at the same semantic level.
Keep the promoted case free of ungrouped outer references elsewhere. -/
private def placed (vars : Vars) (s : SelectContract.Scope) (predicate : Option Advanced.Expr) : Bool :=
  vars != .parent || predicate.all (fun e => (variables s .empty e).isSome)

inductive LinkIn (tables : Catalog) (parent : SelectContract.Scope) : Advanced.Query → Vars → OutputColumn → Prop where
  | select (source : SourceValid .basicV37 tables [] [] src s [])
      (owner : aggregateVars s parent expr = some vars)
      (placement : placed vars s pred = true)
      (bindings : pred.all (CorrelatedContract.scopedScalar [s,parent]) = true)
      (predicate : CorrelatedContract.Condition .basicV37 tables [] [s,parent] pred [])
      (grouped : AggregateContract.GroupKeys .basicV37 tables [] s groups keys)
      (typed : AggregateContract.ValueValid .basicV37 tables [] (overlay [s,parent]) keys expr col [])
      (label : Option.all nameOK alias = true)
      (ordered : ordersOK (named alias col) orders = true) :
      LinkIn tables parent ⟨.select ⟨[.expression expr alias],src,pred,groups,none,false,[]⟩,
        [],false,orders,none,none,[],false⟩ vars (named alias col)

/-- A nested aggregate uses the same table environment as its outer
query even when argument variables promote it to the parent level. -/
theorem LinkIn.source (h : LinkIn tables parent
    ⟨.select ⟨items,src,pred,groups,having,distinct,onKeys⟩,ctes,recFlag,orders,lim,off,locks,first⟩ vars col) :
    ∃ s, SourceValid .basicV37 tables [] [] src s [] := by
  cases h with
  | select evidence _ _ _ _ _ _ _ _ => exact ⟨_,evidence⟩

private def checkLinkIn (tables : Catalog) (parent : SelectContract.Scope) (q : Advanced.Query) :
    Option ((vars : Vars) × {out // LinkIn tables parent q vars out}) := do
  match eq : q with
  | ⟨.select ⟨[.expression expr alias],src,pred,groups,none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] src | none
    if source : s.uses = [] then
      match owner : aggregateVars s.scope parent expr with
      | none => none
      | some vars =>
        if good : placed vars s.scope pred = true then
          if bindings : pred.all (CorrelatedContract.scopedScalar [s.scope,parent]) = true then
            let .ok p := CorrelatedContract.checkCondition .basicV37 tables [] [s.scope,parent] 1024 pred | none
            if clean : p.val = [] then
              let .ok g := AggregateContract.checkGroups .basicV37 tables [] s.scope 1024 groups | none
              let .ok ⟨c,u,v⟩ :=
                AggregateContract.checkValue .basicV37 tables [] (overlay [s.scope,parent]) g.val 1024 expr | none
              if empty : u = [] then
                if label : alias.all nameOK = true then
                  if sort : ordersOK (named alias c) orders = true then
                    return ⟨vars,_,eq.symm ▸ LinkIn.select (source ▸ s.valid) owner good bindings
                      (clean ▸ p.property) g.property (empty ▸ v) label sort⟩
        none
    none
  | _ => none

private def localAggregate (s : SelectContract.Scope) (e : Advanced.Expr) : Bool :=
  (aggregateVars s .empty e).isSome ||
    match AggregateContract.invocation e with
    | some call =>
      call.name == "string_agg" && call.sort.isEmpty && !call.withinGroup &&
      call.args.all (fun a => (a matches .literal (.text _)) || columnVars s .empty a == some .current)
    | none => false

inductive OuterValueIn (tables : Catalog) (s : SelectContract.Scope) : Advanced.Expr → OutputColumn → Prop where
  | sublink (child : LinkIn tables s q vars out) (level : vars ≠ .parent)
      (number : out.type.base.numericRank.isSome = true)
      (signature : aggregateSignature fn out.type.base = some result) :
      OuterValueIn tables s (.aggregate fn (.scalarQuery q) distinct)
        ⟨AggregateContract.name fn,⟨result,fn != .count⟩,none⟩
  | ordinary (closed : localAggregate s e = true)
      (typed : AggregateContract.ValueValid .basicV37 tables [] s [] e col []) :
      OuterValueIn tables s e col

private def checkOuterIn (tables : Catalog) (s : SelectContract.Scope) (e : Advanced.Expr) : Option {c // OuterValueIn tables s e c} := do
  match eq : e with
  | .aggregate fn (.scalarQuery q) _ =>
    let ⟨vars,c,valid⟩ ← checkLinkIn tables s q
    if level : vars ≠ .parent then
      if number : c.type.base.numericRank.isSome = true then
        match sig : aggregateSignature fn c.type.base with
        | some _ => return ⟨_,eq.symm ▸ OuterValueIn.sublink valid level number sig⟩
        | none => none
    none
  | _ =>
    if closed : localAggregate s e = true then
      let .ok ⟨c,u,v⟩ := AggregateContract.checkValue .basicV37 tables [] s [] 1024 e | none
      if empty : u = [] then return ⟨c,.ordinary closed (empty ▸ v)⟩
    none

inductive ValuesIn (tables : Catalog) (s : SelectContract.Scope) : List Advanced.SelectItem → List OutputColumn → Prop where
  | nil : ValuesIn tables s [] []
  | cons (label : Option.all nameOK alias = true) (head : OuterValueIn tables s e col)
      (tail : ValuesIn tables s items out) :
      ValuesIn tables s (.expression e alias :: items) (named alias col :: out)

private def checkValuesIn (tables : Catalog) (s : SelectContract.Scope) :
    (items : List Advanced.SelectItem) → Option {out // ValuesIn tables s items out}
  | [] => some ⟨[],.nil⟩
  | .expression e alias :: items => do
    if label : alias.all nameOK = true then
      let v ← checkOuterIn tables s e
      let tail ← checkValuesIn tables s items
      return ⟨_,.cons label v.property tail.property⟩
    none
  | _ => none

private def projection (array : Bool) (alias : Option Name) (col : OutputColumn) : OutputColumn :=
  if array then ⟨alias.getD "array",⟨col.type.base.asArray,false⟩,col.collation⟩
  else named alias {col with type := {col.type with nullable := true}}

inductive ProjectIn (tables : Catalog) (s : SelectContract.Scope) : List Advanced.SelectItem → List OutputColumn → Prop where
  | scalar (label : Option.all nameOK alias = true) (valid : LinkIn tables s q vars col) :
      ProjectIn tables s [.expression (.scalarQuery q) alias] [projection false alias col]
  | array (label : Option.all nameOK alias = true) (valid : LinkIn tables s q vars col)
      (number : col.type.base.numericRank.isSome = true) :
      ProjectIn tables s [.expression (.arrayQuery q) alias] [projection true alias col]
  | aggregates (width : items.length ≤ 1664) (nested : items.any (fun item =>
        item matches .expression (.aggregate _ (.scalarQuery _) _) _) = true)
      (valid : ValuesIn tables s items out) : ProjectIn tables s items out

private def checkProjectIn (tables : Catalog) (s : SelectContract.Scope) (items : List Advanced.SelectItem) :
    Option {out // ProjectIn tables s items out} := do
  match eq : items with
  | [.expression (.scalarQuery q) alias] =>
    if label : alias.all nameOK = true then
      let ⟨_,_,v⟩ ← checkLinkIn tables s q
      return ⟨_,eq.symm ▸ ProjectIn.scalar label v⟩
    none
  | [.expression (.arrayQuery q) alias] =>
    if label : alias.all nameOK = true then
      let ⟨_,c,v⟩ ← checkLinkIn tables s q
      if number : c.type.base.numericRank.isSome = true then
        return ⟨_,eq.symm ▸ ProjectIn.array label v number⟩
    none
  | _ =>
    if width : items.length ≤ 1664 then
      if nested : items.any (fun item => item matches .expression (.aggregate _ (.scalarQuery _) _) _) = true then
        let output ← checkValuesIn tables s items
        return ⟨_,.aggregates width nested output.property⟩
    none

inductive ValidIn (tables : Catalog) : Advanced.Query → List OutputColumn → Prop where
  | select (source : SourceValid .basicV37 tables [] [] src s [])
      (targets : ProjectIn tables s items out) :
      ValidIn tables ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ out

def checkIn (tables : Catalog) (q : Advanced.Query) : Option {out // ValidIn tables q out} := do
  match eq : q with
  | ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok source := checkSource 1024 .basicV37 tables [] [] src | none
    if clean : source.uses = [] then
      let out ← checkProjectIn tables source.scope items
      return ⟨out.val,eq.symm ▸ ValidIn.select (clean ▸ source.valid) out.property⟩
    none
  | _ => none

inductive Issue where
  | wrongKind
  | nested
  | direct

def Issue.sqlstate : Issue → String
  | .wrongKind => "42809"
  | .nested | .direct => "42803"

def Issue.detail : Issue → String
  | .wrongKind => "WITHIN GROUP must match the resolved aggregate kind"
  | .nested => "Aggregate calls cannot be nested at the same query level"
  | .direct => "An ordered-set direct argument references a lower query level"

/-- Direct arguments do not determine an ordered-set aggregate's level.
For a percentile sorted only on a parent variable, a direct argument
bound by the child is forbidden, even when grouped in that child. -/
private def lowerDirect (s parent : SelectContract.Scope) : Advanced.Expr → Bool
  | .pgScalar (.withinGroup [ordering]) [.call path [arg],key] =>
    ordering.direction.stock && (builtinName path).any (["percentile_disc","percentile_cont"].contains ·) &&
      columnVars s parent arg == some .current && columnVars s parent key == some .parent
  | _ => false

inductive LowerDirectIn (tables : Catalog) (parent : SelectContract.Scope) : Advanced.Query → Prop where
  | percentile (source : SourceValid .basicV37 tables [] [] src s [])
      (levels : lowerDirect s parent expr = true)
      (grouped : AggregateContract.GroupKeys .basicV37 tables [] s groups keys)
      (resolved : AggregateContract.ValueValid .basicV37 tables [] (overlay [s,parent]) keys expr col []) :
      LowerDirectIn tables parent ⟨.select ⟨[.expression expr alias],src,none,groups,none,false,[]⟩,
        [],false,[],none,none,[],false⟩

private def checkDirectIn (tables : Catalog) (parent : SelectContract.Scope) (q : Advanced.Query) :
    Option (PLift (LowerDirectIn tables parent q)) := do
  match eq : q with
  | ⟨.select ⟨[.expression expr _],src,none,groups,none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] src | none
    if source : s.uses = [] then
      if levels : lowerDirect s.scope parent expr = true then
        let .ok g := AggregateContract.checkGroups .basicV37 tables [] s.scope 1024 groups | none
        let .ok ⟨_,u,v⟩ :=
          AggregateContract.checkValue .basicV37 tables [] (overlay [s.scope,parent]) g.val 1024 expr | none
        if empty : u = [] then
          return ⟨eq.symm ▸ LowerDirectIn.percentile (source ▸ s.valid) levels g.property (empty ▸ v)⟩
    none
  | _ => none

inductive Number (s : SelectContract.Scope) (e : Advanced.Expr) : ScalarType → Prop where
  | input (scalar : (variables s .empty e).isSome = true)
      (typed : ExprValid [] s e (some t) [])
      (collation : ExprCollationValid .basicV37 [] s e (some t) d)
      (numeric : t.base.numericRank.isSome = true) : Number s e t.base

private def checkNumber (s : SelectContract.Scope) (e : Advanced.Expr) : Option {t // Number s e t} := do
  if scalar : (variables s .empty e).isSome = true then
    let .ok a := checkCompleteExpr 1024 .basicV37 [] s e | none
    if empty : a.uses = [] then
      match ht : a.type with
      | some t =>
        if number : t.base.numericRank.isSome = true then
          return ⟨_,.input scalar (ht ▸ empty ▸ a.valid) (ht ▸ a.collationValid) number⟩
        none
      | _ => none
  none

private def hypothetical (path : List Name) : Bool :=
  (builtinName path).any (["rank","dense_rank","percent_rank","cume_dist"].contains ·)

inductive FaultIn (tables : Catalog) (s : SelectContract.Scope) : Advanced.Expr → Issue → Prop where
  | ordinarySum (name : builtinName path = some "sum") (order : ordering.direction.stock = true)
      (key : Number s e ty) (signature : aggregateSignature .sum ty = some result) :
      FaultIn tables s (.pgScalar (.withinGroup [ordering]) [.call path [],e]) .wrongKind
  | percentile (name : builtinName path = some "percentile_cont")
      (arg : Number s a t) (key : Number s b u)
      (coercion : (implicitCast t .doublePrecision && implicitCast u .doublePrecision) = true) :
      FaultIn tables s (.call path [a,b]) .wrongKind
  | rank (name : hypothetical path = true) (order : ordering.direction.stock = true)
      (arg : Number s a t) (key : Number s b u) (signature : aggregateSignature fn t = some result)
      (number : result.numericRank.isSome = true) :
      FaultIn tables s (.pgScalar (.withinGroup [ordering]) [.call path [.aggregate fn a distinct],b]) .nested
  | array (lower : LowerDirectIn tables s q) : FaultIn tables s (.arrayQuery q) .direct
  | scalar (lower : LowerDirectIn tables s q) : FaultIn tables s (.scalarQuery q) .direct
  | promoted (inner : LinkIn tables s q .parent col) (signature : aggregateSignature fn col.type.base = some result)
      (number : col.type.base.numericRank.isSome = true) :
      FaultIn tables s (.aggregate fn (.scalarQuery q) distinct) .nested

private def checkFaultIn (tables : Catalog) (s : SelectContract.Scope) (e : Advanced.Expr) : Option {why // FaultIn tables s e why} := do
  match eq : e with
  | .pgScalar (.withinGroup [ord]) [.call path [],key] =>
    if name : builtinName path = some "sum" then
      if order : ord.direction.stock = true then
        let k ← checkNumber s key
        match sig : aggregateSignature .sum k.val with
        | some _ => return ⟨_,eq.symm ▸ FaultIn.ordinarySum name order k.property sig⟩
        | none => none
    none
  | .call path [arg,key] =>
    if name : builtinName path = some "percentile_cont" then
      let a ← checkNumber s arg
      let b ← checkNumber s key
      if coerced : (implicitCast a.val .doublePrecision && implicitCast b.val .doublePrecision) = true then
        return ⟨_,eq.symm ▸ FaultIn.percentile name a.property b.property coerced⟩
    none
  | .pgScalar (.withinGroup [ord]) [.call path [.aggregate fn arg _],key] =>
    if name : hypothetical path = true then
      if order : ord.direction.stock = true then
        let a ← checkNumber s arg
        let b ← checkNumber s key
        match sig : aggregateSignature fn a.val with
        | some result =>
          if number : result.numericRank.isSome = true then
            return ⟨_,eq.symm ▸ FaultIn.rank name order a.property b.property sig number⟩
          none
        | none => none
    none
  | .arrayQuery q =>
    let bad ← checkDirectIn tables s q
    return ⟨_,eq.symm ▸ FaultIn.array bad.down⟩
  | .scalarQuery q =>
    let bad ← checkDirectIn tables s q
    return ⟨_,eq.symm ▸ FaultIn.scalar bad.down⟩
  | .aggregate fn (.scalarQuery child) _ =>
    let ⟨vars,c,v⟩ ← checkLinkIn tables s child
    if parent : vars = .parent then
      if number : c.type.base.numericRank.isSome = true then
        match sig : aggregateSignature fn c.type.base with
        | some _ => return ⟨_,eq.symm ▸ FaultIn.promoted (parent ▸ v) sig number⟩
        | none => none
    none
  | _ => none

inductive TargetErrorIn (tables : Catalog) (s : SelectContract.Scope) : List Advanced.SelectItem → Issue → Prop where
  | single (failed : FaultIn tables s e issue) : TargetErrorIn tables s [.expression e alias] issue
  | afterKey (typed : Number s key t) (failed : FaultIn tables s e issue) :
      TargetErrorIn tables s [.expression key label,.expression e alias] issue

private def targetFailureIn (tables : Catalog) (s : SelectContract.Scope) (items : List Advanced.SelectItem) :
    Option {issue // TargetErrorIn tables s items issue} := do
  match eq : items with
  | [.expression e _] =>
    let failed ← checkFaultIn tables s e
    return ⟨_,eq.symm ▸ TargetErrorIn.single failed.property⟩
  | [.expression key _,.expression e _] =>
    let typed ← checkNumber s key
    let failed ← checkFaultIn tables s e
    return ⟨_,eq.symm ▸ TargetErrorIn.afterKey typed.property failed.property⟩
  | _ => none

inductive InvalidIn (tables : Catalog) : Advanced.Query → Issue → Prop where
  | targets (source : SourceValid .basicV37 tables [] [] src s [])
      (failed : TargetErrorIn tables s items issue)
      (grouped : AggregateContract.GroupKeys .basicV37 tables [] s groups keys)
      (simple : orders.all (fun o => o.direction.stock && columnVars s .empty o.expr == some .current) = true) :
      InvalidIn tables ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,orders,none,none,[],false⟩ issue

private def refuteTargetsIn (tables : Catalog) (q : Advanced.Query) : Option {issue // InvalidIn tables q issue} := do
  match eq : q with
  | ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    let .ok source := checkSource 1024 .basicV37 tables [] [] src | none
    if clean : source.uses = [] then
      let err ← targetFailureIn tables source.scope items
      let .ok g := AggregateContract.checkGroups .basicV37 tables [] source.scope 1024 groups | none
      if simple : orders.all (fun o => o.direction.stock && columnVars source.scope .empty o.expr == some .current) = true then
        return ⟨_,eq.symm ▸ InvalidIn.targets (clean ▸ source.valid) err.property g.property simple⟩
    none
  | _ => none

inductive Result where
  | projected (output : List OutputColumn)
  | explained (output : List ExplainContract.PlanColumn)
  | rejected (error : Issue)

inductive StatementValidIn (tables : Catalog) : Advanced.Statement → Result → Prop where
  | select (valid : ValidIn tables q output) : StatementValidIn tables (.query q) (.projected output)
  | explain (options : ExplainContract.OptionsValid opts) (valid : ValidIn tables q output) :
      StatementValidIn tables (.explain opts q) (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])
  | invalid (bad : InvalidIn tables q error) : StatementValidIn tables (.query q) (.rejected error)
  | invalidExplain (options : ExplainContract.OptionsValid opts) (bad : InvalidIn tables q error) :
      StatementValidIn tables (.explain opts q) (.rejected error)

def statementIn? (tables : Catalog) : (stmt : Advanced.Statement) → Option {result // StatementValidIn tables stmt result}
  | .query q => do
    let .ok _ := RenderContract.inspectQuery q | none
    if let some answer := checkIn tables q then return ⟨_,.select answer.property⟩
    let failure ← refuteTargetsIn tables q
    return ⟨_,.invalid failure.property⟩
  | .explain opts q => do
    if optsOK : ExplainContract.OptionsValid opts then
      let .ok _ := RenderContract.inspectQuery q | none
      if let some answer := checkIn tables q then return ⟨_,.explain optsOK answer.property⟩
      let failure ← refuteTargetsIn tables q
      return ⟨_,.invalidExplain optsOK failure.property⟩
    none
  | _ => none

-- The original entry points use the closed table environment.
abbrev Link := LinkIn []
abbrev OuterValue := OuterValueIn []
abbrev Values := ValuesIn []
abbrev Project := ProjectIn []
abbrev Valid := ValidIn []
abbrev LowerDirect := LowerDirectIn []
abbrev Fault := FaultIn []
abbrev TargetError := TargetErrorIn []
abbrev Invalid := InvalidIn []
abbrev StatementValid := StatementValidIn []
abbrev check := checkIn []
abbrev statement? := statementIn? []

end SQLean.OrderedAggregateContract
