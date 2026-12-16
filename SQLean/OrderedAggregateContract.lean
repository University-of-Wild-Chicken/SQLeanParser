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

inductive Link (parent : SelectContract.Scope) : Advanced.Query → Vars → OutputColumn → Prop where
  | select (source : SourceValid .basicV37 [] [] [] src s [])
      (owner : aggregateVars s parent expr = some vars)
      (placement : placed vars s pred = true)
      (bindings : pred.all (CorrelatedContract.scopedScalar [s,parent]) = true)
      (predicate : CorrelatedContract.Condition .basicV37 [] [] [s,parent] pred [])
      (grouped : AggregateContract.GroupKeys .basicV37 [] [] s groups keys)
      (typed : AggregateContract.ValueValid .basicV37 [] [] (overlay [s,parent]) keys expr col [])
      (label : Option.all nameOK alias = true)
      (ordered : ordersOK (named alias col) orders = true) :
      Link parent ⟨.select ⟨[.expression expr alias],src,pred,groups,none,false,[]⟩,
        [],false,orders,none,none,[],false⟩ vars (named alias col)

private def checkLink (parent : SelectContract.Scope) (q : Advanced.Query) :
    Option ((vars : Vars) × {out // Link parent q vars out}) := do
  match eq : q with
  | ⟨.select ⟨[.expression expr alias],src,pred,groups,none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 [] [] [] src | none
    if source : s.uses = [] then
      match owner : aggregateVars s.scope parent expr with
      | none => none
      | some vars =>
        if good : placed vars s.scope pred = true then
          if bindings : pred.all (CorrelatedContract.scopedScalar [s.scope,parent]) = true then
            let .ok p := CorrelatedContract.checkCondition .basicV37 [] [] [s.scope,parent] 1024 pred | none
            if clean : p.val = [] then
              let .ok g := AggregateContract.checkGroups .basicV37 [] [] s.scope 1024 groups | none
              let .ok ⟨c,u,v⟩ :=
                AggregateContract.checkValue .basicV37 [] [] (overlay [s.scope,parent]) g.val 1024 expr | none
              if empty : u = [] then
                if label : alias.all nameOK = true then
                  if sort : ordersOK (named alias c) orders = true then
                    return ⟨vars,_,eq.symm ▸ Link.select (source ▸ s.valid) owner good bindings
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

inductive OuterValue (s : SelectContract.Scope) : Advanced.Expr → OutputColumn → Prop where
  | sublink (child : Link s q vars out) (level : vars ≠ .parent)
      (number : out.type.base.numericRank.isSome = true)
      (signature : aggregateSignature fn out.type.base = some result) :
      OuterValue s (.aggregate fn (.scalarQuery q) distinct)
        ⟨AggregateContract.name fn,⟨result,fn != .count⟩,none⟩
  | ordinary (closed : localAggregate s e = true)
      (typed : AggregateContract.ValueValid .basicV37 [] [] s [] e col []) :
      OuterValue s e col

private def checkOuter (s : SelectContract.Scope) (e : Advanced.Expr) : Option {c // OuterValue s e c} := do
  match eq : e with
  | .aggregate fn (.scalarQuery q) _ =>
    let ⟨vars,c,valid⟩ ← checkLink s q
    if level : vars ≠ .parent then
      if number : c.type.base.numericRank.isSome = true then
        match sig : aggregateSignature fn c.type.base with
        | some _ => return ⟨_,eq.symm ▸ OuterValue.sublink valid level number sig⟩
        | none => none
    none
  | _ =>
    if closed : localAggregate s e = true then
      let .ok ⟨c,u,v⟩ := AggregateContract.checkValue .basicV37 [] [] s [] 1024 e | none
      if empty : u = [] then return ⟨c,.ordinary closed (empty ▸ v)⟩
    none

inductive Values (s : SelectContract.Scope) : List Advanced.SelectItem → List OutputColumn → Prop where
  | nil : Values s [] []
  | cons (label : Option.all nameOK alias = true) (head : OuterValue s e col)
      (tail : Values s items out) :
      Values s (.expression e alias :: items) (named alias col :: out)

private def checkValues (s : SelectContract.Scope) :
    (items : List Advanced.SelectItem) → Option {out // Values s items out}
  | [] => some ⟨[],.nil⟩
  | .expression e alias :: items => do
    if label : alias.all nameOK = true then
      let v ← checkOuter s e
      let tail ← checkValues s items
      return ⟨_,.cons label v.property tail.property⟩
    none
  | _ => none

private def projection (array : Bool) (alias : Option Name) (col : OutputColumn) : OutputColumn :=
  if array then ⟨alias.getD "array",⟨col.type.base.asArray,false⟩,col.collation⟩
  else named alias {col with type := {col.type with nullable := true}}

inductive Project (s : SelectContract.Scope) : List Advanced.SelectItem → List OutputColumn → Prop where
  | scalar (label : Option.all nameOK alias = true) (valid : Link s q vars col) :
      Project s [.expression (.scalarQuery q) alias] [projection false alias col]
  | array (label : Option.all nameOK alias = true) (valid : Link s q vars col)
      (number : col.type.base.numericRank.isSome = true) :
      Project s [.expression (.arrayQuery q) alias] [projection true alias col]
  | aggregates (width : items.length ≤ 1664) (nested : items.any (fun item =>
        item matches .expression (.aggregate _ (.scalarQuery _) _) _) = true)
      (valid : Values s items out) : Project s items out

private def checkProject (s : SelectContract.Scope) (items : List Advanced.SelectItem) :
    Option {out // Project s items out} := do
  match eq : items with
  | [.expression (.scalarQuery q) alias] =>
    if label : alias.all nameOK = true then
      let ⟨_,_,v⟩ ← checkLink s q
      return ⟨_,eq.symm ▸ Project.scalar label v⟩
    none
  | [.expression (.arrayQuery q) alias] =>
    if label : alias.all nameOK = true then
      let ⟨_,c,v⟩ ← checkLink s q
      if number : c.type.base.numericRank.isSome = true then
        return ⟨_,eq.symm ▸ Project.array label v number⟩
    none
  | _ =>
    if width : items.length ≤ 1664 then
      if nested : items.any (fun item => item matches .expression (.aggregate _ (.scalarQuery _) _) _) = true then
        let output ← checkValues s items
        return ⟨_,.aggregates width nested output.property⟩
    none

inductive Valid : Advanced.Query → List OutputColumn → Prop where
  | select (source : SourceValid .basicV37 [] [] [] src s [])
      (targets : Project s items out) :
      Valid ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ out

def check (q : Advanced.Query) : Option {out // Valid q out} := do
  match eq : q with
  | ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok source := checkSource 1024 .basicV37 [] [] [] src | none
    if clean : source.uses = [] then
      let out ← checkProject source.scope items
      return ⟨out.val,eq.symm ▸ Valid.select (clean ▸ source.valid) out.property⟩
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

inductive LowerDirect (parent : SelectContract.Scope) : Advanced.Query → Prop where
  | percentile (source : SourceValid .basicV37 [] [] [] src s [])
      (levels : lowerDirect s parent expr = true)
      (grouped : AggregateContract.GroupKeys .basicV37 [] [] s groups keys)
      (resolved : AggregateContract.ValueValid .basicV37 [] [] (overlay [s,parent]) keys expr col []) :
      LowerDirect parent ⟨.select ⟨[.expression expr alias],src,none,groups,none,false,[]⟩,
        [],false,[],none,none,[],false⟩

private def checkDirect (parent : SelectContract.Scope) (q : Advanced.Query) :
    Option (PLift (LowerDirect parent q)) := do
  match eq : q with
  | ⟨.select ⟨[.expression expr _],src,none,groups,none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 [] [] [] src | none
    if source : s.uses = [] then
      if levels : lowerDirect s.scope parent expr = true then
        let .ok g := AggregateContract.checkGroups .basicV37 [] [] s.scope 1024 groups | none
        let .ok ⟨_,u,v⟩ :=
          AggregateContract.checkValue .basicV37 [] [] (overlay [s.scope,parent]) g.val 1024 expr | none
        if empty : u = [] then
          return ⟨eq.symm ▸ LowerDirect.percentile (source ▸ s.valid) levels g.property (empty ▸ v)⟩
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

inductive Fault (s : SelectContract.Scope) : Advanced.Expr → Issue → Prop where
  | ordinarySum (name : builtinName path = some "sum") (order : ordering.direction.stock = true)
      (key : Number s e ty) (signature : aggregateSignature .sum ty = some result) :
      Fault s (.pgScalar (.withinGroup [ordering]) [.call path [],e]) .wrongKind
  | percentile (name : builtinName path = some "percentile_cont")
      (arg : Number s a t) (key : Number s b u)
      (coercion : (implicitCast t .doublePrecision && implicitCast u .doublePrecision) = true) :
      Fault s (.call path [a,b]) .wrongKind
  | rank (name : hypothetical path = true) (order : ordering.direction.stock = true)
      (arg : Number s a t) (key : Number s b u) (signature : aggregateSignature fn t = some result)
      (number : result.numericRank.isSome = true) :
      Fault s (.pgScalar (.withinGroup [ordering]) [.call path [.aggregate fn a distinct],b]) .nested
  | array (lower : LowerDirect s q) : Fault s (.arrayQuery q) .direct
  | scalar (lower : LowerDirect s q) : Fault s (.scalarQuery q) .direct
  | promoted (inner : Link s q .parent col) (signature : aggregateSignature fn col.type.base = some result)
      (number : col.type.base.numericRank.isSome = true) :
      Fault s (.aggregate fn (.scalarQuery q) distinct) .nested

private def checkFault (s : SelectContract.Scope) (e : Advanced.Expr) : Option {why // Fault s e why} := do
  match eq : e with
  | .pgScalar (.withinGroup [ord]) [.call path [],key] =>
    if name : builtinName path = some "sum" then
      if order : ord.direction.stock = true then
        let k ← checkNumber s key
        match sig : aggregateSignature .sum k.val with
        | some _ => return ⟨_,eq.symm ▸ Fault.ordinarySum name order k.property sig⟩
        | none => none
    none
  | .call path [arg,key] =>
    if name : builtinName path = some "percentile_cont" then
      let a ← checkNumber s arg
      let b ← checkNumber s key
      if coerced : (implicitCast a.val .doublePrecision && implicitCast b.val .doublePrecision) = true then
        return ⟨_,eq.symm ▸ Fault.percentile name a.property b.property coerced⟩
    none
  | .pgScalar (.withinGroup [ord]) [.call path [.aggregate fn arg _],key] =>
    if name : hypothetical path = true then
      if order : ord.direction.stock = true then
        let a ← checkNumber s arg
        let b ← checkNumber s key
        match sig : aggregateSignature fn a.val with
        | some result =>
          if number : result.numericRank.isSome = true then
            return ⟨_,eq.symm ▸ Fault.rank name order a.property b.property sig number⟩
          none
        | none => none
    none
  | .arrayQuery q =>
    let bad ← checkDirect s q
    return ⟨_,eq.symm ▸ Fault.array bad.down⟩
  | .scalarQuery q =>
    let bad ← checkDirect s q
    return ⟨_,eq.symm ▸ Fault.scalar bad.down⟩
  | .aggregate fn (.scalarQuery child) _ =>
    let ⟨vars,c,v⟩ ← checkLink s child
    if parent : vars = .parent then
      if number : c.type.base.numericRank.isSome = true then
        match sig : aggregateSignature fn c.type.base with
        | some _ => return ⟨_,eq.symm ▸ Fault.promoted (parent ▸ v) sig number⟩
        | none => none
    none
  | _ => none

inductive TargetError (s : SelectContract.Scope) : List Advanced.SelectItem → Issue → Prop where
  | single (failed : Fault s e issue) : TargetError s [.expression e alias] issue
  | afterKey (typed : Number s key t) (failed : Fault s e issue) :
      TargetError s [.expression key label,.expression e alias] issue

private def targetFailure (s : SelectContract.Scope) (items : List Advanced.SelectItem) :
    Option {issue // TargetError s items issue} := do
  match eq : items with
  | [.expression e _] =>
    let failed ← checkFault s e
    return ⟨_,eq.symm ▸ TargetError.single failed.property⟩
  | [.expression key _,.expression e _] =>
    let typed ← checkNumber s key
    let failed ← checkFault s e
    return ⟨_,eq.symm ▸ TargetError.afterKey typed.property failed.property⟩
  | _ => none

inductive Invalid : Advanced.Query → Issue → Prop where
  | targets (source : SourceValid .basicV37 [] [] [] src s [])
      (failed : TargetError s items issue)
      (grouped : AggregateContract.GroupKeys .basicV37 [] [] s groups keys)
      (simple : orders.all (fun o => o.direction.stock && columnVars s .empty o.expr == some .current) = true) :
      Invalid ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,orders,none,none,[],false⟩ issue

private def refuteTargets (q : Advanced.Query) : Option {issue // Invalid q issue} := do
  match eq : q with
  | ⟨.select ⟨items,src,none,groups,none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    let .ok source := checkSource 1024 .basicV37 [] [] [] src | none
    if clean : source.uses = [] then
      let err ← targetFailure source.scope items
      let .ok g := AggregateContract.checkGroups .basicV37 [] [] source.scope 1024 groups | none
      if simple : orders.all (fun o => o.direction.stock && columnVars source.scope .empty o.expr == some .current) = true then
        return ⟨_,eq.symm ▸ Invalid.targets (clean ▸ source.valid) err.property g.property simple⟩
    none
  | _ => none

inductive Result where
  | projected (output : List OutputColumn)
  | explained (output : List ExplainContract.PlanColumn)
  | rejected (error : Issue)

inductive StatementValid : Advanced.Statement → Result → Prop where
  | select (valid : Valid q output) : StatementValid (.query q) (.projected output)
  | explain (options : ExplainContract.OptionsValid opts) (valid : Valid q output) :
      StatementValid (.explain opts q) (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])
  | invalid (bad : Invalid q error) : StatementValid (.query q) (.rejected error)
  | invalidExplain (options : ExplainContract.OptionsValid opts) (bad : Invalid q error) :
      StatementValid (.explain opts q) (.rejected error)

def statement? : (stmt : Advanced.Statement) → Option {result // StatementValid stmt result}
  | .query q => do
    let .ok _ := RenderContract.inspectQuery q | none
    if let some answer := check q then return ⟨_,.select answer.property⟩
    let failure ← refuteTargets q
    return ⟨_,.invalid failure.property⟩
  | .explain opts q => do
    if optsOK : ExplainContract.OptionsValid opts then
      let .ok _ := RenderContract.inspectQuery q | none
      if let some answer := check q then return ⟨_,.explain optsOK answer.property⟩
      let failure ← refuteTargets q
      return ⟨_,.invalidExplain optsOK failure.property⟩
    none
  | _ => none

end SQLean.OrderedAggregateContract
