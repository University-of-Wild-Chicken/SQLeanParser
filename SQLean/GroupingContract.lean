import SQLean.AggregateContract.Checker
import SQLean.ExplainContract.Spec
import SQLean.RenderContract.Admissibility

/-! Grouping sets, including GROUPING expressions inside scalar subqueries.
A lexical level keeps its typed source and the expanded keys separately.
A reference may belong to an enclosing level even if the nearest SELECT
has its own source. The matching owner must group the same expression. -/
namespace SQLean.GroupingContract
open Advanced SelectContract
open AggregateContract (GroupShape groupingShape sortable sortTarget)

def profileName := "sqlean-pg16-grouping-v0.1"

structure Frame where
  scope : SelectContract.Scope
  shape : GroupShape

private def nameOK (n : Name) := !n.isEmpty && n.utf8ByteSize < 64

/-- Ordinary descriptors omit heap system attributes. They can hide an
outer binding or take precedence over an output alias. -/
private def systemName (n : Name) : Bool :=
  ["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n

private def localColumn (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .column q n none => nameOK n && !systemName n && q.all nameOK &&
    ((scope.columns q).filter (·.name == n)).length == 1
  | _ => false

/-- A key expression is typed against this level, never a fabricated
cross-product of the current level with its enclosing ranges. -/
private def keyExpr (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .binary .add l (.literal (.int _)) | .concat l (.literal (.text _)) => localColumn scope l
  | .binary .add l r => localColumn scope l && localColumn scope r
  | e => localColumn scope e

private def itemExpr : Advanced.SelectItem → Option Advanced.Expr
  | .expression e _ => some e
  | _ => none

/-- Explicit and implicit labels compete for the same GROUP BY name.
Unknown labels cannot be discarded when checking uniqueness. -/
private def groupLabel : Advanced.SelectItem → Option Name
  | .expression _ (some a) => some a
  | .expression (.column _ n _) none => some n
  | .expression (.pgScalar (.groupingValue _) _) none => some "grouping"
  | .expression .countAll none => some "count"
  | .expression (.aggregate fn ..) none => some (AggregateContract.name fn)
  | .expression (.pgScalar (.withinGroup _) (.call path _ :: _)) none
  | .expression (.call path _) none => path.getLast?
  | .expression e none =>
    if e matches .binary .. | .concat .. | .caseExpr .. | .literal .. then some (outputLabel e).2 else none
  | _ => none

/-- GROUP BY looks at input attributes first and only then at output
aliases. Repeated aliases with different expressions are outside this rule. -/
private def resolveKey (scope : SelectContract.Scope) (items : List Advanced.SelectItem)
    (e : Advanced.Expr) : Option Advanced.Expr := do
  let key ← match e with
    | .column none n none => do
      if scope.output.any (·.name == n) then pure e
      else
        guard (!systemName n && items.all fun i => (groupLabel i).isSome)
        let [item] := items.filter (fun i => groupLabel i == some n) | none
        itemExpr item
    | .literal (.int i) => do
      guard (i > 0)
      itemExpr (← items[i - 1]?)
    | _ => pure e
  guard (keyExpr scope key)
  return key

def frame? (scope : SelectContract.Scope) (items : List Advanced.SelectItem)
    (groups : List Advanced.Expr) : Option Frame := do
  guard (groups.all fun e => match e with
    | .pgScalar (.grouping kind _) args =>
      [.tuple,.rollup,.cube,.sets].contains kind &&
        args.all (fun arg => !(arg matches .pgScalar (.grouping ..) _))
    | _ => true)
  let shape ← groupingShape groups
  let keys ← shape.keys.mapM (resolveKey scope items)
  let required ← shape.mandatory.mapM (resolveKey scope items)
  guard (items.length + keys.length ≤ 1664 && !items.isEmpty)
  return ⟨scope,⟨keys,required,shape.count⟩⟩

private def comparableKey (pair : SelectContract.ExprType × CollationDerivation) : Bool :=
  pair.1.any fun t => t.base.orderable && (!t.base.collatable || pair.2.identity.isSome)

inductive FrameValidIn (tables : Catalog) (src : Option Advanced.From) (items : List Advanced.SelectItem)
    (groups : List Advanced.Expr) : Frame → Prop where
  | build (source : SourceValid .basicV37 tables [] [] src scope [])
      (shape : frame? scope items groups = some frame)
      (typed : ExprListValid [] scope frame.shape.keys types [])
      (collation : ExprCollationListValid .basicV37 [] scope frame.shape.keys types states)
      (comparable : (types.zip states).all comparableKey = true) : FrameValidIn tables src items groups frame

/-- Grouping cannot synthesize a source frame without proving its
binding against the supplied catalog. -/
theorem FrameValidIn.source (h : FrameValidIn tables src items groups frame) :
    ∃ s, SourceValid .basicV37 tables [] [] src s [] := by
  cases h with
  | build evidence _ _ _ _ => exact ⟨_,evidence⟩

private def checkFrameIn (tables : Catalog) (src : Option Advanced.From) (items : List Advanced.SelectItem)
    (groups : List Advanced.Expr) : Option {frame // FrameValidIn tables src items groups frame} := do
  let .ok source := checkSource 1024 .basicV37 tables [] [] src | none
  if clean : source.uses = [] then
    match shape : frame? source.scope items groups with
    | none => none
    | some f =>
      let .ok a := checkExprList 1024 [] source.scope f.shape.keys | none
      let .ok c := checkCollationList 1024 .basicV37 [] source.scope f.shape.keys | none
      if empty : a.uses = [] then
        if same : c.types = a.types then
          if comp : (a.types.zip c.derivations).all comparableKey = true then
            return ⟨f,.build (clean ▸ source.valid) shape (empty ▸ a.valid) (same ▸ c.valid) comp⟩
      none
  none

/-- A qualifier hides all matching outer ranges, including when its own
attribute is missing. A nearer unqualified name cannot fall back to a
grouped attribute in an outer scope. -/
def owner? (e : Advanced.Expr) : List Frame → Option Nat
  | [] => none
  | frame :: rest => do
    if frame.shape.keys.contains e then return 0
    let .column q n none := e | none
    match q with
    | some alias => guard (frame.scope.matchingRelations alias).isEmpty
    | none => guard (!systemName n && !frame.scope.output.any (·.name == n))
    return (← owner? e rest) + 1

def grouping (frames : List Frame) : Advanced.Expr → Bool
  | .pgScalar (.groupingValue n) args =>
    n == args.length && n > 0 && n < 32 &&
      match args.map (fun e => owner? e frames) with
      | some owner :: rest => rest.all (· == some owner)
      | _ => false
  | _ => false

private def int4 : Advanced.Expr → Bool
  | .literal (.int i) => i ≥ 0 && i ≤ 2147483647
  | _ => false

/-- GROUPING is an INT4 mask. The two CASE forms compare it to an INT4
and choose between two non-null INT4 constants. -/
def groupingColumn (frames : List Frame) (e : Advanced.Expr) : Option OutputColumn := do
  if grouping frames e then return ⟨"grouping",⟨.int32,false⟩,none⟩
  let (test,key,a,b) ← match e with
    | .caseExpr (some test) [(key,a)] (some b)
    | .caseExpr none [(.binary .eq test key,a)] (some b) => some (test,key,a,b)
    | _ => none
  guard (grouping frames test && [key,a,b].all int4)
  return ⟨"case",⟨.int32,false⟩,none⟩

/-- Test for an exact grouped expression before descending through
arithmetic. A key omitted from any grouping set makes the expression
nullable, even if the input column itself is non-null. -/
def coverage (f : Frame) : Advanced.Expr → Option Bool
  | .binary op left right => do
    let e := Advanced.Expr.binary op left right
    if f.shape.keys.contains e then return f.shape.mandatory.contains e
    guard (AggregateContract.numericOperation op)
    return (← coverage f left) && (← coverage f right)
  | e => do
    if int4 e then return true
    guard (f.shape.keys.contains e)
    return f.shape.mandatory.contains e

private def windowKeys (f : Frame) : List WindowColumn :=
  f.shape.keys.filterMap fun e => match e with
    | .column q n ns => some ⟨n,q,ns⟩
    | _ => none

private def aggregate (f : Frame) : Advanced.Expr → Bool
  | .countAll => true
  | .aggregate _ arg _ => localColumn f.scope arg
  | .call path [arg] => builtinName path == some "array_agg" && localColumn f.scope arg
  | .pgScalar (.withinGroup [_]) [.call path [direct],sorted] =>
    builtinName path == some "rank" && f.shape.keys.contains direct &&
      localColumn f.scope direct && localColumn f.scope sorted
  | _ => false

private def keyOutput (e : Advanced.Expr) (t : ExactType) (d : CollationDerivation) (always : Bool) : OutputColumn :=
  ⟨(outputLabel e).2,⟨t.base,t.nullable || !always⟩,projectedCollation e (some t) d⟩

inductive Value (frame : Frame) (parents : List Frame) : Advanced.Expr → OutputColumn → Prop where
  | mask (matched : groupingColumn (frame :: parents) e = some col) : Value frame parents e col
  | grouped (covered : coverage frame e = some always)
      (typed : ExprValid [] frame.scope e (some t) [])
      (collation : ExprCollationValid .basicV37 [] frame.scope e (some t) d) :
      Value frame parents e (keyOutput e t d always)
  | aggregate (localInput : aggregate frame e = true)
      (valid : AggregateContract.ValueValid .basicV37 [] [] frame.scope (windowKeys frame) e col []) :
      Value frame parents e col

private def checkValue (f : Frame) (parents : List Frame) (e : Advanced.Expr) :
    Option {out // Value f parents e out} := do
  match mask : groupingColumn (f :: parents) e with
  | some col => return ⟨col,.mask mask⟩
  | none => pure ()
  if agg : aggregate f e = true then
    let .ok ⟨col,uses,valid⟩ := AggregateContract.checkValue .basicV37 [] [] f.scope (windowKeys f) 1024 e | none
    if clean : uses = [] then return ⟨col,.aggregate agg (clean ▸ valid)⟩
    none
  match cover : coverage f e with
  | none => none
  | some _ =>
    let .ok value := checkCompleteExpr 1024 .basicV37 [] f.scope e | none
    if clean : value.uses = [] then
      match ht : value.type with
      | some _ => return ⟨_,.grouped cover (ht ▸ clean ▸ value.valid) (ht ▸ value.collationValid)⟩
      | none => none
    none

inductive Items (f : Frame) (parents : List Frame) :
    List Advanced.SelectItem → List OutputColumn → Prop where
  | nil : Items f parents [] []
  | cons (label : alias.all nameOK = true) (head : Value f parents e col) (tail : Items f parents items out) :
      Items f parents (.expression e alias :: items) ({col with name := alias.getD col.name} :: out)

private def checkItems (f : Frame) (parents : List Frame) :
    (items : List Advanced.SelectItem) → Option {out // Items f parents items out}
  | [] => some ⟨[],.nil⟩
  | .expression e alias :: rest => do
    if valid : alias.all nameOK = true then
      let head ← checkValue f parents e
      let tail ← checkItems f parents rest
      return ⟨_,.cons valid head.property tail.property⟩
    none
  | _ => none

/-- Check keys and targets on a frame whose source binding was established
separately, for example by a LATERAL derivation. -/
structure BoundProjection (f : Frame) (items : List Advanced.SelectItem)
    (cols : List OutputColumn) : Prop where
  keys : ∃ types states, ExprListValid [] f.scope f.shape.keys types [] ∧
    ExprCollationListValid .basicV37 [] f.scope f.shape.keys types states ∧
    (types.zip states).all comparableKey = true
  projection : Items f [] items cols

def checkBoundProjection (f : Frame) (items : List Advanced.SelectItem) :
    Option {cols // BoundProjection f items cols} := do
  let typed ← (checkExprList 1024 [] f.scope f.shape.keys).toOption
  let cs ← (checkCollationList 1024 .basicV37 [] f.scope f.shape.keys).toOption
  if ok : typed.uses = [] ∧ cs.types = typed.types ∧
      (typed.types.zip cs.derivations).all comparableKey = true then
    let out ← checkItems f [] items
    return ⟨out.val,⟨_,_,ok.1 ▸ typed.valid,ok.2.1 ▸ cs.valid,ok.2.2⟩,out.property⟩
  none

private def ordered (f : Frame) (out : List OutputColumn) (distinct : Bool)
    (orders : List Advanced.OrderBy) : Bool :=
  (!distinct || out.all sortable) && orders.all fun order =>
    order.direction.stock && ((sortTarget out order.expr).any sortable ||
      (!distinct && f.shape.keys.contains order.expr &&
        match order.expr with
        | .column none n none => out.all (·.name != n)
        | _ => true))

private def scalarColumn (alias : Option Name) (col : OutputColumn) : OutputColumn :=
  {col with name := alias.getD col.name, type := {col.type with nullable := true}}

inductive ValidIn (tables : Catalog) : List Frame → Advanced.Query → List OutputColumn → Prop where
  | targets (source : FrameValidIn tables src items groups frame)
      (present : groups ≠ [] ∨ ∃ e alias, items = [.expression e alias] ∧ grouping (frame :: parents) e = true)
      (typed : Items frame parents items output)
      (sort : ordered frame output distinct orders = true) :
      ValidIn tables parents ⟨.select ⟨items,src,none,groups,none,distinct,[]⟩,[],false,orders,none,none,[],false⟩ output
  | scalar (source : FrameValidIn tables src [.expression (.scalarQuery child) alias] groups frame)
      (present : groups ≠ []) (label : alias.all nameOK = true)
      (nested : ValidIn tables (frame :: parents) child [col])
      (sort : ordered frame [scalarColumn alias col] false orders = true) :
      ValidIn tables parents ⟨.select ⟨[.expression (.scalarQuery child) alias],src,none,groups,none,false,[]⟩,
        [],false,orders,none,none,[],false⟩ [scalarColumn alias col]

def checkIn (tables : Catalog) : (fuel : Nat) → (parents : List Frame) → (q : Advanced.Query) → Option {out // ValidIn tables parents q out}
  | 0,_,_ => none
  | k+1,parents,q => do
    match eq : q with
    | ⟨.select ⟨items,src,none,groups,none,distinct,[]⟩,[],false,orders,none,none,[],false⟩ =>
      let f ← checkFrameIn tables src items groups
      match single : items with
      | [.expression (.scalarQuery child) alias] =>
        if plain : distinct = false then
          if nonempty : groups ≠ [] then
            if label : alias.all nameOK = true then
              let nested ← checkIn tables k (f.val :: parents) child
              match width : nested.val with
              | [col] =>
                let out := [scalarColumn alias col]
                if sort : ordered f.val out false orders = true then
                  return ⟨out,by
                    rw [eq,single,plain]
                    exact .scalar (single ▸ f.property) nonempty label (width ▸ nested.property) sort⟩
              | _ => none
        none
      | _ =>
        let out ← checkItems f.val parents items
        if sorted : ordered f.val out.val distinct orders = true then
          if nonempty : groups ≠ [] then
            return ⟨out.val,eq.symm ▸ ValidIn.targets f.property (.inl nonempty) out.property sorted⟩
          match target : items with
          | [.expression e alias] =>
            if matched : grouping (f.val :: parents) e = true then
              return ⟨out.val,eq.symm ▸ ValidIn.targets f.property (.inr ⟨e,alias,target,matched⟩) out.property sorted⟩
            none
          | _ => none
        none
    | _ => none

inductive Issue where
  | ungrouped
  | maskWidth
  | cubeWidth

def Issue.sqlstate : Issue → String
  | .ungrouped => "42803"
  | .maskWidth => "54023"
  | .cubeWidth => "54011"

def Issue.detail : Issue → String
  | .ungrouped => "GROUPING arguments must be grouping expressions of the same query level"
  | .maskWidth => "GROUPING accepts at most 31 arguments"
  | .cubeWidth => "CUBE accepts at most 12 elements"

/-- For refutation, compare names conservatively. A qualified and an
unqualified reference may denote the same grouped input. Neither an absent
range nor an ambiguous binding is evidence of a grouping error. -/
private def ungrouped? (e : Advanced.Expr) : List Frame → Option (Nat × Bool)
  | [] => none
  | f :: rest => do
    let .column q n none := e | none
    if localColumn f.scope e then
      return (0,!f.shape.keys.any (fun k => match k with
        | .column _ name _ => name == n
        | _ => false))
    match q with
    | some alias => guard (f.scope.matchingRelations alias).isEmpty
    | none => guard (!systemName n && !f.scope.output.any (·.name == n))
    let (owner,bad) ← ungrouped? e rest
    return (owner + 1,bad)

private def maskError (frames : List Frame) (args : List Advanced.Expr) : Option Issue := do
  let (level,bad) :: rest ← args.mapM (fun e => ungrouped? e frames) | none
  if args.length > 31 then return .maskWidth
  guard (bad || rest.any (fun p => p.1 != level || p.2))
  return .ungrouped

inductive InvalidIn (tables : Catalog) : List Frame → Advanced.Query → Issue → Prop where
  | mask (source : FrameValidIn tables src [.expression (.pgScalar (.groupingValue arity) args) alias] groups frame)
      (width : arity = args.length)
      (invalid : maskError (frame :: parents) args = some issue) :
      InvalidIn tables parents ⟨.select ⟨[.expression (.pgScalar (.groupingValue arity) args) alias],src,none,
        groups,none,false,[]⟩,[],false,[],none,none,[],false⟩ issue
  | scalar (source : FrameValidIn tables src [.expression (.scalarQuery child) alias] groups frame)
      (failed : InvalidIn tables (frame :: parents) child issue) :
      InvalidIn tables parents ⟨.select ⟨[.expression (.scalarQuery child) alias],src,none,groups,none,false,[]⟩,
        [],false,[],none,none,[],false⟩ issue
  | cube (source : SourceValid .basicV37 tables [] [] src scope [])
      (arguments : localColumn scope arg = true)
      (keys : args.all (localColumn scope) = true)
      (width : n = args.length ∧ 12 < n) :
      InvalidIn tables parents ⟨.select ⟨[.expression (.pgScalar (.groupingValue 1) [arg]) alias],src,none,
        [.pgScalar (.grouping .cube n) args],none,false,[]⟩,[],false,[],none,none,[],false⟩ .cubeWidth

private def refuteMaskIn (tables : Catalog) : (fuel : Nat) → (parents : List Frame) → (q : Advanced.Query) →
    Option {issue // InvalidIn tables parents q issue}
  | 0,_,_ => none
  | k+1,parents,q => do
    match eq : q with
    | ⟨.select ⟨[.expression (.pgScalar (.groupingValue n) args) alias],src,none,
        groups,none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      match found : groups,ar : n,xs : args with
      | [.pgScalar (.grouping .cube len) keys],1,[arg] =>
        if limit : len = keys.length ∧ 12 < len then
          let .ok source := checkSource 1024 .basicV37 tables [] [] src | none
          if clean : source.uses = [] then
            if key : localColumn source.scope arg = true then
              if all : keys.all (localColumn source.scope) = true then
                return ⟨.cubeWidth,by
                  rw [eq,found,ar,xs]
                  exact .cube (clean ▸ source.valid) key all limit⟩
      | _,_,_ => pure ()
      let f ← checkFrameIn tables src [.expression (.pgScalar (.groupingValue n) args) alias] groups
      if width : n = args.length then
        match invalid : maskError (f.val :: parents) args with
        | some issue => return ⟨issue,eq.symm ▸ InvalidIn.mask f.property width invalid⟩
        | none => none
      none
    | ⟨.select ⟨[.expression (.scalarQuery child) alias],src,none,groups,none,false,[]⟩,
        [],false,[],none,none,[],false⟩ =>
      let f ← checkFrameIn tables src [.expression (.scalarQuery child) alias] groups
      let fail ← refuteMaskIn tables k (f.val :: parents) child
      return ⟨fail.val,eq.symm ▸ InvalidIn.scalar f.property fail.property⟩
    | _ => none


inductive Result where
  | projected (output : List OutputColumn)
  | explained (output : List ExplainContract.PlanColumn)
  | rejected (error : Issue)

inductive StatementValidIn (tables : Catalog) : Advanced.Statement → Result → Prop where
  | select (valid : ValidIn tables [] q output) : StatementValidIn tables (.query q) (.projected output)
  | explain (options : ExplainContract.OptionsValid opts) (valid : ValidIn tables [] q output) :
      StatementValidIn tables (.explain opts q) (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])
  | invalid (bad : InvalidIn tables [] q error) : StatementValidIn tables (.query q) (.rejected error)
  | invalidExplain (options : ExplainContract.OptionsValid opts) (bad : InvalidIn tables [] q error) :
      StatementValidIn tables (.explain opts q) (.rejected error)

def statementIn? (tables : Catalog) : (stmt : Advanced.Statement) → Option {result // StatementValidIn tables stmt result}
  | .query q => do
    let .ok _ := RenderContract.inspectQuery q | none
    if let some answer := checkIn tables 128 [] q then return ⟨_,.select answer.property⟩
    let failure ← refuteMaskIn tables 128 [] q
    return ⟨_,.invalid failure.property⟩
  | .explain opts q => do
    if optsOK : ExplainContract.OptionsValid opts then
      let .ok _ := RenderContract.inspectQuery q | none
      if let some answer := checkIn tables 128 [] q then return ⟨_,.explain optsOK answer.property⟩
      let failure ← refuteMaskIn tables 128 [] q
      return ⟨_,.invalidExplain optsOK failure.property⟩
    none
  | _ => none

-- The original entry points use the closed table environment.
abbrev FrameValid := FrameValidIn []
abbrev Valid := ValidIn []
abbrev Invalid := InvalidIn []
abbrev StatementValid := StatementValidIn []
abbrev check := checkIn []
abbrev statement? := statementIn? []

end SQLean.GroupingContract
