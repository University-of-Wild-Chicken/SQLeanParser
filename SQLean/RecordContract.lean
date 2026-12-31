import SQLean.ViewContract.Spec
import SQLean.ExplainContract.Spec
import SQLean.SelectContract.Descriptor.Checker
import SQLean.InitialCatalog.Types
import SQLean.InitialCatalog.Routines
import SQLean.PostgresEncoding
import SQLean.RenderContract.Admissibility

/-! Static resolution of transient tuples in PostgreSQL's initial namespace.
A RECORD type identity does not specify a descriptor. Recover the descriptor
from the constructor or the range that produced it. Every source and each
field list has its own independent query derivation. -/
namespace SQLean.RecordContract
open Advanced SelectContract

def profileName := "sqlean-pg16-record-v0.1"

inductive Decision where
  | cstring (name : Name)
  | projected (output : List OutputColumn)
  | rejected (state : String)
  deriving Repr, BEq

structure Obligation where
  inputs : List Advanced.Query
  resolve : List (List OutputColumn) → Option Decision

private def plain (s : Advanced.Select) : Bool :=
  !s.distinct && s.distinctOn.isEmpty && s.having.isNone && s.groupBy.isEmpty

private def simple? (q : Advanced.Query) : Option Advanced.Select := do
  let .select s := q.body | none
  guard (plain s && q.orderBy.isEmpty && !q.recursive && q.locking.isEmpty &&
    q.limit.isNone && q.offset.isNone)
  return s

private def bare? (q : Advanced.Query) : Option Advanced.Select := do
  let s ← simple? q
  guard (q.ctes.isEmpty && s.whereClause.isNone)
  return s

private def isolated? (q : Advanced.Query) : Option (Advanced.Expr × Option Name) := do
  let s ← bare? q
  guard s.source.isNone
  let [.expression e alias] := s.items | none
  return (e,alias)

private def aName (n : Name) := !n.isEmpty && n.utf8ByteSize ≤ 63

private def record := ScalarType.catalogAtom .anonymousRecord

private def relay (q : Advanced.Query) : Obligation :=
  ⟨[q],fun outputs => do
    let [out] := outputs | none
    return .projected out⟩

/-- Untyped string pairs choose text. Unlike a single comparison,
multiple fields must all have a common btree interpretation. -/
private def pattern? (q : Advanced.Query) : Option Obligation := do
  let (.pgScalar (.operatorCall op false) [.row xs,.row ys],alias) ← isolated? q | none
  guard (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"])
  let ordering := ["~<~","~<=~","~>=~","~>~"].contains op.symbol
  guard (ordering || ["~~","!~~","~~*","!~~*"].contains op.symbol)
  guard ((exactOperatorCatalog op.symbol).any (fun f => f.inputs == [.text,.text] && f.output == .bool))
  guard ((xs ++ ys).all (fun e => e matches .literal (.text _)) &&
    xs.length ≤ 1664 && ys.length ≤ 1664)
  let result := if xs.length != ys.length then Decision.rejected "42601"
    else if xs.isEmpty || (!ordering && xs.length > 1) then .rejected "0A000"
    else .projected [⟨alias.getD "?column?",⟨.bool,false⟩,none⟩]
  return ⟨[],fun _ => some result⟩

/-- Expand only single-output, non-ordinal series ranges. The qualified
column introduced by expansion is resolved by the child query proof. -/
private def seriesAliases : Advanced.From → Option (List Name)
  | .rangeFunction (.call path _) (some n) [] false false => do
    guard (builtinName path == some "generate_series" && aName n)
    return [n]
  | .join .cross l r .none
  | .join .cross l r .comma => do
    return (← seriesAliases l) ++ (← seriesAliases r)
  | _ => none

private def expandRow (names : List Name) : Nat → Advanced.Expr → Advanced.Expr
  | 0,e => e
  | fuel+1,.array xs => .array (xs.map (expandRow names fuel))
  | fuel+1,.row xs => .row (xs.map fun e => match e with
    | .pgScalar (.recordStar [n]) [] => if names.contains n then .column (some n) n else e
    | _ => expandRow names fuel e)
  | _,e => e

private def expandSeries? (q : Advanced.Query) : Option Advanced.Query := do
  let .select s := q.body | none
  let names ← seriesAliases (← s.source)
  guard (decide names.Nodup)
  let items := s.items.map fun item => match item with
    | .expression e alias => Advanced.SelectItem.expression (expandRow names 128 e) alias
    | _ => item
  guard (items != s.items)
  return {q with body := .select {s with items}}

/-- A single, zero-input, composite-valued SRF in the projection has
the same field types as the corresponding range function. Only its own
declared OUT attributes participate, never a function-style fallback. -/
private def expandFunction? (q : Advanced.Query) : Option Advanced.Query := do
  let (e,alias) ← isolated? q
  let (path,field) ← match e with
    | .fieldSelect (.call path []) n => some (path,some n)
    | .pgScalar .expressionStar [.call path []] => some (path,none)
    | _ => none
  let name ← builtinName path
  let fact ← stockTableFunction? name []
  let .composite columns := fact.result | none
  let item ← match field with
    | none => do
      guard alias.isNone
      pure (Advanced.SelectItem.all none)
    | some n => do
      guard ((columns.filter (·.name == n)).length == 1)
      pure (.expression (.column none n) alias)
  let source := From.rangeFunction (.call path []) none [] false false
  return {body := .select {items := [item],source := some source}}

private def expand? (q : Advanced.Query) : Option Obligation := do
  if let some inner := expandFunction? q <|> expandSeries? q then return relay inner
  let .select s := q.body | none
  let some (.derived child name cols false) := s.source | none
  let inner ← expandFunction? child <|> expandSeries? child
  return relay {q with body := .select {s with source := some (.derived inner name cols false)}}

/-- Aggregate children require their own query scope. A scalar sublink
must have exactly one column, even when wrapped by ROW. -/
private def jsonScalar? (q : Advanced.Query) : Option Obligation := do
  let (.call path (.row [.scalarQuery child] :: rest),alias) ← isolated? q | none
  guard (builtinName path == some "row_to_json" &&
    (rest.isEmpty || (rest matches [.literal (.bool _)])))
  return ⟨[child],fun outputs => do
    let [[_]] := outputs | none
    return .projected [⟨alias.getD "row_to_json",⟨.json,false⟩,none⟩]⟩

/-- Function notation can denote a tuple attribute. Refute a call
only when the complete range descriptor excludes that attribute, the
argument binds as a whole row, and neither a routine nor a cast exists. -/
private def absent? (q : Advanced.Query) : Option Obligation := do
  let s ← bare? q
  let [.expression (.call [name] [.column none n none]) _] := s.items | none
  let some (.derived _ alias _ false) := s.source | none
  guard (aName name && alias == n && aName n &&
    !InitialCatalog.routineNames.contains name && !InitialCatalog.catalogNames.contains name)
  return ⟨[{body := .select {items := [.all none],source := s.source}}],fun outputs => do
    let [fields] := outputs | none
    guard (fields.all (fun c => aName c.name && c.name != n && c.name != name))
    return .rejected "42883"⟩

/-- Scopes with a single anonymous row column. The field query is a
separate witness for the row's descriptor, not the expression result. -/
private structure Slot where
  fields : Advanced.Query

private def concreteField : Advanced.Expr → Bool
  | .literal (.int _) | .literal (.bool _) | .decimal _ => true
  | .cast (.literal _) _ | .cast .null _ => true
  | _ => false

private def constructor? (fields : List Advanced.Expr) : Option Slot := do
  guard (!fields.isEmpty && fields.length ≤ 1664 && fields.all concreteField)
  let items := fields.zipIdx.map fun (e,i) =>
    Advanced.SelectItem.expression e (some ("f" ++ toString (i+1)))
  return ⟨{body := .select {items}}⟩

private def producer? (env : List (Name × Slot)) (q : Advanced.Query) : Option Slot := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && plain s && s.whereClause.isNone)
  match s.items, s.source with
  | [.expression (.row fields) _], none => constructor? fields
  | [.expression (.column none n none) _], some (.derived sub alias names false) =>
    guard (n == alias && aName n && (sub.body matches .values _))
    -- If a scalar column shadows the relation alias, the enclosing
    -- source proof must not mistake its RECORD OID for the range type.
    guard (!names.contains n && !n.startsWith "column")
    return ⟨{body := .select {items := [.all none],source := s.source}}⟩
  | [.all none none], some (.table name _ _ none) => env.lookup name
  | _,_ => none

private def oneSource? (env : List (Name × Slot)) : Advanced.From → Option Slot
  | .derived q _ _ false | .derivedAnonymous q false => producer? env q
  | .table name _ _ none => env.lookup name
  | _ => none

private def cteDescriptors (ctes : List Advanced.CTE) : Option (List (Name × Slot)) := do
  let mut env : List (Name × Slot) := []
  for cte in ctes do
    guard (cte.options.search.isNone && cte.options.cycle.isNone && aName cte.name)
    let slot ← producer? env cte.query
    env := (cte.name,slot) :: env
  return env

private abbrev Fields := List (Name × List OutputColumn)

private def field? (env : Fields) : Advanced.Expr → Option OutputColumn
  | .fieldSelect (.column none n none) field => do
    let fields ← env.lookup n
    let [c] := fields.filter (·.name == field) | none
    return c
  | _ => none

private def intField? (env : Fields) (e : Advanced.Expr) : Bool :=
  (field? env e).any (fun c => [ScalarType.smallInt,.int32,.int64].contains c.type.base)

private def joined (env : Fields) : Option Advanced.Expr → Bool
  | none => true
  | some (.binary .eq l r) => intField? env l && intField? env r
  | _ => false

/-- Correlated scalar predicate with a one-column derived source. The
non-lateral subquery has no sibling range at this level and the innermost
SELECT reads exactly the renamed local column. -/
private def predicate? (env : Fields) (e : Advanced.Expr) : Option Unit := do
  let .isNull (.scalarQuery child) _ := e | none
  let s ← simple? child
  guard (child.ctes.isEmpty && s.items == [.all none])
  let some (.derived inner _ [] false) := s.source | none
  let (.column none outer none,alias) ← isolated? inner | none
  let fields ← env.lookup outer
  let localName := alias.getD outer
  guard (aName localName)
  let some (.scalarQuery condition) := s.whereClause | none
  let (.binary op left (.literal (.int value)),_) ← isolated? condition | none
  guard ([BinOp.lt,.le,.gt,.ge,.eq,.ne].contains op && value ≤ 2147483647 &&
    intField? [(localName,fields)] left)

private def projection? (env : Fields) (items : List Advanced.SelectItem) : Option Decision := do
  let mut out : List OutputColumn := []
  for item in items do
    match item with
    | .expression (.fieldSelect (.column none n none) field) alias =>
      let fields ← env.lookup n
      guard (aName field && alias.all aName)
      match fields.filter (·.name == field) with
      | [c] => out := out ++ [{c with name := alias.getD field}]
      | [] =>
        guard (!InitialCatalog.routineNames.contains field)
        return .rejected "42703"
      | _ => return .rejected "42702"
    | .expression (.pgScalar .expressionStar [.column none n none]) none =>
      out := out ++ (← env.lookup n)
    | _ => none
  guard (!out.isEmpty && out.length ≤ 1664)
  return .projected out

private def bound? (q : Advanced.Query) : Option Obligation := do
  let s ← simple? q
  guard (s.whereClause.isSome || s.items.all fun item => match item with
    | .expression (.fieldSelect ..) _ | .expression (.pgScalar .expressionStar _) none => true
    | _ => false)
  let env ← cteDescriptors q.ctes
  let source ← s.source
  let (base,slots,onExpr) ← match source with
    | .join .inner l r (.on cond) => do
      let a ← oneSource? env l
      let b ← oneSource? env r
      pure (From.join .inner l r (.on (.literal (.bool true))),[a,b],some cond)
    | _ => do pure (source,[← oneSource? env source],none)
  let witness := {q with body := .select {items := [.all none],source := some base}}
  let correlated := s.whereClause.isSome && !(s.whereClause matches some (.literal (.bool _)))
  let rest := if correlated then [{q with body := .select {s with whereClause := none}}] else []
  return ⟨witness :: slots.map (·.fields) ++ rest,fun outputs => do
    let columns :: descriptors := outputs | none
    guard (columns.length == slots.length &&
      columns.all (fun c => c.type.base == record && !c.type.nullable && aName c.name) &&
      decide (columns.map (·.name)).Nodup)
    let fields := (columns.map (·.name)).zip descriptors
    guard (joined fields onExpr)
    if correlated then
      let _ ← predicate? fields (← s.whereClause)
      let [target] := descriptors.drop slots.length | none
      return .projected target
    projection? fields s.items⟩

/-- An explicit range name denotes the row only after ordinary column
resolution fails. The independent source derivation supplies the final
column aliases (including partial alias lists) and their collations. -/
private def range? (q : Advanced.Query) : Option Obligation := do
  let s ← simple? q
  let n ← match s.source with
    | some (.derived _ n _ false) => some n
    | some (.table table alias _ none) => do
      guard (q.ctes.any (·.name == table))
      pure (alias.getD table)
    | _ => none
  guard (aName n && s.items.all fun item => match item with
    | .expression (.fieldSelect (.column none name none) _) _
    | .expression (.pgScalar .expressionStar [.column none name none]) none => n == name
    | _ => false)
  let source := {q with body := .select {s with items := [.all none]}}
  return ⟨[source],fun outputs => do
    let [fields] := outputs | none
    guard (fields.all (fun c => aName c.name && c.name != n))
    projection? [(n,fields)] s.items⟩

/-- An attribute outside the f1, f2, ... family may instead name a
one-argument function. Check the rewritten call and preserve its label. -/
private def functionField? (q : Advanced.Query) : Option Obligation := do
  let (.fieldSelect (.row fields) name,alias) ← isolated? q | none
  guard (["row_to_json","to_json","to_jsonb","pg_typeof"].contains name)
  return relay {body := .select {items := [.expression (.call [name] [.row fields]) alias]}}

private def directStar? (q : Advanced.Query) : Option Obligation := do
  let (.pgScalar .expressionStar [.row fields],none) ← isolated? q | none
  return relay (← constructor? fields).fields

/-- Both operands have type RECORD. A typed null is a scalar, so
record_eq is applicable and the comparison is a non-nullable Boolean.
The constructor itself still needs a derivation for all its arguments. -/
private def distinctRecordNull? (q : Advanced.Query) : Option Obligation := do
  let (.distinctFrom a b _,alias) ← isolated? q | none
  let (fields,target) ← match a,b with
    | .row fields,.cast .null target | .cast .null target,.row fields => some (fields,target)
    | _,_ => none
  guard (recordTarget target && !target.name.isArray && target.modifiers.isEmpty && alias.all aName)
  return ⟨[{body := .select {items := [.expression (.row fields) none]}}], fun outputs => do
    let [[arg]] := outputs | none
    guard (arg.type.base == record)
    return .projected [⟨alias.getD "?column?",⟨.bool,false⟩,none⟩]⟩


/-- A top-level SELECT alias is an output label. Without ORDER BY,
DISTINCT or grouping it cannot be an input to a later name lookup at
this query level. PostgreSQL clips this label on a UTF-8 boundary.
Require every nested identifier to be representable before deriving
field provenance, including aliases inside subqueries and CTEs. -/
private def labels? (q : Advanced.Query) : Option Advanced.Query := do
  let normalized := match q.body with
    | .select s =>
      if plain s && q.orderBy.isEmpty then
        let items := s.items.map fun item => match item with
          | .expression e name => Advanced.SelectItem.expression e (name.map PostgresEncoding.clipName)
          | _ => item
        {q with body := .select {s with items}}
      else q
    | _ => q
  let .ok _ := RenderContract.inspectQuery normalized | none
  return normalized

/-! Closed expressions over literal row constructors. The descriptors below
are checked independently, including nested rows and explicit casts. A
constructor supplies field expressions to IN and BETWEEN, but a nested row
field remains a single RECORD operand when looking up its operator. -/
namespace Closed

private def literal : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.literal (.int _) | _+1,.literal (.bool _) | _+1,.literal (.text _) | _+1,.null => true
  | _+1,.collate (.literal (.text _)) _ => true
  | _+1,.cast e t => (e matches .literal _ | .null) && t.modifiers.isEmpty &&
      (concreteType t).any (fun ty => [ScalarType.smallInt,.int32,.int64,.bool,.text,.json,.jsonb].contains ty)
  | k+1,.array xs => !xs.isEmpty && xs.all (literal k)
  | k+1,.row xs => xs.length ≤ 1664 && xs.all (literal k)
  | _,_ => false

private def projected (xs : List Advanced.Expr) : Advanced.Query :=
  {body := .select {items := xs.map fun e => .expression e none}}

private def fields : Advanced.Expr → List Advanced.Expr
  | .row xs => xs
  | e => [e]

private structure Argument where
  expr : Advanced.Expr
  input : ScalarInput

private def argument (e : Advanced.Expr) (column : OutputColumn) : Argument :=
  -- SELECT would resolve top-level UNKNOWN to TEXT. Operators run before
  -- that step and distinguish an untyped SQL NULL from a string literal.
  ⟨e,if e == .null then .unknown true else scalarInput e (some column.type)⟩

private def typedArgument (e : Advanced.Expr) (cols : List OutputColumn) : Option Argument := do
  if rowConstructor e then return ⟨e,.known ⟨record,false⟩⟩
  let [c] := cols | none
  return argument e c

private def covered : ScalarType → Bool
  | .smallInt | .int32 | .int64 | .text | .bool | .json | .jsonb
  | .catalogAtom .anonymousRecord | .array .int32 | .array (.catalogAtom .anonymousRecord) => true
  | _ => false

/-- A bare non-null unknown input to record_in lacks a typmod. An
untyped NULL never invokes that input function. The negative lookup is
confined to a finite set of stock type families. -/
private def compareField (op : Advanced.ComparisonOp) (multi : Bool) (a b : Argument) :
    LiteralInput.Outcome := Id.run do
  let x := a.input
  let y := b.input
  unless x.base.all covered && y.base.all covered do return .outside
  if (x.base == some record && y == .unknown false) ||
      (y.base == some record && x == .unknown false) then return .refused "0A000"
  if (x.base == some record.asArray && y == .unknown false) ||
      (y.base == some record.asArray && x == .unknown false) then return .outside
  let some selected := comparisonOverload op x y | return .refused "42883"
  unless selected.output == .bool && (!multi || rowBtreeCompatible selected) do return .outside
  let inputs := comparisonLiteralInputs selected.inputs false (functionStringLiteral a.expr)
    (functionStringLiteral b.expr)
  if inputs == .accepted then
    -- Conflicting explicit collations have a separate pass, after all
    -- operators have been resolved. Do not reorder that error.
    if let .collate _ n := a.expr then
      if let .collate _ m := b.expr then
        if n != m then return .outside
  return inputs

private def pair (op : Advanced.ComparisonOp) (left right : Advanced.Expr)
    (xs ys : List OutputColumn) : LiteralInput.Outcome := Id.run do
  if let .row ls := left then
    if let .row rs := right then
      if ls.length != rs.length then return .refused "42601"
      if ls.isEmpty then return .refused "0A000"
      unless ls.length == xs.length && rs.length == ys.length do return .outside
      for ((l,x),(r,y)) in (ls.zip xs).zip (rs.zip ys) do
        let result := compareField op (ls.length > 1) (argument l x) (argument r y)
        if result != .accepted then return result
      return .accepted
  let some a := typedArgument left xs | return .outside
  let some b := typedArgument right ys | return .outside
  return compareField op false a b

/-- PostgreSQL excludes RECORD from the common-array optimization for
IN. Each right-hand member must pass its own comparison. BETWEEN checks
the lower comparison first, then the upper comparison. -/
private def chain (head : Advanced.Expr) (tail : List (Advanced.ComparisonOp × Advanced.Expr))
    (alias : Option Name) : Option Obligation := do
  let operands := head :: tail.map Prod.snd
  guard (!tail.isEmpty && operands.all (literal 64) && operands.any rowConstructor)
  return ⟨operands.map (projected ∘ fields),fun descriptors => do
    let xs :: rest := descriptors | none
    guard (rest.length == tail.length)
    for ((op,e),ys) in tail.zip rest do
      match pair op head e xs ys with
      | .accepted => pure ()
      | .refused code => return .rejected code
      | .outside => none
    return .projected [⟨alias.getD "?column?",⟨.bool,true⟩,none⟩]⟩

private def compares (e : Advanced.Expr) (alias : Option Name) : Option Obligation := do
  match e with
  | .inList head tail | .unary .not (.inList head tail) =>
    guard (rowConstructor head)
    chain head (tail.map fun x => (.eq,x)) alias
  | .between head lo hi neg =>
    if neg then chain head [(.lt,lo),(.gt,hi)] alias else chain head [(.ge,lo),(.le,hi)] alias
  | .binary op a b =>
    guard (rowConstructor a != rowConstructor b)
    chain a [(← rowComparisonOperator op,b)] alias
  | .distinctFrom a b _ =>
    guard (rowConstructor a != rowConstructor b && a != .null && b != .null)
    chain a [(.eq,b)] alias
  | _ => none

/-- In the fresh namespace ARRAY_POSITION must reconcile an
anycompatiblearray and an anycompatible value. A record array has element
OID 2249. An already typed scalar from another category has no matching
overload. An unknown text input instead encounters record_in. -/
private def position (path : List Name) (xs : List Advanced.Expr) (needle : Advanced.Expr)
    (rest : List Advanced.Expr) :
    Option Obligation := do
  guard (builtinName path == some "array_position" && !xs.isEmpty &&
    xs.all rowConstructor && xs.all (literal 64) && literal 64 needle)
  guard (rest.isEmpty || (rest matches [.literal (.int _)]))
  return ⟨[projected ([.array xs,needle] ++ rest)],fun descriptors => do
    let [arrayCol :: value :: start] := descriptors | none
    guard (start.all (·.type.base == .int32))
    guard (arrayCol.type.base == record.asArray)
    let input := (argument needle value).input
    if input == .unknown false then return .rejected "0A000"
    let ty ← input.base
    guard (covered ty && ty != record)
    return .rejected "42883"⟩

/-- The legacy boolean argument belongs only to the JSON variants. Arity
and overload selection precede conversion of an unknown document literal.
The same rule applies to a set-returning call in the target list. -/
private def populate (path : List Name) (row doc flag : Advanced.Expr) : Option Obligation := do
  let name ← builtinName path
  guard (["json_populate_record","jsonb_populate_record","json_populate_recordset",
    "jsonb_populate_recordset"].contains name)
  let base := match row with
    | .cast .null t => recordTarget t && !t.name.isArray && t.modifiers.isEmpty
    | _ => rowConstructor row && literal 64 row
  guard (base && literal 64 doc && (flag matches .literal (.bool _)))
  return ⟨[projected [row,doc,flag]],fun descriptors => do
    let [[first,second,third]] := descriptors | none
    guard (first.type.base == record && third.type.base == .bool)
    let document := (argument doc second).input
    guard (document.base.all (fun ty => [ScalarType.text,.json,.jsonb].contains ty))
    if (populateRecordSignature name [.known first.type,document,.known third.type]).isNone then
      return .rejected "42883"
    let text ← functionStringLiteral doc
    let .refused state := LiteralInput.classify .json text | none
    return .rejected state⟩

/-- Field selection is tried before one-argument function lookup.
record_out returns the output-only pseudo-type CSTRING. An UNKNOWN
FieldSelect cannot be relabeled as a top-level unknown Const by
resolveTargetListUnknowns, which raises XX000 in PostgreSQL 16.15. -/
private def field (xs : List Advanced.Expr) (name : Name) (alias : Option Name) : Option Obligation := do
  guard (literal 64 (.row xs))
  if name == "record_out" then
    return ⟨[projected [.row xs]],fun descriptors => do
      let [[row]] := descriptors | none
      guard (row.type.base == record)
      return .cstring (alias.getD name)⟩
  let (expr,_) ← xs.zipIdx.find? (fun entry => name == "f" ++ toString (entry.2+1))
  guard (expr == .null || (functionStringLiteral expr).isSome)
  return ⟨[projected [.row xs]],fun descriptors => do
    let [[row]] := descriptors | none
    guard (row.type.base == record)
    return .rejected "XX000"⟩

private def castFields : Advanced.Expr → Option (List Advanced.Expr)
  | .cast (.row xs) t => do
    guard (recordTarget t && !t.name.isArray && t.modifiers.isEmpty && literal 64 (.row xs))
    return xs
  | _ => none

/-- An identity cast preserves a transformed RowExpr. A sublink uses
its field list against the child's target entries, whose top-level unknown
constants have already become TEXT. A child RECORD column stays a single
column even if its own expression is a row constructor. -/
private def sublink (left : Advanced.Expr) (op : Advanced.ComparisonOp)
    (child : Advanced.Query) (alias : Option Name) : Option Obligation := do
  let xs ← castFields left
  let s ← bare? child
  guard (s.source.isNone && s.items.all fun
    | .expression e _ => literal 64 e && !(e matches .collate ..)
    | _ => false)
  return ⟨[projected [left],projected xs,child],fun descriptors => do
    let [[arg],ls,rs] := descriptors | none
    guard (arg.type.base == record && ls.length == xs.length)
    if ls.length != rs.length then return .rejected "42601"
    if ls.isEmpty then return .rejected "0A000"
    for ((x,l),r) in (xs.zip ls).zip rs do
      let output : Argument := ⟨.column none r.name,.known r.type⟩
      match compareField op (ls.length > 1) (argument x l) output with
      | .accepted => pure ()
      | .refused code => return .rejected code
      | .outside => none
    return .projected [⟨alias.getD "?column?",⟨.bool,true⟩,none⟩]⟩

private def castDistinct (a b : Advanced.Expr) : Option Obligation := do
  let xs ← castFields a
  let ys ← castFields b
  guard (xs.length != ys.length)
  return ⟨[projected [a,b]],fun descriptors => do
    let [[l,r]] := descriptors | none
    guard (l.type.base == record && r.type.base == record)
    return .rejected "42601"⟩

/-- An output column of the same name shadows the range. For an
anonymous record recover the sole producer's fields. For an ordinary
scalar, rule out an applicable stock function before refuting selection. -/
private def shadow (q : Advanced.Query) : Option Obligation := do
  let s ← bare? q
  let [.expression (.fieldSelect (.column none name none) attr) alias] := s.items | none
  let some (.derived child _ _ false) := s.source | none
  guard (aName name && aName attr && alias.all aName)
  let relation := {q with body := .select {s with items := [.all none]}}
  if let .values rows := child.body then
    guard (child == {body := .values rows} && rows.all (fun row => row.all (literal 64)) &&
      !InitialCatalog.routineNames.contains attr && !InitialCatalog.catalogNames.contains attr)
    return ⟨[relation],fun descriptors => do
      let [[col]] := descriptors | none
      guard (col.name == name && covered col.type.base && col.type.base != record)
      return .rejected "42809"⟩
  let (.row xs,_) ← isolated? child | none
  let fallback ← field xs attr alias
  guard (attr != "record_out")
  return ⟨relation :: fallback.inputs,fun descriptors => do
    let [col] :: more := descriptors | none
    guard (col.name == name && col.type.base == record)
    fallback.resolve more⟩

private def isolated (q : Advanced.Query) : Option Obligation := do
  let (e,alias) ← isolated? q
  guard (alias.all aName)
  match e with
  | .fieldSelect (.row xs) name => field xs name alias
  | .inQuery left child => sublink left .eq child alias
  | .quantifiedQuery op _ left child => sublink left op child alias
  | .distinctFrom a b _ => castDistinct a b <|> compares e alias
  | .call path [.row xs] =>
    guard (builtinName path == some "record_out")
    field xs "record_out" alias
  | .call path (.array xs :: needle :: rest) => position path xs needle rest
  | .call path [row,doc,flag] => populate path row doc flag
  | .coalesce [a,b] =>
    guard (literal 64 a && literal 64 b && ((rowConstructor a && (functionStringLiteral b).isSome) ||
      (rowConstructor b && (functionStringLiteral a).isSome)))
    return ⟨[projected [a,b]],fun _ => some (.rejected "0A000")⟩
  | _ => compares e alias

/-- A single VALUES CTE has no dependencies here. A derived range with
the identical alias and column names gives the same resolution of the
aggregate's whole-row argument. Check both the CTE binding and the
aggregate on the derived relation. -/
private def cteAggregate (q : Advanced.Query) : Option Obligation := do
  let s ← simple? q
  let [cte] := q.ctes | none
  let .values rows := cte.query.body | none
  guard (cte.query == {body := .values rows} && cte.options == {} &&
    !rows.isEmpty && rows.all fun row => !row.isEmpty && row.all (literal 64))
  let some (.table table alias [] none) := s.source | none
  let n := alias.getD table
  guard (s.whereClause.isNone && cte.name == table && aName n && aName table)
  let [.expression e _] := s.items | none
  let call := match e with
    | .call path [arg,.literal (.bool _)] =>
      if builtinName path == some "array_to_json" then arg else e
    | _ => e
  let .call path [.column none col none] := call | none
  guard (n == col && (builtinName path).any (fun f => ["array_agg","json_agg","jsonb_agg"].contains f))
  let source := {q with body := .select {s with items := [.all none]}}
  let replacement := Advanced.From.derived cte.query n cte.columns false
  let aggregate : Advanced.Query := {body := .select {s with source := some replacement}}
  return ⟨[source,aggregate],fun descriptors => do
    let [cols,out] := descriptors | none
    guard (!cols.any (·.name == n))
    return .projected out⟩

def prepare? (q : Advanced.Query) : Option Obligation := do
  let q ← labels? q
  isolated q <|> cteAggregate q <|> shadow q

end Closed

def prepare (q : Advanced.Query) : Option Obligation := do
  let q ← labels? q
  pattern? q <|> directStar? q <|> expand? q <|> functionField? q <|>
    jsonScalar? q <|> distinctRecordNull? q <|> absent? q <|> bound? q <|> range? q

inductive Inputs : List Advanced.Query → List (List OutputColumn) → Prop where
  | nil : Inputs [] []
  | cons (head : Descriptor.Valid .basicV37 [] [] q cols) (tail : Inputs qs rest) :
    Inputs (q :: qs) (cols :: rest)

inductive Valid (q : Advanced.Query) : Decision → Prop where
  | derived (plan : prepare q = some obligation) (children : Inputs obligation.inputs descriptors)
      (resolved : obligation.resolve descriptors = some result) : Valid q result
  | closed (plan : Closed.prepare? q = some obligation) (children : Inputs obligation.inputs descriptors)
      (resolved : obligation.resolve descriptors = some result) : Valid q result

private def children? : (qs : List Advanced.Query) → Option {out // Inputs qs out}
  | [] => some ⟨[],.nil⟩
  | q :: qs => do
    let .ok c := Descriptor.check .basicV37 [] [] q 1024 | none
    let tail ← children? qs
    return ⟨c.output :: tail.val, .cons c.valid tail.property⟩

def check (q : Advanced.Query) : Option {result // Valid q result} := do
  match plan : prepare q with
  | none => none
  | some obligation =>
    let children ← children? obligation.inputs
    match resolved : obligation.resolve children.val with
    | none => none
    | some result => return ⟨result,.derived plan children.property resolved⟩

private def checkClosed (q : Advanced.Query) : Option {result // Valid q result} := do
  match plan : Closed.prepare? q with
  | none => none
  | some obligation =>
    let children ← children? obligation.inputs
    match resolved : obligation.resolve children.val with
    | none => none
    | some result => return ⟨result,.closed plan children.property resolved⟩

inductive Result where
  | cstring (name : Name)
  | projected (output : List OutputColumn)
  | rejected (state : String)
  | explained (output : List ExplainContract.PlanColumn)
  | view (target : ViewContract.ViewName) (columns : List OutputColumn)

/-- The view judgment is confined to the initially empty public schema.
The persistent column rule excludes RECORD and RECORD[] themselves. -/
inductive StatementValid : Advanced.Statement → Result → Prop where
  | query (tree : Valid q (.projected out)) :
      StatementValid (.query q) (.projected out)
  | cstring (tree : Valid q (.cstring n)) :
      StatementValid (.query q) (.cstring n)
  | rejected (tree : Valid q (.rejected state)) :
      StatementValid (.query q) (.rejected state)
  | explain (options : ExplainContract.OptionsValid opts) (tree : Valid q (.projected out)) :
      StatementValid (.explain opts q)
        (.explained [⟨"QUERY PLAN",ExplainContract.resultType opts,false⟩])
  | view {ns : Option Name} (schema : ns.getD "public" = "public")
      (ordinary : ViewContract.ordinaryName (ViewContract.target ns name) = true)
      (tree : Valid q (.projected out)) (descriptor : ViewContract.ColumnsValid aliases out) :
      StatementValid (.view (.create ns name aliases q))
        (.view (ViewContract.target ns name) (ViewContract.viewColumns aliases out))

def closedStatement? : (statement : Advanced.Statement) → Option {result // StatementValid statement result}
  | .query q => do
    match ← checkClosed q with
    | ⟨.cstring _,proof⟩ => return ⟨_,.cstring proof⟩
    | ⟨.projected _,proof⟩ => return ⟨_,.query proof⟩
    | ⟨.rejected _,proof⟩ => return ⟨_,.rejected proof⟩
  | _ => none

def statement? : (statement : Advanced.Statement) → Option {result // StatementValid statement result}
  | .query q => do
    match ← check q with
    | ⟨.cstring _,proof⟩ => return ⟨_,.cstring proof⟩
    | ⟨.projected _,proof⟩ => return ⟨_,.query proof⟩
    | ⟨.rejected _,proof⟩ => return ⟨_,.rejected proof⟩
  | .explain opts q => do
    if options : ExplainContract.OptionsValid opts then
      let ⟨.projected _,proof⟩ ← check q | none
      return ⟨_,.explain options proof⟩
    none
  | .view (.create ns name aliases q) => do
    if schema : ns.getD "public" = "public" then
      if ordinary : ViewContract.ordinaryName (ViewContract.target ns name) then
        let ⟨.projected out,proof⟩ ← check q | none
        if fields : ViewContract.ColumnsValid aliases out then
          return ⟨_,.view schema ordinary proof fields⟩
    none
  | _ => none

end SQLean.RecordContract
