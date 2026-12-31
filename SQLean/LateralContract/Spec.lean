import SQLean.AggregateContract.Spec
import SQLean.SetReturningContract.Spec
import SQLean.ExplainContract.Spec

/-! Typed lexical scopes for LATERAL and correlated SELECT.
A FROM item receives two different environments. The preceding sources of
this SELECT are on one lexical level. Enclosing SELECTs have separate levels.
A derived source without LATERAL cannot see its siblings, but may still refer
to enclosing levels. Function arguments receive implicit LATERAL visibility.
Named relations require ordinary source derivations in the same catalog
at every nesting depth. The original closed judgment uses an empty list.

The query rule is stratified by nesting depth. Each expression checker can
ask only for a child derivation at the preceding depth. No typing rule uses
the outcome of the executable query checker as a premise. -/

namespace SQLean.LateralContract
open Advanced SelectContract
open CorrelatedContract (overlay agrees)

def profileName := "sqlean-pg16-lateral-v0.1"
abbrev Levels := List SelectContract.Scope
abbrev Judgment := Levels → Advanced.Query → List OutputColumn → List PendingColumn → Prop

def children (prior : Judgment) (levels : Levels) : SubqueryJudgment :=
  fun _ child output uses => uses = [] ∧ ∃ pending, prior levels child output pending

def derivedLevels (lateral : Bool) (preceding : SelectContract.Scope) (parents : Levels) : Levels :=
  if lateral then preceding :: parents else parents

/-- An ON expression can see both children and enclosing SELECTs, independently
of whether the right child could use the left child's bindings. -/
def onLevels (l r : SelectContract.Scope) (parents : Levels) := (l ++ r) :: parents

def seesLeft : JoinKind → Bool
  | .cross | .inner | .left => true
  | _ => false

def rightScope (kind : JoinKind) (preceding lhs : SelectContract.Scope) : SelectContract.Scope :=
  if seesLeft kind then preceding ++ lhs else preceding

/-- The right side of a RIGHT/FULL join may not use the left range. Omitting
a forbidden binding would silently reveal another outer binding with the
same name. Require disjoint visible names before using that omission. -/
def rightSafe (kind : JoinKind) (preceding lhs : SelectContract.Scope) (parents : Levels) : Bool :=
  seesLeft kind ||
    let visible := overlay (preceding :: parents)
    decide (JoinAliasesDistinct lhs visible) &&
      lhs.output.all fun col => !visible.output.any (·.name == col.name)

theorem nonlateral_ignores_sibling (prior : SelectContract.Scope) (parents : Levels) :
    derivedLevels false prior parents = parents := rfl

theorem full_join_excludes_left (prior lhs : SelectContract.Scope) :
    rightScope .full prior lhs = prior := rfl

def normalized (n : Name) : Bool := !n.isEmpty && n.utf8ByteSize < 64

/-- Only explicitly bound attributes enter this fragment. In particular a
failed lookup may not fall back to an identically named whole row. -/
def boundColumn (levels : Levels) (q : Option Name) (n : Name) : Bool :=
  normalized n && q.all normalized && agrees levels q n none &&
    ((overlay levels).columns q |>.filter (·.name == n)).length == 1

def scalar (levels : Levels) (links : Bool) : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | k+1, e =>
    match e with
    | .column q n none => boundColumn levels q n
    | .literal _ | .decimal _ | .null => true
    | .binary _ l r | .concat l r | .distinctFrom l r _ => scalar levels links k l && scalar levels links k r
    | .unary _ arg | .cast arg _ | .isNull arg _ => scalar levels links k arg
    | .array args | .coalesce args | .least args | .greatest args => args.all (scalar levels links k)
    | .call path args =>
      (builtinName path).any (fun n => ["width_bucket","now","random"].contains n) && args.all (scalar levels links k)
    | .scalarQuery _ | .arrayQuery _ => links
    | _ => false

def safeItems (scope : SelectContract.Scope) (parents : Levels) (items : List Advanced.SelectItem) :=
  !items.isEmpty && items.all fun item => match item with
    | .all none none => wildcardBound scope none none
    | .all (some n) none => normalized n && wildcardBound (overlay (scope :: parents)) (some n) none
    | .expression e alias => alias.all normalized && scalar (scope :: parents) true 256 e
    | _ => false

def safeOrders (levels : Levels) (grouped : Bool) (out : List OutputColumn)
    (orders : List Advanced.OrderBy) := orders.all fun order =>
  match order.expr with
  | .literal (.int _) => true
  | .column q n none => !grouped && ((q.isNone && out.any (·.name == n)) || boundColumn levels q n)
  | _ => false

/-- PostgreSQL binds a reference in LIMIT/OFFSET before it rejects Vars
belonging to the same query. Check both real and outer bindings and require
that no local match is skipped. -/
def outerCount (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .literal (.int _) | .null => true
  | .column none n none => !scope.output.any (·.name == n)
  | .column (some q) _ none => (scope.matchingRelations q).isEmpty
  | .binary _ l r => outerCount scope l && outerCount scope r
  | .unary _ x => outerCount scope x
  | _ => false

inductive Count (scope : SelectContract.Scope) (parents : Levels) : Option Advanced.Expr → Prop where
  | none : Count scope parents none
  | some (outer : outerCount scope e = true) (safe : scalar parents false 256 e = true)
      (typed : ExprValid [] (overlay parents) e t [])
      (collation : ExprCollationValid .basicV37 [] (overlay parents) e t c)
      (coercion : RowCountCoercion t) : Count scope parents (some e)

/-- A grouped reference must belong to this source. Requiring at least
one local attribute inside a nonconstant aggregate prevents PostgreSQL
from assigning an outer-only aggregate to the wrong query level. -/
def localAttribute (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .column q n none => boundColumn [scope] q n
  | _ => false

def hasLocal (scope : SelectContract.Scope) : Advanced.Expr → Bool
  | .binary _ l r => hasLocal scope l || hasLocal scope r
  | .unary _ e | .cast e _ => hasLocal scope e
  | e => localAttribute scope e

def groupSafe (scope : SelectContract.Scope) (parents : Levels)
    (keys : List Advanced.Expr) (items : List Advanced.SelectItem) : Bool :=
  !items.isEmpty && keys.all (localAttribute scope) &&
    items.all fun item => match item with
      | .expression .countAll alias
      | .expression (.binary _ .countAll (.literal (.int _))) alias => alias.all normalized
      | .expression (.aggregate _ arg _) alias =>
        alias.all normalized && scalar (scope :: parents) false 256 arg && hasLocal scope arg
      | .expression e alias => !keys.isEmpty && alias.all normalized && localAttribute scope e
      | _ => false

/-- Repeated grouping sets consisting of a single positional key. Every set
contains that key, so no additional null extension is needed. -/
def positionalGroups (scope : SelectContract.Scope) (items : List Advanced.SelectItem)
    (groups : List Advanced.Expr) (out : List OutputColumn) : Bool := Id.run do
  let [.expression e _] := items | return false
  let [.pgScalar (.grouping .sets arity) args] := groups | return false
  let [column] := out | return false
  return localAttribute scope e && column.type.base.orderable && !column.type.base.collatable &&
    arity == args.length && arity > 0 && arity ≤ 4096 && args.all (· == .literal (.int 1))

inductive Targets (prior : Judgment) (scope : SelectContract.Scope) (parents : Levels) :
    List Advanced.SelectItem → List Advanced.Expr → List OutputColumn → List PendingColumn → Prop where
  | simple (safe : safeItems scope parents items = true)
      (typed : ItemsValidCore (children prior (scope :: parents)) .basicV37 [] []
        (overlay (scope :: parents)) items out [])
      (pending : ItemsInputValidCore (children prior (scope :: parents)) .basicV37 [] []
        (overlay (scope :: parents)) items inputs [])
      (shape : groups = [] ∨ positionalGroups scope items groups out = true) :
      Targets prior scope parents items groups out inputs
  | grouped (safe : groupSafe scope parents groups items = true)
      (keys : AggregateContract.GroupKeys .basicV37 [] [] (overlay (scope :: parents)) groups selected)
      (typed : AggregateContract.ItemsValid .basicV37 [] [] (overlay (scope :: parents)) selected items out []) :
      Targets prior scope parents items groups out (knownColumns out)

inductive Cells (prior : Judgment) (parents : Levels) :
    List Advanced.Expr → List ValuesCell → Prop where
  | nil : Cells prior parents [] []
  | cons (safe : scalar (.empty :: parents) true 256 expr = true)
      (typed : ExprValidCore (children prior (.empty :: parents)) [] [] (overlay (.empty :: parents)) expr t [])
      (collation : ExprCollationValidCore (children prior (.empty :: parents)) .basicV37 [] []
        (overlay (.empty :: parents)) expr t c)
      (tail : Cells prior parents rest cells) :
      Cells prior parents (expr :: rest) (valuesCell expr t c :: cells)

inductive Rows (prior : Judgment) (parents : Levels) :
    List (List Advanced.Expr) → List (List ValuesCell) → Prop where
  | nil : Rows prior parents [] []
  | cons (head : Cells prior parents row cells) (tail : Rows prior parents rest rows) :
      Rows prior parents (row :: rest) (cells :: rows)

inductive Join (prior : Judgment) (parents : Levels) (a b : SelectContract.Scope) :
    JoinKind → JoinCondition → Prop where
  | cross : Join prior parents a b .cross .none
  | comma : Join prior parents a b .cross .comma
  | on (ordinary : kind ≠ .cross) (safe : scalar (onLevels a b parents) true 256 e = true)
      (predicate : PredicateValidCore (children prior (onLevels a b parents)) .basicV37 [] []
        (overlay (onLevels a b parents)) (some e) []) : Join prior parents a b kind (.on e)

def bareTable : Advanced.From → Bool
  | .table .. => true
  | _ => false

inductive SourceIn (catalog : Catalog) (prior : Judgment) (parents : Levels) :
    SelectContract.Scope → Option Advanced.From → SelectContract.Scope → Prop where
  | empty : SourceIn catalog prior parents preceding none .empty
  | table (binding : SourceValid .basicV37 catalog [] [] (some (.table n a names ns)) scope []) :
      SourceIn catalog prior parents preceding (some (.table n a names ns)) scope
  | derived (child : prior (derivedLevels lateral preceding parents) q output pending)
      (name : normalized alias = true) (columns : ColumnAliasesValid names output)
      (identifiers : names.all normalized = true) :
      SourceIn catalog prior parents preceding (some (.derived q alias names lateral))
        (SelectContract.Scope.ofOutput alias (renameOutput names output))
  | anonymous (child : prior (derivedLevels lateral preceding parents) q output pending) :
      SourceIn catalog prior parents preceding (some (.derivedAnonymous q lateral)) (SelectContract.Scope.ofAnonymousOutput output)
  | series (stock : builtinName path = some "generate_series")
      (safe : args.all (scalar (preceding :: parents) false 256) = true)
      (typed : ExprListValid [] (overlay (preceding :: parents)) args types [])
      (collations : ExprCollationListValid .basicV37 [] (overlay (preceding :: parents)) args types states)
      (overload : seriesElement? types = some base)
      (shape : seriesScope? base alias names ord = some scope) :
      SourceIn catalog prior parents preceding (some (.rangeFunction (.call path args) alias names lateral ord)) scope
  | unnest (stock : builtinName path = some "unnest")
      (safe : args.all (scalar (preceding :: parents) false 256) = true)
      (calls : TableCallsValid .basicV37 [] (overlay (preceding :: parents)) [.call path args] inputs [])
      (shape : functionTableScope .basicV37 (plainFunctionTable alias names lateral ord) inputs = .ok scope) :
      SourceIn catalog prior parents preceding (some (.rangeFunction (.call path args) alias names lateral ord)) scope
  | join (left : SourceIn catalog prior parents preceding (some l) a)
      (visible : rightSafe kind preceding a parents = true ∨ bareTable r = true)
      (right : SourceIn catalog prior parents (rightScope kind preceding a) (some r) b)
      (names : JoinAliasesDistinct a b)
      (bound : Join prior parents a b kind qual) :
      SourceIn catalog prior parents preceding (some (.join kind l r qual)) (joinScope kind a b)

/-- A closed series target can occur inside a derived table or set
operand. Untyped string or NULL siblings need pending inputs instead of
finalized columns and are deliberately excluded from this lifting rule. -/
def closedSeries : Advanced.Query → Bool
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    items.any SetReturningContract.direct && items.all fun item => match item with
      | .expression (.call path args) alias =>
        alias.all normalized && (SetReturningContract.series path || SetReturningContract.builtin path) &&
          args.all (scalar [] false 256)
      | .expression (.literal (.int _)) alias | .expression (.literal (.bool _)) alias => alias.all normalized
      | _ => false
  | _ => false

/-- The exact stock range-function catalog records the OUT columns of
directory listings. In a target list the composite result is a single
RECORD. A scalar listing instead projects one TEXT column. -/
def listingColumn (path : List Name) (args : List Advanced.Expr) (types : List SelectContract.ExprType)
    (alias : Option Name) : Option OutputColumn := do
  let n ← builtinName path
  guard (alias.all normalized && n.startsWith "pg_ls_")
  let fact ← stockTableFunction? n types
  match fact.result with
  | .composite _ =>
    guard args.isEmpty
    return ⟨alias.getD n,⟨.catalogAtom .anonymousRecord,true⟩,none⟩
  | .scalar ty none =>
    guard (n == "pg_ls_dir" && concreteType ty == some .text)
    guard (args matches [.literal (.text _)] | [.literal (.text _),.literal (.bool _),.literal (.bool _)])
    return ⟨alias.getD n,⟨.text,true⟩,ScalarType.text.defaultCollation⟩
  | _ => none

def setSource : Advanced.Statement → Bool
  | .query q | .explain _ q =>
    match q.body with
    | .select s => match s.source with
      | some (.derived child ..) | some (.derivedAnonymous child _) => projected child
      | _ => false
    | _ => false
  | _ => false
where
  projected (q : Advanced.Query) : Bool :=
    closedSeries q || match q.body with
      | .select s => s.items.any (fun item => match item with
        | .expression (.call path _) _ => (builtinName path).any (·.startsWith "pg_ls_")
        | _ => false)
      | .set _ _ a b => closedSeries a || closedSeries b
      | _ => false

inductive StepIn (catalog : Catalog) (prior : Judgment) :
    Levels → Advanced.Query → List OutputColumn → List PendingColumn → Prop where
  | series (closed : closedSeries q = true)
      (typed : SetReturningContract.Valid .basicV37 [] [] [] q output []) :
      StepIn catalog prior parents q output (knownColumns output)
  | listing (typed : ExprListValid [] .empty args types [])
      (collations : ExprCollationListValid .basicV37 [] .empty args types states)
      (resolved : listingColumn path args types alias = some column) :
      StepIn catalog prior parents ⟨.select ⟨[.expression (.call path args) alias],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ [column] (knownColumns [column])
  | select (source : SourceIn catalog prior parents .empty src scope)
      (targets : Targets prior scope parents items groups output pending)
      (safe : predicate.all (scalar (scope :: parents) true 256) = true)
      (condition : PredicateValidCore (children prior (scope :: parents)) .basicV37 [] []
        (overlay (scope :: parents)) predicate [])
      (sorts : safeOrders (scope :: parents) (!groups.isEmpty || groupSafe scope parents groups items) output orders = true)
      (ordering : OrdersValidCore (children prior (scope :: parents)) .basicV37 [] []
        (overlay (scope :: parents)) items output false orders [])
      (orderCollations : OrdersCollationValidCore (children prior (scope :: parents)) .basicV37 [] []
        (overlay (scope :: parents)) pending orders)
      (count : Count scope parents limit) (skip : Count scope parents offset) :
      StepIn catalog prior parents ⟨.select ⟨items,src,predicate,groups,none,false,[]⟩,[],false,orders,limit,offset,[],first⟩ output pending
  | values (shape : valuesShape rows = true)
      (typed : Rows prior parents rows cells)
      (columns : ValuesColumnsValid 0 (valuesTranspose cells) output) :
      StepIn catalog prior parents ⟨.values rows,[],false,[],none,none,[],false⟩ output (knownColumns output)
  | set (left : prior parents a lhs l) (right : prior parents b rhs r)
      (columns : SetColumnsValid op all l r output) :
      StepIn catalog prior parents ⟨.set op all a b,[],false,[],none,none,[],false⟩ output (knownColumns output)

/-- A visible table must actually bind in the supplied catalog. A preceding
range or a correlated outer scope cannot turn into a base-table lookup. -/
theorem namedSource_iff :
    SourceIn catalog prior parents preceding (some (.table n a names ns)) scope ↔
    SourceValid .basicV37 catalog [] [] (some (.table n a names ns)) scope [] := by
  constructor
  · intro h
    cases h with | table binding => exact binding
  · exact .table

def DerivationIn (catalog : Catalog) : Nat → Judgment
  | 0 => fun _ _ _ _ => False
  | depth+1 => fun levels q out pending =>
    out.length ≤ 1664 ∧ StepIn catalog (DerivationIn catalog depth) levels q out pending

abbrev Source := SourceIn []
abbrev Step := StepIn []
abbrev Derivation := DerivationIn []

def ValidIn (catalog : Catalog) (q : Advanced.Query) (output : List OutputColumn) : Prop :=
  ∃ depth pending, DerivationIn catalog depth [] q output pending

def Valid (q : Advanced.Query) (output : List OutputColumn) : Prop :=
  ValidIn [] q output

end SQLean.LateralContract
