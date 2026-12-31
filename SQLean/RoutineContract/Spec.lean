import SQLean.DDLContract.Spec
import SQLean.InitialCatalog.Types
import SQLean.WindowContract.Spec
import SQLean.AggregateContract.Spec
import SQLean.LanguageRoutineContract.Spec
import SQLean.CursorContract.Spec
import SQLean.WithContract.Spec
import SQLean.MutationTreeContract.Spec
import SQLean.UtilityRules
import SQLean.PLpgSQL.Spec
import SQLean.RoutineContract.Polymorphic

/-! Derived-source and WITH row descriptors shared by supplied SELECTs and
SQL-language routines. PostgreSQL's nullable-side row-mark test is applied
during planning. It is separate from query and routine parse analysis. -/
namespace SQLean.DerivedQuery
open Advanced SelectContract

inductive LockPlan where
  | ordinary | unreferenced | conditional | nullable | forbidden
  deriving BEq, DecidableEq, Repr

def LockPlan.combine : LockPlan → LockPlan → LockPlan
  | .forbidden, _ | _, .forbidden => .forbidden
  | .conditional, _ | _, .conditional => .conditional
  | .nullable, _ | _, .nullable => .nullable
  | .unreferenced, _ | _, .unreferenced => .unreferenced
  | _, _ => .ordinary

def LockPlan.demanded (plan : LockPlan) (read : Bool) : LockPlan :=
  if (plan == .nullable || plan == .conditional) && !read then .unreferenced else plan

theorem unused_lock : LockPlan.nullable.demanded false = .unreferenced := rfl

theorem used_lock : LockPlan.nullable.demanded true = .nullable := rfl

theorem parse_failure_not_skipped (read : Bool) : LockPlan.forbidden.demanded read = .forbidden := by
  cases read <;> rfl

/-- A derived relation propagates its row mark to physical inputs. An
unqualified mark skips CTEs and does not change their definitions. An
explicit OF naming a CTE is illegal at parse time. -/
structure Range where
  name : Option Name
  cte : Bool
  physical : Bool
  effect : LockPlan

def Range.outer (r : Range) : Range :=
  if r.physical then { r with effect := r.effect.combine .nullable } else r

private def prohibited (s : Advanced.Select) : Bool :=
  s.distinct || !s.distinctOn.isEmpty || !s.groupBy.isEmpty || s.having.isSome ||
    s.items.any AggregateContract.direct

/-- Inner projections have already been typed. Only simple base, CTE,
derived and qualified join sources participate in propagation. -/
private def ranges (env : CTEEnv) : Nat → Option From → Option (List Range)
  | 0,_ => none
  | _+1,none => some []
  | _+1,some (.table name alias _ ns) =>
    let cte := ns.isNone && (env.lookup name).isSome
    some [⟨some (alias.getD name),cte,!cte,.ordinary⟩]
  | n+1,some (.join kind l r _) => do
    let left ← ranges env n (some l)
    let right ← ranges env n (some r)
    return (if kind == .right || kind == .full then left.map Range.outer else left) ++
      (if kind == .left || kind == .full then right.map Range.outer else right)
  | n+1,some src => do
    let (q,name) ← match src with
      | .derived sub alias .. => some (sub,some alias)
      | .derivedAnonymous sub _ => some (sub,none)
      | _ => none
    guard (q.ctes.isEmpty && !q.recursive && name.all NominalContract.nameOK)
    match q.body with
    | .set .. => return [⟨name,false,false,.forbidden⟩]
    | .select s =>
      if prohibited s then return [⟨name,false,false,.forbidden⟩]
      let children ← ranges env n s.source
      return [⟨name,false,children.any (·.physical),
        children.foldl (fun result item => result.combine item.effect) LockPlan.ordinary⟩]
    | _ => none

/-- Strict predicates above an outer join can cause the planner to reduce
it to an inner join. Only predict a nullable-side failure for a single
join without a filtering ancestor. Nested derived wrappers preserve the
restriction. CTE definition planning is considered separately. -/
private def joinCount : Nat → Option From → Option Nat
  | 0, _ => none
  | _+1, none | _+1, some (.table ..) => some 0
  | n+1, some (.join _ l r _) => do
    return 1 + (← joinCount n (some l)) + (← joinCount n (some r))
  | n+1, some src => do
    let q ← match src with
      | .derived sub .. | .derivedAnonymous sub _ => some sub
      | _ => none
    let .select s := q.body | none
    guard s.whereClause.isNone
    joinCount n s.source

private def planning (s : Advanced.Select) (result : LockPlan) :=
  if result == .nullable && (s.whereClause.isSome || joinCount 128 s.source != some 1) then
    LockPlan.conditional
  else result

def locking (env : CTEEnv) (q : Advanced.Query) : Option LockPlan := do
  if q.locking.isEmpty then return .ordinary
  guard (q.ctes.isEmpty && !q.recursive)
  let .select s := q.body | none
  if prohibited s then return .forbidden
  let inputs ← ranges env 128 s.source
  let mut result := LockPlan.ordinary
  for clause in q.locking do
    if clause.targets.isEmpty then
      for r in inputs do result := result.combine r.effect
    else
      for name in clause.targets do
        guard (NominalContract.nameOK name)
        let [r] := inputs.filter (·.name == some name) | none
        result := result.combine (if r.cte then .forbidden else r.effect)
  return planning s result

structure Lateral where
  left : From
  kind : JoinKind
  inner : Advanced.Select
  alias : Option Name
  names : List Name
  onClause : Option Advanced.Expr
  items : List Advanced.SelectItem
  predicate : Option Advanced.Expr
  orders : List Advanced.OrderBy

private def qualified : Advanced.Expr → Bool
  | .column (some _) .. | .literal _ | .null => true
  | _ => false

/-- A source-free lateral target can read the preceding namespace but
cannot expand an unqualified star. A local table with a distinct alias may
combine with that namespace for fully qualified references. -/
private def exposure (s : Advanced.Select) : Bool :=
  !s.items.isEmpty && (match s.source with
    | none => s.items.all fun i => !(i matches .all none _)
    | some (.table ..) =>
      (s.items.all fun i => match i with
        | .expression e _ => qualified e
        | .all qualifier _ => qualifier.isSome) &&
      s.whereClause.all fun e => match e with
        | .binary _ l r => qualified l && qualified r
        | _ => qualified e
    | _ => false)

def lateral? : Advanced.Query → Option Lateral
  | ⟨.select ⟨items,some (.join kind left right cond),pred,[],none,false,[]⟩,[],false,terms,none,none,[],false⟩ => do
    guard ((left matches .table ..) && !items.isEmpty)
    let (sub,alias,names) ← match right with
      | .derived q name cols true => some (q,some name,cols)
      | .derivedAnonymous q true => some (q,none,[])
      | _ => none
    let ⟨.select s,[],false,[],none,none,[],false⟩ := sub | none
    guard (!prohibited s && exposure s && alias.all NominalContract.nameOK && names.all NominalContract.nameOK)
    let onClause ← match kind,cond with
      | .cross,.none | .cross,.comma => some none
      | .inner,.on e | .left,.on e => some (some e)
      | _,_ => none
    return ⟨left,kind,s,alias,names,onClause,items,pred,terms⟩
  | _ => none

def Lateral.scope (f : Lateral) (fields : List OutputColumn) : SelectContract.Scope :=
  match f.alias with
  | some alias => .ofOutput alias (renameOutput f.names fields)
  | none => .ofAnonymousOutput fields

inductive Projection (p : Profile) (params : SelectContract.ParameterEnv) (scope : SelectContract.Scope)
    (items : List Advanced.SelectItem) (pred : Option Advanced.Expr) (terms : List Advanced.OrderBy) :
    List OutputColumn → List Parameter → List Parameter → Prop where
  | typed (rows : ItemsValidCore NoSubqueries p params [] scope items out pu)
      (inputs : ItemsInputValidCore NoSubqueries p params [] scope items pending pu)
      (condition : PredicateValidCore NoSubqueries p params [] scope pred wu)
      (order : OrdersValidCore NoSubqueries p params [] scope items out false terms ou)
      (collated : OrdersCollationValidCore NoSubqueries p params [] scope pending terms) :
      Projection p params scope items pred terms out pu (wu ++ ou)

inductive Rows (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv) :
    Advanced.Query → List OutputColumn → List Parameter → Prop where
  | ordinary (typed : QueryValid p cat params env q out uses) : Rows p cat params env q out uses
  | aggregate (empty : env = []) (typed : AggregateContract.Derivation p cat params q out uses) :
      Rows p cat params env q out uses
  | derivedAggregate (empty : env = []) (typed : AggregateContract.Derivation p cat params sub out uses)
      (name : NominalContract.nameOK alias = true) :
      Rows p cat params env ⟨.select ⟨[.all none none],some (.derived sub alias [] false),
        none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ out uses
  | lateral {f : Lateral} (shape : lateral? q = some f)
      (lhs : SourceValid p cat params env (some f.left) left lu)
      (rhs : SourceValid p cat params (CTEEnv.nested env) f.inner.source localScope ru)
      (localNames : JoinAliasesDistinct left localScope)
      (sub : Projection p params (left ++ localScope) f.inner.items f.inner.whereClause [] fields iu iw)
      (names : ColumnAliasesValid f.names fields)
      (distinct : JoinAliasesDistinct left (f.scope fields))
      (onClause : PredicateValidCore NoSubqueries p params [] (left ++ f.scope fields) f.onClause ju)
      (outer : Projection p params (joinScope f.kind left (f.scope fields)) f.items f.predicate f.orders out pu tail) :
      Rows p cat params env q out (pu ++ lu ++ iu ++ ru ++ iw ++ ju ++ tail)

structure Part (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (q : Advanced.Query) (out : List OutputColumn) (uses : List Parameter) (plan : LockPlan) : Prop where
  rows : Rows p cat params env {q with locking := []} out uses
  marks : locking env q = some plan

def extend (head : Advanced.CTE) (out : List OutputColumn) : CTEEnv :=
  [⟨head.name,renameOutput head.columns out,.ordinary⟩]

def tail (q : Advanced.Query) := {q with ctes := q.ctes.drop 1}

def ordered (q : Advanced.Query) (head : Advanced.CTE) : Prop :=
  q.recursive = false ∧ head.options.traversal = false ∧ (q.ctes.map (·.name)).Nodup ∧
    q.ctes.all (fun c => NominalContract.nameOK c.name) = true

instance (q : Advanced.Query) (h : Advanced.CTE) : Decidable (ordered q h) := by
  unfold ordered
  infer_instance

inductive Analysis (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : List OutputColumn → List Parameter → LockPlan → Prop where
  | plain (simple : q.ctes = []) (main : Part p cat params [] q out uses action) :
      Analysis p cat params q out uses action
  | cte {head : Advanced.CTE} (bound : q.ctes.head? = some head) (names : ordered q head)
      (definition : Part p cat params [] head.query cols cu child)
      (aliases : ColumnAliasesValid head.columns cols)
      (main : Part p cat params (extend head cols) (tail q) out uses action) :
      Analysis p cat params q out (cu ++ uses)
        ((child.demanded (WithContract.reads head.name (.query (tail q)))).combine action)

structure Valid (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (out : List OutputColumn) (uses : List Parameter) (plan : LockPlan) : Prop where
  environment : WellFormedEnvironment cat params
  collations : CollationEnvironment p cat
  supported : SupportedEnvironment cat params
  analysis : Analysis p cat params q out uses plan
  order : ParameterOrder uses
  permitted : plan ≠ .forbidden

/-- A missing *qualified* attribute may still bind as a function taking
the entire row. That case requires a function registry. -/
def fieldFailure (scope : SelectContract.Scope) (items : List Advanced.SelectItem) : Option String := do
  let [.expression (.column q n none) _] := items | none
  guard (NominalContract.nameOK n && q.all NominalContract.nameOK &&
    !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n)
  if let some owner := q then
    if (scope.matchingRelations owner).isEmpty then return "42P01"
    guard ((scope.matchingRelations owner).length == 1)
  match (scope.columns q).filter (·.name == n) with
  | [] =>
    guard (q.isNone && (scope.matchingRelations n).isEmpty)
    return "42703"
  | _::_::_ => return "42702"
  | _ => none

def jointFailure (f : Lateral) (left : SelectContract.Scope) (fields : List OutputColumn) : Option String := do
  if f.names.length > fields.length then return "42P10"
  let right := f.scope fields
  unless JoinAliasesDistinct left right do return "42712"
  guard f.onClause.isNone
  fieldFailure (joinScope f.kind left right) f.items

def cteFailure (h : Advanced.CTE) (fields : List OutputColumn) (q : Advanced.Query) : Option String := do
  let ⟨.select ⟨items,some (.table n a [] none),_,[],none,false,[]⟩,[],false,_,_,_,_,_⟩ := q | none
  guard (n == h.name && a.all NominalContract.nameOK)
  fieldFailure (.ofCTE n a (renameOutput h.columns fields)) items

inductive NameFailure (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : String → Prop where
  | localField {f : Lateral} (form : lateral? q = some f) (simple : f.inner.source = none)
      (valid : SourceValid p cat params [] (some f.left) left lu)
      (failed : fieldFailure left f.inner.items = some state) : NameFailure p cat params q state
  | joint {f : Lateral} (form : lateral? q = some f) (simple : f.inner.source = none)
      (valid : SourceValid p cat params [] (some f.left) left lu)
      (child : Projection p params left f.inner.items f.inner.whereClause [] fields iu iw)
      (failed : jointFailure f left fields = some state) : NameFailure p cat params q state
  | cte {h : Advanced.CTE} (bound : q.ctes.head? = some h) (names : ordered q h)
      (definition : Part p cat params [] h.query fields uses plan) (parsed : plan ≠ .forbidden)
      (aliases : ColumnAliasesValid h.columns fields) (failed : cteFailure h fields (tail q) = some state) :
      NameFailure p cat params q state

end SQLean.DerivedQuery

namespace SQLean.RoutineContract
open Advanced SelectContract

def profileName := "sqlean-pg16-routine-body-v0.1"

def outputArgs (r : Routine) := (allArgs r).filter (fun a => !inputOnly a)

def outputColumns? (r : Routine) : Option (List OutputColumn) :=
  let outs := outputArgs r
  outs.zipIdx.mapM fun (a,i) => do
    let ty ← routineType a.type
    let label := if outs.length == 1 && r.result != .procedure then r.name else "column" ++ toString (i+1)
    return ⟨a.name.getD label,⟨ty.unmodified,true⟩,ty.defaultCollation⟩

def outputType (r : Routine) : DataType :=
  match outputArgs r with
  | [a] => a.type
  | _ => ⟨.named (some "pg_catalog") "record", []⟩

def effectiveResult (r : Routine) : RoutineResult :=
  match r.result with
  | .inferredOutput => .scalar (outputType r)
  | .table _ => .setOf (outputType r)
  | x => x

def agreesWithOutputs (r : Routine) : Bool :=
  let outs := outputArgs r
  match r.result with
  | .procedure => true
  | .inferredOutput => !outs.isEmpty
  | .table cols => !cols.isEmpty && r.arguments.all inputOnly
  | .voidFunction => outs.isEmpty
  | .setOf t | .scalar t =>
    if outs.isEmpty then true else
    if outs.length == 1 then (routineType t).any (fun x => (routineType (outputType r)).any (fun y => x.unmodified == y.unmodified))
    else t.modifiers.isEmpty && match t.name with
      | .named schema "record" => schema.isNone || schema == some "pg_catalog"
      | _ => false

/-- The catalog stores the polymorphic signature. Its composite element OID
and descriptor are supplied at invocation. SQL-language bodies use a separate
parameter environment and are outside this PL-only form. -/
def arrayPolymorphic (r : Routine) : Bool :=
  r.defaults.isEmpty && r.result == .voidFunction && (r.body matches .plpgsql _) && match r.arguments with
    | [⟨none,⟨.named schema "anyarray",[]⟩,.input⟩] => schema.isNone || schema == some "pg_catalog"
    | _ => false

def parameters (r : Routine) : SelectContract.ParameterEnv :=
  if arrayPolymorphic r then [] else (inputArgs r).zipIdx.map fun (arg, i) => ⟨i + 1, storageType arg.type, true⟩

def namedScope (r : Routine) : SelectContract.Scope :=
  let columns := (inputArgs r).filterMap fun arg => do
    let name ← arg.name
    let type ← routineType arg.type
    pure ({name, type := ⟨type, true⟩} : OutputColumn)
  .ofOutput r.name columns

def exactIdentifier (name : Name) : Bool :=
  !name.isEmpty && !name.toList.contains '\u0000' && name.utf8ByteSize ≤ 63

/-- Procedure signatures store type OIDs, discarding typmods. Bare CHAR has
an implicit width and interval field masks carry precision information. -/
private def modifierFreeName : Advanced.TypeName → Bool
  | .bit | .char | .intervalRange _ => false
  | .array element | .declaredArray element .. => modifierFreeName element
  | _ => true

def signatureType (t : Advanced.DataType) : Bool :=
  t.modifiers.isEmpty && modifierFreeName t.name && (routineType t).isSome

def signatureNamesValid (r : Routine) : Bool :=
  ((outputArgs r).filterMap RoutineArgument.name).Nodup &&
  ((inputArgs r).filterMap RoutineArgument.name).Nodup &&
  (!(r.body matches .plpgsql _) || ((allArgs r).filterMap RoutineArgument.name).Nodup)

inductive Volatility where
  | immutable | stable | volatile
  deriving BEq, DecidableEq, Repr

def Volatility.keyword : Volatility → String
  | .immutable => "immutable" | .stable => "stable" | .volatile => "volatile"

structure FunctionBehavior where
  volatility : Volatility := .volatile
  strict : Bool := false
  securityDefiner : Bool := false
  parallelSafety : Name := "unsafe"
  leakproof : Bool := false
  cost : Nat := 100
  costScale : Nat := 0
  rows : Nat := 0
  rowsScale : Nat := 0
  deriving BEq, DecidableEq, Repr

inductive PropertyError where
  | duplicate | procedure | invalidEstimate | invalidParallel | unsupported
  deriving BEq, Repr

def constantBody (r : Routine) : Bool :=
  r.arguments.isEmpty && r.defaults.isEmpty && match r.body with
  | .quoted [.query ⟨.select ⟨[.expression (.literal (.int _)) _],none,none,[],none,false,[]⟩,
                     [],false,[],none,none,[],false⟩] => true
  | _ => false

/-- The only positive settings here are memory/message settings and a
small set of validated settings on constant bodies. Their values cannot
change binding or result types in the checked body. Defer role, text search
and transaction hooks to the catalog-aware validator. Only registerSql and
the SQL language OID are consulted for this whitelist. -/
private def safeSetting (r : Routine) (edit : PersistentEdit) : Bool := Id.run do
  unless r.body matches .quoted _ do return false
  let allowed := match edit with
    | .set key _ => ["work_mem", "client_min_messages"].contains key.toLower ||
        (constantBody r && ["extra_float_digits", "search_path"].contains key.toLower)
    | .configuration _ => constantBody r
    | _ => false
  unless allowed do return false
  let s := {(default : LanguageRoutineContract.State) with registerSql := true}
  let l := {(default : LanguageRoutineContract.Language) with name := "sql", oid := 14}
  return (LanguageRoutineContract.configure s l [] edit).isOk

/-- CREATE and CREATE OR REPLACE both start with the PostgreSQL defaults.
The presence flags distinguish an explicit default from an omitted option. -/
def functionBehavior (r : Routine) : Except PropertyError FunctionBehavior := do
  let isSet := effectiveResult r matches .setOf _ | .table _
  let mut result : FunctionBehavior := {rows := if isSet then 1000 else 0}
  let mut seen : List String := []
  for property in r.properties do
    let key := match property with
      | .volatility _ => "volatility" | .strict _ => "strict" | .security _ => "security"
      | .leakproof _ => "leakproof" | .parallelSafety _ => "parallel" | .cost _ => "cost"
      | .rows _ => "rows" | .support _ => "support" | .config _ => "config"
    if r.result == .procedure && key != "security" && key != "config" then throw .procedure
    if key != "config" && seen.contains key then throw .duplicate
    seen := key :: seen
    match property with
    | .volatility level =>
      let resolved ← match level with
        | "immutable" => pure Volatility.immutable | "stable" => pure .stable | "volatile" => pure .volatile
        | _ => throw .unsupported
      result := {result with volatility := resolved}
    | .strict enabled => result := {result with strict := enabled}
    | .security definer => result := {result with securityDefiner := definer}
    | .parallelSafety level =>
      unless ["unsafe","restricted","safe"].contains level do throw .invalidParallel
      result := {result with parallelSafety := level}
    | .leakproof enabled => result := {result with leakproof := enabled}
    | .cost literal | .rows literal =>
      let (v,scale) ← match LanguageRoutineContract.estimate literal with
        | .ok pair => pure pair
        | .error (.sql _) => throw .invalidEstimate
        | .error _ => throw .unsupported
      if key == "cost" then result := {result with cost := v, costScale := scale}
      else if !isSet then throw .invalidEstimate
      else result := {result with rows := v, rowsScale := scale}
    | .config edit => unless safeSetting r edit do throw .unsupported
    | .support _ => throw .unsupported
  return result

inductive NullInputAction where
  | enterBody | returnNull | returnEmptySet
  deriving BEq, DecidableEq, Repr

/-- Caller nullness is indexed by input arguments only, including INOUT. -/
def nullInputAction? (r : Routine) (nullInputs : List Bool) : Option NullInputAction := do
  guard (r.result != .procedure && nullInputs.length == (inputArgs r).length)
  let behavior ← (functionBehavior r).toOption
  if behavior.strict && nullInputs.contains true then
    return if effectiveResult r matches .setOf _ then .returnEmptySet else .returnNull
  return .enterBody

inductive VariadicActuals where
  | expanded (elementsNull : List Bool)
  | packed (arrayNull : Bool)

/-- A nonempty list of expanded arguments forms a non-NULL array, including
when every element is NULL. VARIADIC accepts an explicitly NULL array. -/
def variadicNullAction? (r : Routine) (fixedNulls : List Bool) (actuals : VariadicActuals) : Option NullInputAction := do
  let some _ ← (variadicElement r).toOption | none
  let last ← match actuals with
    | .expanded [] => none
    | .expanded (_ :: _) => some false
    | .packed isNull => some isNull
  nullInputAction? r (fixedNulls ++ [last])

/- A nested SELECT can acquire row locks even when the outer SELECT has no FOR
clause. Walk every expression, range item and CTE that belongs to the command.
Called routines have their own authorization and volatility contracts. -/
mutual
  private def readExpr (e : Advanced.Expr) : Bool :=
    match e with
    | .literal .. | .rowNumber .. | .null | .setToDefault | .contextValue .. | .decimal ..
    | .parameter .. | .column .. | .countAll => true
    | .binary _ a b | .concat a b | .distinctFrom a b _ | .pattern a b _ | .regex a b ..
    | .jsonAccess _ a b | .jsonExistence _ a b | .containment a b _ | .overlap a b
    | .quantifiedComparison _ _ a b | .nullIf a b | .filteredAggregate a b => readExpr a && readExpr b
    | .unary _ a | .aggregate _ a _ | .fieldSelect a _ | .isNull a _ | .extract _ a | .cast a _
    | .collate a _ => readExpr a
    | .pgScalar _ xs | .substring _ xs | .array xs | .row xs | .call _ xs | .coalesce xs
    | .greatest xs | .least xs => xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; readExpr x.val
    | .between a b c _ => readExpr a && readExpr b && readExpr c
    | .inList a xs => readExpr a && xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; readExpr x.val
    | .quantifiedQuery _ _ a q | .inQuery a q => readExpr a && readQuery q
    | .scalarQuery q | .arrayQuery q | .exists q => readQuery q
    | .namedCall _ args => args.attach.all fun x =>
        have := List.sizeOf_lt_of_mem x.property
        match _h : x.val with | .positional a | .named _ a _ => readExpr a
    | .subscript a xs => readExpr a && xs.attach.all fun x =>
        have := List.sizeOf_lt_of_mem x.property
        match _h : x.val with
        | .index i => readExpr i
        | .slice lo hi => (match _h : lo with | some i => readExpr i | none => true) &&
                          (match _h : hi with | some i => readExpr i | none => true)
    | .caseExpr subject branches otherwise =>
        (match _h : subject with | some y => readExpr y | none => true) &&
        (branches.attach.all fun (x : {z : Advanced.Expr × Advanced.Expr // z ∈ branches}) =>
          have := List.sizeOf_lt_of_mem x.property
          have : sizeOf x.val.1 < sizeOf x.val := by cases x.val; simp; omega
          have : sizeOf x.val.2 < sizeOf x.val := by cases x.val; simp; omega
          readExpr x.val.1 && readExpr x.val.2) &&
        (match _h : otherwise with | some y => readExpr y | none => true)
  termination_by sizeOf e
  decreasing_by all_goals (simp_all <;> omega)

  private def readFrom (f : Advanced.From) : Bool :=
    match f with
    | .table .. => true
    | .rangeFunction e .. => readExpr e
    | .functionTable _ es | .xmlTable _ es .. =>
        es.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
    | .decorated base _ es => readFrom base &&
        es.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
    | .derived q .. | .derivedAnonymous q .. => readQuery q
    | .join _ l r cond => readFrom l && readFrom r &&
        match cond with | .on e => readExpr e | _ => true
  termination_by sizeOf f
  decreasing_by all_goals (simp_all <;> omega)

  private def readSelect (s : Advanced.Select) : Bool :=
    match s with
    | ⟨items,source,predicate,groups,having,_,keys⟩ =>
      (items.attach.all fun x =>
        have := List.sizeOf_lt_of_mem x.property
        match _h : x.val with | .all .. => true | .expression e _ => readExpr e) &&
      (match _h : source with | some f => readFrom f | none => true) &&
      (match _h : predicate with | some e => readExpr e | none => true) &&
      (groups.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val) &&
      (match _h : having with | some e => readExpr e | none => true) &&
      (keys.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val)
  termination_by sizeOf s
  decreasing_by all_goals (simp_all <;> omega)

  private def readQuery (q : Advanced.Query) : Bool :=
    match q with
    | ⟨body,ctes,_,orders,limit,offset,_,_⟩ =>
      CursorContract.topRowLock? q == some false &&
      (ctes.attach.all fun c =>
        have := List.sizeOf_lt_of_mem c.property
        match _h : c.val with | ⟨_,child,_,_⟩ => readQuery child) &&
      (orders.attach.all fun o =>
        have := List.sizeOf_lt_of_mem o.property
        match _h : o.val with | ⟨e,_,_⟩ => readExpr e) &&
      (match _h : limit with | some e => readExpr e | none => true) &&
      (match _h : offset with | some e => readExpr e | none => true) &&
      match body with
      | .select s => readSelect s
      | .fetchWithTies child => readQuery child
      | .set _ _ l r => readQuery l && readQuery r
      | .namedWindows s _ es => readSelect s &&
          es.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
      | .values rows => rows.attach.all fun row =>
          have := List.sizeOf_lt_of_mem row.property
          row.val.attach.all fun e => have := List.sizeOf_lt_of_mem e.property; readExpr e.val
  termination_by sizeOf q
  decreasing_by all_goals (simp_all <;> omega)
end

private def readDeclaration : PLDeclaration → Bool
  | .typeRef _ _ _ _ init _ => init.all readExpr
  | .specified _ _ _ _ _ init | .rowSpecified _ _ _ _ _ _ init =>
    init.all (fun | .inl e => readExpr e | .inr q => readQuery q)
  | .anchoredCursor _ _ (.statement (.query q)) _ => readQuery q
  | .anchoredCursor .. => false
  | .scalar d => d.initializer.all readExpr
  | .cursor _ _ q _ => readQuery q
  | _ => true

private def readProgram : PLProgram → Bool
  | .done => true
  | .configured _ b => readProgram b
  | .namedBlock _ ds b n | .declared ds b n => ds.all readDeclaration && readProgram b && readProgram n
  | .block b n => readProgram b && readProgram n
  | .branchQuery q y b n => readQuery q && readProgram y && readProgram b && readProgram n
  | .assignQuery _ _ q n => readQuery q && readProgram n
  | .branch e y b n => readExpr e && readProgram y && readProgram b && readProgram n
  | .loopStmt _ cond b n => cond.all readExpr && readProgram b && readProgram n
  | .forEachTargets _ _ _ e b n | .forEach _ _ _ e b n _ => readExpr e && readProgram b && readProgram n
  | .forRange _ _ _ a b step action n => readExpr a && readExpr b && step.all readExpr && readProgram action && readProgram n
  | .forRows _ _ (.statement (.query q)) b n | .forQuery _ _ q b n => readQuery q && readProgram b && readProgram n
  | .transfer _ _ cond n => cond.all readExpr && readProgram n
  | .rethrow n | .skip n | .returnVoid n | .returnNextOutputs n | .diagnosticFields _ _ n | .diagnostics _ _ n => readProgram n
  | .returnSource q n => readQuery q && readProgram n
  | .assign _ e n | .assignField _ _ e n | .returnValue e n | .returnNext e n | .perform e n => readExpr e && readProgram n
  | .assignPath t e n =>
    t.steps.all (fun | .field _ => true | .star => false
                     | .subscripts xs => (PLpgSQL.boundExpressions xs).all readExpr) &&
      readExpr e && readProgram n
  | .assignSubscript _ _ indices e n => (PLpgSQL.boundExpressions indices).all readExpr && readExpr e && readProgram n
  | .assertion e msg n | .returnQuery e msg n => readExpr e && msg.all readExpr && readProgram n
  | .returnRows q n | .performRows q n | .intoRows q _ _ n => readQuery q && readProgram n
  | .selectInto vals _ _ pred n => vals.all readExpr && pred.all readExpr && readProgram n
  | .raiseMessage _ _ args n => args.all readExpr && readProgram n
  | .raiseStructured _ form opts n =>
    (match form with | .format _ args => args.all readExpr | _ => true) &&
      opts.all (fun opt => readExpr opt.2) && readProgram n
  | _ => false

/-- Nonvolatile functions execute in a read-only SPI context. A conservative
body predicate rules out modifying commands and locking queries; nested
function execution and the author's volatility promise are external. -/
def bodyAccessSupported (r : Routine) : Bool :=
  match functionBehavior r with
  | .error _ => false
  | .ok behavior => behavior.volatility == .volatile || match r.body with
    | .plpgsql p => readProgram p
    | .directReturn e => readExpr e
    | .atomic cmds e => e.all readExpr && cmds.all fun | .query q => readQuery q | _ => false
    | .quoted cmds => cmds.all fun | .query q => readQuery q | _ => false
    | .atomicCommands cmds e => e.all readExpr && cmds.all fun
        | .ordinary (.query q) => readQuery q | .intermediateReturn v => readExpr v | _ => false
    | .quotedCommands cmds => cmds.all fun | .ordinary (.query q) => readQuery q | _ => false

inductive SignatureError where
  | shape | missingTable | missingColumn | ambiguous | type | setArgument | anchorArity
  deriving Repr, BEq

private def resolvedType (catalog : Catalog) (t : DataType) : Option Name → Except SignatureError DataType
  | none => pure t
  | some col => do
    let ⟨.named schema table,[]⟩ := t | throw .shape
    let tab ← match catalog.filter (·.matchesReference table schema) with
      | [] => throw .missingTable | [x] => pure x | _ => throw .ambiguous
    let attr ← match tab.columns.filter (·.name == col) with
      | [] => throw .missingColumn | [x] => pure x | _ => throw .ambiguous
    let some ty := concreteType attr.type | throw .type
    let stored := storedOidType ty
    if routineType stored != some ty.unmodified then throw .type
    return stored

/-- PostgreSQL checks the written type modifier and stores the type OID.
All written array dimensions designate the same PostgreSQL array type. -/
private def resolveWritten (catalog : Catalog) (t : DataType) (column : Option Name)
    (spelling : Option RoutineTargetType) : Except SignatureError DataType := do
  let some spelling := spelling | return ← resolvedType catalog t column
  if column.isSome then throw .shape
  let (ty,set) ← match spelling with
    | .named n => do
      unless t == n.lookupType do throw .shape
      unless decide (DataTypeWellFormed t) do throw .type
      let some scalar := routineType t | throw .type
      let stored := storedOidType scalar
      unless routineType stored == some scalar.unmodified do throw .type
      pure (stored,n.setOf)
    | .columnType set names => do
      let ty ← match names with
        | [rel,col] => resolvedType catalog ⟨.named none rel,[]⟩ (some col)
        | [ns,rel,col] => resolvedType catalog ⟨.named (some ns) rel,[]⟩ (some col)
        | [_,_,_,_] => throw .type
        | _ => throw .anchorArity
      pure (ty,set)
    | .modified .. => throw .type
  if set then throw .setArgument
  return ty

/-- CREATE resolves a %TYPE reference once to the column's type OID.
Neither the attribute typmod nor its relation identity is stored in pg_proc. -/
def resolveSignature (catalog : Catalog) (r : Routine) : Except SignatureError Routine := do
  if r.typeColumns.isEmpty && r.writtenTypes.isEmpty then return r
  let positions := r.typeColumns.map Prod.fst ++ r.writtenTypes.map Prod.fst
  let legal : RoutineTypePosition → Bool := fun pos => match pos with
    | .argument i => i < r.arguments.length
    | .result => (r.result matches .setOf _ | .scalar _)
    | .tableColumn i => match r.result with | .table cs => i < cs.length | _ => false
  if !positions.Nodup || !positions.all legal then throw .shape
  let resolve := fun (pos : RoutineTypePosition) (t : DataType) =>
    resolveWritten catalog t (r.typeColumns.lookup pos) (r.writtenTypes.lookup pos)
  let args ← r.arguments.zipIdx.mapM fun (arg,i) => do
    return {arg with type := ← resolve (.argument i) arg.type}
  let result ← match r.result with
    | .scalar t => RoutineResult.scalar <$> resolve .result t
    | .setOf t => RoutineResult.setOf <$> resolve .result t
    | .table cols => do
      let out ← cols.zipIdx.mapM fun ((n,t),i) => do return (n,← resolve (.tableColumn i) t)
      pure (.table out)
    | other => pure other
  return {r with arguments := args, result, typeColumns := [], writtenTypes := []}

def defaultOperand : Advanced.Expr → Bool
  | .null | .literal _ | .decimal _ | .contextValue _ => true
  | .unary _ e | .cast e _ => defaultOperand e
  | .binary _ a b | .concat a b => defaultOperand a && defaultOperand b
  | .array es | .call _ es => es.attach.all (fun x =>
      have : sizeOf x.val < sizeOf es := List.sizeOf_lt_of_mem x.property
      defaultOperand x.val)
  | _ => false
termination_by e => sizeOf e
decreasing_by all_goals (simp_all <;> omega)

/-- Resolve a raw default literal through the parameter's input function.
A default is analyzed before any invocation and before the body validator. -/
def defaultLiteralInput (s : String) (target : ScalarType) : LiteralInput.Outcome :=
  if target.isBitString then
    if validBitLiteral (.text s) target.dataType then .accepted else .refused "22P02"
  else LiteralInput.classify target.unmodified s

def defaultAssignable (e : Advanced.Expr) (t : ExprType) (target : ScalarType) : Bool :=
  match e with
  | .literal (.text s) => defaultLiteralInput s target == .accepted
  | _ => AssignmentContract.assignable e t target ||
    (t.any (·.base.numericRank.isSome) && target.numericRank.isSome)

inductive DefaultsValid (p : Profile) (catalog : Catalog) (r : Routine) : List (Nat × Advanced.Expr) → Prop where
  | nil : DefaultsValid p catalog r []
  | cons (arg : r.arguments[i]? = some a) (allowed : defaultOperand e = true)
      (binding : routineType a.type = some target)
      (typed : ExprValidCore (QueryValid p catalog []) [] [] .empty e t [])
      (coll : ExprCollationValidCore (QueryValid p catalog []) p [] [] .empty e t derivation)
      (coercion : defaultAssignable e t target = true) (tail : DefaultsValid p catalog r remaining) :
      DefaultsValid p catalog r ((i,e) :: remaining)

def sqlVoidType (r : Routine) (t : DataType) : Bool :=
  !(r.body matches .plpgsql _) && t.modifiers.isEmpty &&
    (t.name == .named none "void" || t.name == .named (some "pg_catalog") "void")

/-- A caller may fix the row type of a quoted SQL function returning
anonymous record. Named OUT fields and table declarations bind separately. -/
def anonymousSqlRecord (r : Routine) : Bool :=
  (r.body matches .quoted _ | .quotedCommands _) && (outputArgs r).isEmpty &&
    match r.result with
    | .setOf ⟨.named schema "record",[]⟩ | .scalar ⟨.named schema "record",[]⟩ =>
      schema.isNone || schema == some "pg_catalog"
    | _ => false

/-- Named row results come from a relation or a standalone composite. A
caller descriptor for anonymous RECORD cannot replace a named type. For
an unqualified name the stock pg_catalog search step takes precedence. -/
def namedSqlRow? (catalog : Catalog) (caller : PLpgSQL.Caller) (r : Routine) :
    Option (List OutputColumn) := do
  guard ((r.body matches .quoted _ | .quotedCommands _) && (outputArgs r).isEmpty)
  let t ← match r.result with
    | .setOf t | .scalar t => some t
    | _ => none
  let ⟨.named ns name,[]⟩ := t | none
  guard (exactIdentifier name && ns.all exactIdentifier && (routineType t).isNone &&
    ns != some "pg_catalog" && (ns.isSome || !SQLean.InitialCatalog.catalogNames.contains name))
  let fields ← PLpgSQL.tableRow? (catalog ++ caller.compositeTypes) ns name
  guard (!fields.isEmpty && fields.length ≤ 1600 && fields.all (fun f => exactIdentifier f.name) &&
    decide (fields.map OutputColumn.name).Nodup)
  return fields

def resultColumnsAt? (catalog : Catalog) (caller : PLpgSQL.Caller) (r : Routine) :
    Option (List OutputColumn) :=
  if anonymousSqlRecord r then caller.expectedRecord
  else (namedSqlRow? catalog caller r).orElse fun _ => outputColumns? r

def headerSupportedWith (r : Routine) (rowInput : RoutineArgument → Bool)
    (rowResult : Bool := false) : Bool :=
  defaultOrder r && r.typeColumns.isEmpty && r.writtenTypes.isEmpty && (variadicElement r).isOk && (functionBehavior r).isOk && exactIdentifier r.name && r.schema.all exactIdentifier && (inputArgs r).length ≤ 100 && agreesWithOutputs r &&
    ((allArgs r).filterMap RoutineArgument.name).all exactIdentifier &&
    signatureNamesValid r &&
    (arrayPolymorphic r || (allArgs r).all (fun arg => signatureType arg.type || rowInput arg)) &&
    match r.result with
    | .setOf type | .scalar type => signatureType type || rowResult || (r.result == .setOf type && sqlVoidType r type) ||
        (((r.body matches .plpgsql _) || !(outputArgs r).isEmpty) && type.modifiers.isEmpty && (type.name matches .named ..))
    | _ => true

def headerSupported (r : Routine) : Bool := headerSupportedWith r (fun _ => false)

private def compositeInput? (catalog : Catalog) (caller : PLpgSQL.Caller) (arg : RoutineArgument) :
    Option (List OutputColumn) := do
  guard (arg.mode == .input)
  let ⟨.named schema name,[]⟩ := arg.type | none
  PLpgSQL.tableRow? (catalog ++ caller.compositeTypes) schema name

def headerSupportedAt (catalog : Catalog) (caller : PLpgSQL.Caller) (r : Routine) : Bool :=
  headerSupportedWith r (fun arg => (r.body matches .plpgsql _) && (compositeInput? catalog caller arg).isSome)
    -- Resolve the command before checking the descriptor. Missing relations
    -- in a SQL body also matter when the caller has yet to supply its row.
    (rowResult := anonymousSqlRecord r || (namedSqlRow? catalog caller r).isSome)

/-- Composite PL/pgSQL arguments have ordered field descriptors in the procedure context.
The scalar SQL environment retains the original positions of all other parameters. -/
def scalarParameters (r : Routine) : ParameterEnv :=
  if r.body matches .plpgsql _ then (parameters r).filter (fun b => (concreteType b.type).isSome)
  else parameters r

/-- SQL routine parameters are PostgreSQL numbered arguments. A bare '?'
template is not a routine argument declaration. -/
def nativeUses (uses : List Parameter) : Bool :=
  uses.all (fun p => match p with | .numbered n => n > 0 | .anonymous _ => false)

/-- A SQL-language argument is a fallback for a ColumnRef. When the
function and an explicit relation alias have the same spelling, qualified
lookup first tries the alias's columns and whole-row functions. Keep
the actual relation unchanged for star expansion and mutation targets.
Whole-row arguments and unaliased schema qualification need separate rules. -/
def argumentReadScope (r : Routine) (target : Scope) : Option Scope := do
  let arguments := namedScope r
  let visible := target.relations.filter (·.visible)
  guard (!arguments.output.any fun arg => visible.any (·.name == arg.name))
  let output := target.output ++ arguments.output.filter (fun arg => !target.output.any (·.name == arg.name))
  match visible.filter (·.name == r.name) with
  | [] => return {relations := target.relations ++ arguments.relations, output}
  | [rel] =>
    guard (rel.aliased && !rel.nullable &&
      !arguments.output.any fun arg => ["ctid","tableoid","xmin","xmax","cmin","cmax"].contains arg.name)
    return {target with output, starOutput := some (target.starOutput.getD target.output)}
  | _ => none

/-- PostgreSQL expands a star against actual relations. A scalar target can
also refer to a function parameter that is absent from the query namespace. -/
def itemScope (readScope target : Scope) : Advanced.SelectItem → Scope
  | .all .. => target
  | .expression .. => readScope

inductive ArgumentItems (profile : Profile) (catalog : Catalog) (r : Routine) (readScope target : Scope) (selecting : Bool) :
    List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | conditional (inSelect : selecting = true)
      (checked : WindowContract.CompoundValid profile catalog (parameters r) target readScope item col uses)
      (tail : ArgumentItems profile catalog r readScope target selecting rest output others) :
      ArgumentItems profile catalog r readScope target selecting (item :: rest) (col :: output) (uses ++ others)
  | positionalWindow (inSelect : selecting = true) (plain : spec.frame = none)
      (checked : WindowContract.StockValid profile catalog (parameters r) readScope spec call operands c uses)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ArgumentItems profile catalog r readScope target selecting rest output others) :
      ArgumentItems profile catalog r readScope target selecting
        (.expression (.pgScalar (.appliedWindow (.inline spec)) (call :: operands)) alias :: rest)
        ({c with name := alias.getD c.name} :: output) (uses ++ others)
  | ranking (inSelect : selecting = true)
      (keys : WindowContract.KeysValid profile catalog (parameters r) readScope (WindowContract.keys w))
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ArgumentItems profile catalog r readScope target selecting rest output others) :
      ArgumentItems profile catalog r readScope target selecting (.expression (.rowNumber w) alias :: rest)
        (WindowContract.rowNumberColumn alias :: output) others
  | framed (inSelect : selecting = true)
      (checked : WindowContract.FramedValid profile catalog (parameters r) target readScope w es c uses)
      (label : ∀ n ∈ alias, n ≠ "")
      (tail : ArgumentItems profile catalog r readScope target selecting items output others) :
      ArgumentItems profile catalog r readScope target selecting (.expression (.pgScalar (.windowed w) es) alias :: items)
        ({c with name := alias.getD c.name} :: output) (uses ++ others)
  | nil : ArgumentItems profile catalog r readScope target selecting [] [] []
  | cons (head : ItemsValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (itemScope readScope target item) [item] cols uses)
      (tail : ArgumentItems profile catalog r readScope target selecting rest output otherUses) :
      ArgumentItems profile catalog r readScope target selecting (item :: rest) (cols ++ output) (uses ++ otherUses)

/-- Analyze a RETURNING projection in the target and argument namespaces
before applying the restriction on a window call at this query level.
A window inside a subquery does not meet this test. -/
structure ReturningWindow (profile : Profile) (catalog : Catalog) (r : Routine)
    (readScope target : Scope) (items : List Advanced.SelectItem) : Prop where
  projection : ∃ output uses, ArgumentItems profile catalog r readScope target true items output uses
  window : items.any WindowContract.direct = true

def returningUsesWindow : Advanced.WithBody → Bool
  | .insert i => i.returning.any WindowContract.direct
  | .update u => u.returning.any WindowContract.direct
  | .delete d => d.returning.any WindowContract.direct
  | _ => false

inductive MutationTail (profile : Profile) (catalog : Catalog) (r : Routine) (target : Scope)
    (predicate : Option Advanced.Expr) (items : List Advanced.SelectItem) : List OutputColumn → List Parameter → Prop where
  | checked (binding : argumentReadScope r target = some readScope)
      (guard : PredicateValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) [] readScope predicate condUses)
      (result : ArgumentItems profile catalog r readScope target false items output uses) :
      MutationTail profile catalog r target predicate items output (condUses ++ uses)

/-- SQL argument binding for row counts, range functions and MERGE.
PostgreSQL binds a named SQL parameter to its positional number only after checking
the input namespace for a column or a whole-row relation. In particular,
a local column must never be turned into a same-named routine argument.
Nested queries have separate scopes and are left untouched. -/
def bindSQLArgument (r : Routine) (target : Scope) : Advanced.Expr → Advanced.Expr
  | .column owner n none =>
    let original := Advanced.Expr.column owner n
    if owner.any (· != r.name) ||
       target.relations.any (fun t => t.visible && t.name == owner.getD n) ||
       (owner.isNone && target.output.any (·.name == n)) then original
    else
      match (inputArgs r).zipIdx.filter (fun (a,_) => a.name == some n) with
      | [(_,i)] => .parameter (.numbered (i + 1))
      | _ => original
  | .binary op lhs rhs => .binary op (bindSQLArgument r target lhs) (bindSQLArgument r target rhs)
  | .unary op arg => .unary op (bindSQLArgument r target arg)
  | .cast arg ty => .cast (bindSQLArgument r target arg) ty
  | e => e

abbrev bindPagination := bindSQLArgument

/-- The first FROM item has no input rows, even for an implicitly lateral
call. Its positional arguments can refer to SQL function parameters.
Do not enter joins, later items, result column declarations or subqueries.
Once the source is bound, its output has priority in the target list. -/
def bindFromArguments (r : Routine) (src : Option Advanced.From) : Option Advanced.From :=
  let call := fun (e : Advanced.Expr) => match e with
    | .call path args => Advanced.Expr.call path (args.map (bindSQLArgument r .empty))
    | other => other
  match src with
  | some (.rangeFunction e alias cols lat ord) =>
    some (.rangeFunction (call e) alias cols lat ord)
  | some (.functionTable spec es) => some (.functionTable spec (es.map call))
  | _ => src

/-- Named arguments form a scalar namespace in source-free target expressions.
Queries with their own FROM namespace use the independent query rules. -/
inductive CommandValid (profile : Profile) (catalog : Catalog) (r : Routine) :
    Advanced.WithBody → List OutputColumn → List Parameter → Prop where
  | query (valid : QueryValid profile catalog (parameters r) [] q output uses) :
      CommandValid profile catalog r (.query q) output uses
  | derived (positional : (inputArgs r).all (·.name.isNone) = true)
      (valid : DerivedQuery.Valid profile catalog (parameters r) q output uses plan) :
      CommandValid profile catalog r (.query q) output uses
  | aggregate (positional : (inputArgs r).all (·.name.isNone) = true)
      (valid : AggregateContract.Derivation profile catalog (parameters r) q output uses) :
      CommandValid profile catalog r (.query q) output uses
  | projectSet (valid : SetReturningContract.Valid profile catalog (parameters r) [] q output uses) :
      CommandValid profile catalog r (.query q) output uses
  | argumentSets (source : SourceValid profile catalog (parameters r) [] (bindFromArguments r src) target sourceUses)
      (bound : argumentReadScope r target = some readScope) (present : items.any SetReturningContract.direct = true)
      (projection : SetReturningContract.Items profile catalog (parameters r) [] readScope items output uses)
      (noStar : items.all (fun i => match i with | .all .. => false | _ => true) = true)
      (predicate : PredicateValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) [] readScope filterExpr filterUses) :
      CommandValid profile catalog r (.query ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩)
        output (uses ++ sourceUses ++ filterUses)
  | arguments (source : SourceValid profile catalog (parameters r) [] (bindFromArguments r src) target sourceUses)
      (bound : argumentReadScope r target = some readScope)
      (nonempty : items ≠ [])
      (projection : ArgumentItems profile catalog r readScope target true items output uses)
      (predicate : PredicateValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) [] readScope filterExpr filterUses)
      (limitValid : PaginationValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (limit.map (bindSQLArgument r target)) limitUses)
      (offsetValid : PaginationValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (offset.map (bindSQLArgument r target)) offsetUses) :
      CommandValid profile catalog r (.query ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],limit,offset,[],offsetFirst⟩)
        output (uses ++ sourceUses ++ filterUses ++ (if offsetFirst then offsetUses ++ limitUses else limitUses ++ offsetUses))
  | namedInsert (header : i.headerAllowed = true) (plain : i.onConflict = none)
      (target : SourceValid profile catalog (parameters r) [] (some (.table i.table i.alias [] i.schema)) scope targetUses)
      (input : MutationContract.InsertInput profile catalog (parameters r) [] (namedScope r) scope.output i.columns i.source writeUses)
      (remaining : MutationTail profile catalog r scope none i.returning output resultUses) :
      CommandValid profile catalog r (.insert i) output (targetUses ++ writeUses ++ resultUses)
  | namedUpdate (single : u.fromSource = none)
      (target : SourceValid profile catalog (parameters r) [] (some (.table u.table u.alias [] u.schema)) scope targetUses)
      (binding : argumentReadScope r scope = some readScope) (nonempty : u.assignments ≠ [])
      (targets : MutationContract.namedTargets scope.output (u.assignments.map Advanced.Assignment.column) = some written)
      (writes : MutationContract.WriteRow profile catalog (parameters r) [] readScope (u.assignments.map Advanced.Assignment.value) written writeUses)
      (remaining : MutationTail profile catalog r scope u.whereClause u.returning output tailUses) :
      CommandValid profile catalog r (.update u) output (targetUses ++ writeUses ++ tailUses)
  | namedDelete (single : d.usingSource = none)
      (target : SourceValid profile catalog (parameters r) [] (some (.table d.table d.alias [] d.schema)) scope targetUses)
      (remaining : MutationTail profile catalog r scope d.whereClause d.returning output tailUses) :
      CommandValid profile catalog r (.delete d) output (targetUses ++ tailUses)
  | mutation (write : ¬ (cmd matches .query _))
      (positional : r.arguments.all (fun a => a.name.isNone) = true)
      (valid : WithContract.BodyValid profile catalog (parameters r) [] cmd output uses) :
      CommandValid profile catalog r cmd output uses

/-- MERGE uses the joined namespace for ON and MATCHED, but only
the source for NOT MATCHED. Reuse the column-first SQL parameter rule
at those read sites. Target names and USING definitions stay untouched. -/
def bindMergeClause (r : Routine) (target source : Scope) (c : MergeWhen) : MergeWhen :=
  let scope := if c.action.matched then target ++ source else source
  let expr := bindSQLArgument r scope
  let action := match c.action with
    | .update xs => .update (xs.map fun x => {x with value := expr x.value})
    | .insert names xs override => .insert names (xs.map expr) override
    | other => other
  ⟨c.condition.map expr,action⟩

theorem bindMergeClause_category (r : Routine) (target source : Scope) (c : MergeWhen) :
    (bindMergeClause r target source c).action.matched = c.action.matched := by
  cases c with
  | mk condition action => cases action <;> rfl

def bindMerge (r : Routine) (target source : Scope) (m : Merge) : Merge :=
  {m with on := bindSQLArgument r (target ++ source) m.on,
          clauses := m.clauses.map (bindMergeClause r target source)}

/-- Both catalogs and aliases used to lower a named argument are
witnessed by source derivations for the original MERGE. The bound child
checks numbered slots at the routine's actual signature. -/
inductive MergeValid (p : Profile) (catalog : Catalog) (r : Routine) (m : Merge) :
    List OutputColumn → List Parameter → Prop where
  | ordinary (child : MutationContract.BodyValid p catalog (parameters r) (.merge m) out uses) :
      MergeValid p catalog r m out uses
  | arguments
      (left : SourceValid p catalog (parameters r) [] (some (.table m.table m.alias [] m.schema)) target tu)
      (right : SourceValid p catalog (parameters r) [] (some m.source) source su)
      (names : argumentReadScope r (target ++ source) = some scope)
      (child : MutationContract.BodyValid p catalog (parameters r)
        (.merge (bindMerge r target source m)) out uses) : MergeValid p catalog r m out uses

/-- SQL-language EXPLAIN examines its child at definition and can run it at
invocation. Its utility result cannot supply the SQL function's return row. -/
inductive ExplainedChild (p : Profile) (catalog : Catalog) (r : Routine) :
    ExplainChild → List Parameter → Prop where
  | written (noInputs : parameters r = []) (child : MutationTreeContract.Valid p catalog [] tree out) :
      ExplainedChild p catalog r (.mutationTree tree) []
  | writtenParameters (lowered : MutationTreeContract.ordinary tree = some command)
      (child : MutationTreeContract.Valid p catalog (parameters r) tree out)
      (slots : MutationContract.BodyValid p catalog (parameters r) command out uses) :
      ExplainedChild p catalog r (.mutationTree tree) uses
  | insert (child : CommandValid p catalog r (.insert i) out uses) : ExplainedChild p catalog r (.insert i) uses
  | update (child : CommandValid p catalog r (.update u) out uses) : ExplainedChild p catalog r (.update u) uses
  | delete (child : CommandValid p catalog r (.delete d) out uses) : ExplainedChild p catalog r (.delete d) uses
  | merge (child : MergeValid p catalog r m out uses) :
      ExplainedChild p catalog r (.merge m) uses
  | writableWith (child : WithContract.Valid p catalog (parameters r) w out uses) :
      ExplainedChild p catalog r (.withStatement w) uses
  | declare (child : CursorContract.DefinitionValid p catalog (parameters r) d out) :
      ExplainedChild p catalog r (.declare d) []
  | refresh (name : CursorContract.nameValid n && ns.all CursorContract.nameValid) :
      ExplainedChild p catalog r (.materialization (.refresh c ns n data)) []

/-- Every command is certified, even when its result is discarded. -/
inductive QueriesValid (profile : Profile) (catalog : Catalog) (r : Routine) :
    List Advanced.WithBody → Option (List OutputColumn) → Prop where
  | nil : QueriesValid profile catalog r [] none
  | cons (head : CommandValid profile catalog r q columns uses)
      (numbered : nativeUses uses = true)
      (tail : QueriesValid profile catalog r qs last) :
      QueriesValid profile catalog r (q :: qs) (last.orElse fun _ => some columns)

/-- SQL-standard bodies reject utility statements during definition.
Quoted SQL admits NOTIFY with a checked channel and payload. Every command
is checked even when a later statement supplies the function result. -/
inductive GeneralCommand (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) (atomic : Bool) :
    RoutineCommand → List OutputColumn → List Parameter → Prop where
  | intermediateReturn (standard : atomic = true)
      (typed : ExprValidCore (QueryValid profile catalog (parameters r)) (parameters r) [] (namedScope r) e t uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog (parameters r)) profile (parameters r)
        [] (namedScope r) e t d) :
      GeneralCommand profile catalog r caller atomic (.intermediateReturn e) [⟨"?column?",projectedType t,projectedCollation e t d⟩] uses
  | ordinary (typed : CommandValid profile catalog r cmd cols uses) :
      GeneralCommand profile catalog r caller atomic (.ordinary cmd) cols uses
  | merge (typed : MergeValid profile catalog r m cols uses) :
      GeneralCommand profile catalog r caller atomic (.merge m) cols uses
  | writableWith (typed : WithContract.Valid profile catalog (parameters r) w cols uses) :
      GeneralCommand profile catalog r caller atomic (.withStatement w) cols uses
  | explain (quoted : atomic = false) (options : ExplainContract.OptionsValid opts)
      (query : CommandValid profile catalog r (.query q) cols uses) :
      GeneralCommand profile catalog r caller atomic (.explain opts q) [] uses
  | explainCommand (quoted : atomic = false) (options : ExplainContract.OptionsValid opts)
      (child : ExplainedChild profile catalog r cmd uses) :
      GeneralCommand profile catalog r caller atomic (.explainCommand opts cmd) [] uses
  | call (quoted : atomic = false) (supplied : caller.registry = some reg)
      (concrete : reg.concrete = true) (arity : cmd.arguments.length ≤ 100)
      (arguments : ExprListValidCore (QueryValid profile catalog (parameters r)) (parameters r) []
        (namedScope r) cmd.arguments types uses)
      (collations : ExprCollationListValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (namedScope r) cmd.arguments types ds)
      (binding : CallContract.Resolved reg cmd (scalarInputs cmd.arguments types) callee)
      (procedure : callee.result = .procedure) (noOutput : outputArgs callee = []) :
      GeneralCommand profile catalog r caller atomic (.procedureCall cmd) [] uses
  | maintenance (quoted : atomic = false)
      (operation : MaintenanceContract.Certificate caller.privileges .active cmd) :
      GeneralCommand profile catalog r caller atomic (.maintenance cmd) [] []
  | declareCursor (quoted : atomic = false) (typed : CursorContract.DefinitionValid profile catalog (parameters r) d output) :
      GeneralCommand profile catalog r caller atomic (.cursor (.declare d)) [] []
  | notify (quoted : atomic = false) (operands : UtilityContract.Valid (.notify name msg) [] []) :
      GeneralCommand profile catalog r caller atomic (.utility (.notify name msg)) [] []

inductive GeneralCommands (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) (atomic : Bool) :
    List RoutineCommand → Option (List OutputColumn) → Prop where
  | nil : GeneralCommands profile catalog r caller atomic [] none
  | cons (head : GeneralCommand profile catalog r caller atomic c cols uses) (numbered : nativeUses uses = true)
      (tail : GeneralCommands profile catalog r caller atomic cs last) :
      GeneralCommands profile catalog r caller atomic (c :: cs) (last.orElse (fun _ => some cols))

/-- A closed namespace of ordinary tables. Erasing the common public
qualifier allows the legacy single-namespace DDL transition to be used
without erasing visibility differences or ignoring a richer snapshot. -/
def closedTableCatalog (catalog : Catalog) (caller : PLpgSQL.Caller) : Bool :=
  caller.tableNamespace.isNone && caller.views.isNone && caller.heaps.isEmpty &&
  caller.foreignTables.isNone && caller.indexes.isNone && caller.materialization.isNone &&
  caller.compositeTypes.isEmpty && caller.catalogObjects.isNone && caller.privileges.isNone &&
  catalog.all (fun t => t.exposeUnqualified && t.schema.all (· == "public"))

def publicTables (catalog : Catalog) : Catalog :=
  catalog.map fun t => { t with schema := none }

/-- All query bindings and the final result are determined before
execution. Deferred table commands see earlier transitions at
invocation, never during definition-time query analysis. -/
def tableStep? : RoutineCommand → Option Advanced.Statement
  | .createTable c => some (.createTable c)
  | .alterTable name actions => some (.alterTable name actions)
  | .dropTable name guard cascade => some (.dropTable name guard cascade)
  | _ => none

def tableCommands (cs : List RoutineCommand) : List Advanced.Statement :=
  cs.filterMap tableStep?

/-- Renaming, altering and dropping a table can invalidate existing
references. Only certify these transitions alongside projections that
cannot contain a reference to any relation. -/
def tableIndependent : Advanced.Query → Bool
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    items.all fun
      | .expression e _ => (e matches .literal _ | .null | .parameter _ | .decimal _ | .column _ _ none)
      | _ => false
  | _ => false

def tablePlan (cs : List RoutineCommand) : Bool :=
  let changing := cs.any fun c => c matches .alterTable .. | .dropTable ..
  !(tableCommands cs).isEmpty && cs.all fun
    | .createTable c => DDLContract.plainDefinition c && !c.columns.isEmpty &&
        c.columns.all fun col => signatureType col.type
    | .alterTable _ [.addColumn col ..] => DDLContract.addableColumn col && signatureType col.type
    | .alterTable _ [.dropColumn _ _ false] | .alterTable _ [.renameTable _]
    | .alterTable _ [.renameColumn ..] | .dropTable _ _ false => true
    | .ordinary (.query q) => !changing || tableIndependent q
    | _ => false

def plannedQueries (cs : List RoutineCommand) : List RoutineCommand :=
  cs.filter fun c => (tableStep? c).isNone

def tablePlanResult (cs : List RoutineCommand) (last : Option (List OutputColumn)) :=
  if (cs.getLast?.bind tableStep?).isSome then some [] else last

inductive TableInvocations (p : Profile) : Catalog → List Advanced.Statement → Prop where
  | nil : TableInvocations p catalog []
  | cons (created : DDLContract.Certificate p catalog [] cmd)
      (rest : TableInvocations p created.outputCatalog more) :
      TableInvocations p catalog (cmd :: more)

/-- SQL function result checking uses assignment coercion. The six stock
numeric types have implicit or assignment casts in both directions. Array
coercions follow their elements, and string destinations permit CoerceViaIO.
A successful declaration says nothing about overflow at execution. -/
def sqlResultAssignable (source target : ScalarType) : Bool :=
  match source, target with
  | .array a, .array b => sqlResultAssignable a b
  | _, _ => implicitCast source target ||
    (source.numericRank.isSome && target.numericRank.isSome) ||
    (target.isString && !(source matches .catalogAtom _))

def queryResult (result : RoutineResult) (last : Option (List OutputColumn)) : Bool :=
  match result, last with
  | .setOf target, some [column] | .scalar target, some [column] => (routineType target).any (sqlResultAssignable column.type.base)
  | .setOf _, _ | .scalar _, _ => false
  | _, _ => true

/-- SQL RETURN is transformed as a SELECT target. An untyped NULL or string
therefore resolves to text before the function result coercion. -/
def exprResult (result : RoutineResult) (type : ExprType) : Bool :=
  match result with
  | .setOf target | .scalar target => (routineType target).any (sqlResultAssignable (projectedType type).base)
  | _ => true

/-- SQL-language OUT results are taken from the final statement in ordinal
order. Their input namespace includes IN and INOUT arguments alone. -/
def bodyOutputFits (r : Routine) (last : Option (List OutputColumn)) : Bool :=
  if (outputArgs r).isEmpty then
    match r.result with
    | .setOf t => sqlVoidType r t || queryResult r.result last
    | _ => queryResult r.result last
  else
  match outputColumns? r, last with
  | some dest, some cols => dest.length == cols.length && (cols.zip dest).all (fun (c,d) =>
      sqlResultAssignable c.type.base d.type.base)
  | _, _ => false

/-- PostgreSQL's SQL-language validator applies assignment coercion
to the fields of a resolved row result. These families have a closed set
of built-in assignment paths. Type modifiers constrain the value at
execution, independently of whether a path exists. -/
private def assignmentFamily : ScalarType → Bool
  | .catalogAtom _ => false
  | .array e => assignmentFamily e
  | _ => true

private def fieldPath (source target : ScalarType) : Bool :=
  match source, target with
  | .array a, .array b => fieldPath a b
  | _, _ =>
    let a := source.unmodified
    let b := target.unmodified
    a == b || b.isString || (a.numericRank.isSome && b.numericRank.isSome) ||
      (a.isBitString && b.isBitString) || match a, b with
      | .json, .jsonb | .jsonb, .json
      | .date, .timestamp _ | .date, .timestampTZ _
      | .timestamp _, .date | .timestamp _, .time _ | .timestamp _, .timestampTZ _
      | .timestampTZ _, .date | .timestampTZ _, .timestamp _ | .timestampTZ _, .time _ | .timestampTZ _, .timeTZ _
      | .interval _, .time _ | .time _, .interval _
      | .time _, .timeTZ _ | .timeTZ _, .time _ => true
      | _, _ => false

def fieldAssignment? (source target : ScalarType) : Option Bool :=
  if source == target then some true
  else if assignmentFamily source && assignmentFamily target then some (fieldPath source target)
  else none

/-- A single record-valued expression can supply a tuple without its
attributes appearing as individual targets. Require ordinary scalar
projections before refuting a width mismatch. A missing descriptor
is never evidence that an assignment fails. -/
def rowAssignment? (expected : List OutputColumn) (last : Option (List OutputColumn)) : Option Bool := do
  let cols ← last
  guard (!cols.isEmpty && !expected.isEmpty)
  if cols.length != expected.length then
    guard (cols.length > 1 || cols.all fun col => assignmentFamily col.type.base)
    return false
  let paths ← (cols.zip expected).mapM fun (a,b) => fieldAssignment? a.type.base b.type.base
  return paths.all id

/-- Named composites bind at definition. Anonymous RECORD needs the
descriptor supplied by the caller at invocation. Both use positional
assignment with the destination's field names and collations. -/
def bodyOutputFitsAt (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller)
    (last : Option (List OutputColumn)) : Bool :=
  if anonymousSqlRecord r then
    caller.expectedRecord.any fun fields => rowAssignment? fields last == some true
  else
    match namedSqlRow? catalog caller r with
    | some expected => rowAssignment? expected last == some true
    | none => bodyOutputFits r last

theorem anonymousRowMismatch {r : Routine} {caller : PLpgSQL.Caller} (anon : anonymousSqlRecord r = true)
    (supplied : caller.expectedRecord = some fields) (bad : rowAssignment? fields last = some false) :
    bodyOutputFitsAt catalog r caller last = false := by
  simp [bodyOutputFitsAt, anon, supplied, bad]

theorem namedRowMismatch {r : Routine} (named : namedSqlRow? catalog caller r = some fields)
    (ordinary : anonymousSqlRecord r = false) (bad : rowAssignment? fields last = some false) :
    bodyOutputFitsAt catalog r caller last = false := by
  simp [bodyOutputFitsAt, ordinary, named, bad]

def bodyExprFits (r : Routine) (t : ExprType) : Bool :=
  if (outputArgs r).isEmpty then exprResult r.result t
  else bodyOutputFits r (some [⟨"?column?",projectedType t,(projectedType t).base.defaultCollation⟩])

inductive ReturnValid (profile : Profile) (catalog : Catalog) (r : Routine) : Advanced.Expr → Prop where
  | expression (typed : ExprValidCore (QueryValid profile catalog (parameters r)) (parameters r)
        [] (namedScope r) e type uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog (parameters r)) profile (parameters r)
        [] (namedScope r) e type derivation)
      (numbered : nativeUses uses = true) (result : bodyExprFits r type = true) :
      ReturnValid profile catalog r e

inductive TriggerKind where | data | event
  deriving Repr, BEq, DecidableEq

def pseudoTrigger? (t : DataType) : Option TriggerKind := do
  guard t.modifiers.isEmpty
  let .named schema name := t.name | none
  guard (schema.isNone || schema == some "pg_catalog")
  match name with | "trigger" => return .data | "event_trigger" => return .event | _ => none

def triggerKind? (r : Routine) : Option TriggerKind :=
  match r.result with | .scalar t | .setOf t => pseudoTrigger? t | _ => none

def triggerLocals (kind : TriggerKind) : PLpgSQL.Locals :=
  let variables : List (Name × ScalarType) := match kind with
    | .event => [("tg_event", .text), ("tg_tag", .text)]
    | .data => [("tg_name", .name), ("tg_when", .text), ("tg_level", .text), ("tg_op", .text),
        ("tg_relid", .catalogAtom .oid), ("tg_relname", .name), ("tg_table_name", .name),
        ("tg_table_schema", .name), ("tg_nargs", .int32), ("tg_argv", .array .text)]
  variables.map fun (n,t) => ⟨n,⟨t,true⟩,false,none⟩

/-- A single indexed parameter. Both aliases point to the same input. -/
def plInput? (catalog : Catalog) (caller : PLpgSQL.Caller) (ctx : PLpgSQL.Context)
    (indexed : RoutineArgument × Nat) : Option PLpgSQL.Context := do
  let (arg,idx) := indexed
  guard (!arg.name.any (fun name => name.startsWith "$"))
  let names := ("$" ++ toString (idx + 1)) :: arg.name.toList
  if let some ty := routineType arg.type then
    let vars := names.map (fun n => (⟨n,⟨ty,true⟩,false,none⟩ : PLpgSQL.Local))
    let aliases := (arg.name.filter (· != "found")).toList.map fun n => (n,"$" ++ toString (idx + 1))
    return {ctx with arguments := ctx.arguments ++ vars, argumentAliases := aliases ++ ctx.argumentAliases}
  let cols ← compositeInput? catalog caller arg
  let visible := names.filter (· != "found")
  guard (visible.all fun n => decide (PLpgSQL.recordShape ctx n cols))
  return visible.foldl (fun c n => c.withMutableRow n false cols) ctx

/-- Retain the original order of failures. In particular the polymorphic
element descriptor and routine properties precede every input binding. -/
def withPLInputs (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller)
    (finish : PLpgSQL.Context → Option PLpgSQL.Context) : Option PLpgSQL.Context := do
  let fields ← if arrayPolymorphic r then some <$> (caller.arrayInvocation >>= PLpgSQL.ArrayInvocation.descriptor?) else pure none
  let behavior ← (functionBehavior r).toOption
  let nonAtomic := !caller.atomic && r.result == .procedure && !behavior.securityDefiner
  let base : PLpgSQL.Context := {catalog, label := some r.name, arrayFields := fields, nonAtomic, registry := caller.registry, catalogObjects := caller.catalogObjects, settings := caller.settings, materialization := caller.materialization, placement := caller.placement, indexes := caller.indexes, foreign := caller.foreign, foreignTables := caller.foreignTables, extensions := caller.extensions, callables := caller.callables, routineCreation := caller.routineCreation, tableNamespace := caller.tableNamespace, views := caller.views, heaps := caller.heaps, strictMultiAssignment := caller.strictMultiAssignment, compositeTypes := caller.compositeTypes}
  let context ← (if fields.isSome then [] else allArgs r).zipIdx.foldlM (init := base) (plInput? catalog caller)
  finish context

def plInputs? (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller) :=
  withPLInputs r catalog caller some

def plResults? (r : Routine) (caller : PLpgSQL.Caller)
    (context : PLpgSQL.Context) : Option PLpgSQL.Context := do
  if let some kind := triggerKind? r then
    guard (r.arguments.isEmpty && !(r.result matches .setOf _))
    let base := {context with arguments := triggerLocals kind}
    match kind with
    | .event => return base
    | .data =>
      let ctx := (base.withRecord "new" []).withRecord "old" []
      return {ctx with triggerImages := ["new","old"], rowResult := some .triggerUnknown}
  if !(outputArgs r).isEmpty then
    let cols ← outputColumns? r
    let set := effectiveResult r matches .setOf _
    return {context with outputVariables := true, rowSet := set, rowResult := if set then some (.named cols) else none}
  let (ty, returnsSet) ← match r.result with
    | .setOf ty => pure (some ty,true)
    | .scalar ty => pure (some ty,false)
    | _ => pure (none,false)
  let some t := ty | return context
  if let some base := routineType t then
    return if returnsSet then {context with setElement := some base} else {context with result := some base}
  let .named schema name := t.name | none
  let result ← if name == "record" && (schema.isNone || schema == some "pg_catalog") then pure ((caller.expectedRecord.map PLpgSQL.RowResult.named).getD .record)
    else PLpgSQL.RowResult.named <$> context.compositeRow? schema name
  return {context with rowResult := some result, rowSet := returnsSet}

/-- Parameters have a permanent positional alias. Named parameters may also
be referenced by the routine's implicit outer block label. The automatic
FOUND variable hides a same-named argument, whose positional alias survives. -/
def plContext? (r : Routine) (catalog : Catalog := []) (caller : PLpgSQL.Caller := {}) : Option PLpgSQL.Context :=
  withPLInputs r catalog caller (plResults? r caller)

/-- The original single-pass context builder agrees extensionally with
binding the inputs first and checking the result in the resulting context. -/
theorem plContext_staged (r : Routine) (catalog : Catalog) (caller : PLpgSQL.Caller) :
    plContext? r catalog caller = (plInputs? r catalog caller).bind (plResults? r caller) := by
  cases h : arrayPolymorphic r <;> simp [plContext?, plInputs?, withPLInputs, h, Option.bind_assoc]

/-- One firing on an ordinary table. Transition relations are read-only
ephemeral named relations from an AFTER trigger on a single event. -/
structure TriggerSite where
  schema : Name
  table : Name
  operation : String
  timing : String
  rowLevel : Bool
  oldTable : Option Name := none
  newTable : Option Name := none
  deriving Repr, BEq, Inhabited

def TriggerSite.valid (site : TriggerSite) : Bool :=
  ["insert","update","delete","truncate"].contains site.operation && ["before","after"].contains site.timing &&
  !(site.operation == "truncate" && site.rowLevel) &&
  (site.oldTable.isNone || (site.timing == "after" && ["delete","update"].contains site.operation)) &&
  (site.newTable.isNone || (site.timing == "after" && ["insert","update"].contains site.operation)) &&
  (site.oldTable.isNone || site.oldTable != site.newTable)

/-- Temporary transition relations occupy the SELECT namespace. Physical
mutation target lookup still uses the supplied base catalog. -/
def triggerContext? (r : Routine) (catalog : Catalog) (site : TriggerSite) (caller : PLpgSQL.Caller := {}) : Option PLpgSQL.Context := do
  guard (triggerKind? r == some .data && site.valid)
  let ctx ← plContext? r catalog caller
  let [table] := catalog.filter (·.matchesReference site.table (some site.schema)) | none
  let cols ← PLpgSQL.tableRow? catalog (some site.schema) site.table
  guard (!cols.isEmpty && decide (PLpgSQL.recordShape ctx "new" cols) && decide (PLpgSQL.recordShape ctx "old" cols))
  let names := site.oldTable.toList ++ site.newTable.toList
  guard (names.all fun n => exactIdentifier n && !catalog.any (·.name == n))
  let colsRead := table.columns.map fun c => ({name := c.name, type := c.type, nullable := some true} : Column)
  let tables := names.map fun name => ({name, columns := colsRead, columnCollations := table.columnCollations} : CatalogTable)
  let ctx := (ctx.withMutableRow "new" false cols).withMutableRow "old" false cols
  return {ctx with rowResult := some (.triggerRow cols), activeTable := some (site.schema,site.table), transitionTables := tables}

structure TriggerCertificate (profile : Profile) (catalog : Catalog) (r : Routine) (site : TriggerSite) (caller : PLpgSQL.Caller := {}) where
  block : PLProgram
  context : PLpgSQL.Context
  language : r.body = .plpgsql block
  header : headerSupported r = true
  bodyAccess : bodyAccessSupported r = true
  siteContext : triggerContext? r catalog site caller = some context
  environment : WellFormedEnvironment catalog (parameters r)
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog (parameters r)
  statements : PLpgSQL.Compiled profile context context.entryLocals block
  returns : ¬ PLpgSQL.FallsThrough block

/-- An SQL function returning one application, including the single-row SELECT
used by the upstream SQL/PL recursive pair to prevent inlining. -/
def functionReturn? : RoutineBody → Option (List Name × List Advanced.Expr)
  | .directReturn (.call names args) | .atomic [] (some (.call names args)) =>
      some (names,args)
  | .quoted [.query ⟨.select ⟨[.expression (.call names args) _],none,none,[],none,false,[]⟩,[],
      false,[],limit,none,[],false⟩] =>
      if limit.isNone || limit == some (1 : Advanced.Expr) then some (names,args) else none
  | _ => none

/-- ParseFuncOrColumn checks the supplied operand count after the
arguments are transformed and before searching for overloads. -/
inductive OversizedApplication (profile : Profile) (catalog : Catalog) (r : Routine) : Prop where
  | call (shape : functionReturn? r.body = some ([name],args)) (size : args.length > 100)
      (arguments : ExprListValidCore (QueryValid profile catalog (parameters r)) (parameters r) []
        (namedScope r) args types uses)
      (effects : ExprCollationListValidCore (QueryValid profile catalog (parameters r)) profile
        (parameters r) [] (namedScope r) args types collations)
      (numbered : nativeUses uses = true) : OversizedApplication profile catalog r

/-- A single anonymous ROW can supply a multi-OUT descriptor. Analyze the
literal fields as individual expressions in the same scope, without FROM,
ordering, or grouping. This is a single record, not several SQL targets. -/
def outputRowQuery? (r : Routine) : Option Advanced.Query := do
  guard ((outputArgs r).length > 1 && r.result == .inferredOutput && r.arguments.all (·.mode == .output))
  let .quoted [.query ⟨.select ⟨[.expression (.row fields) _],none,none,[],none,false,[]⟩,
                       [],false,[],none,none,[],false⟩] := r.body | none
  guard (!fields.isEmpty && fields.all fun e => e matches .literal (.int _) | .decimal _ | .literal (.bool _))
  let sel : Advanced.Select := {items := fields.map (fun e => .expression e none)}
  return {body := .select sel}

/-- For a record-valued target, PostgreSQL compares the tuple descriptor
at the call boundary, without assignment casts between individual fields.
Limit this rule to scalar types with distinct built-in OIDs. -/
def outputRowFits? (r : Routine) (fields : List OutputColumn) : Option Bool := do
  let expected ← outputColumns? r
  let types := fun (cols : List OutputColumn) => cols.map (fun c => c.type.base.unmodified)
  let actual := types fields
  let declared := types expected
  guard ((actual ++ declared).all (fun t => t == .bool || t.numericRank.isSome))
  return actual == declared

inductive BodyValidIn (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) : RoutineBody → Prop where
  | outputRow (shape : outputRowQuery? r = some q)
      (valid : CommandValid profile catalog r (.query q) fields uses) (numbered : nativeUses uses = true)
      (fits : outputRowFits? r fields = some true) : BodyValidIn profile catalog r caller r.body
  | registeredReturn (shape : functionReturn? body = some (names,args)) (supplied : caller.registry = some reg)
      (arguments : ExprListValidCore (QueryValid profile catalog (parameters r)) (parameters r) []
        (namedScope r) args types uses)
      (collations : ExprCollationListValidCore (QueryValid profile catalog (parameters r)) profile (parameters r) []
        (namedScope r) args types derivations)
      (numbered : nativeUses uses = true) (binding : CallContract.FunctionBinding reg names args (scalarInputs args types) callee)
      (result : callee.result = .scalar declared) (oid : routineType declared = some t)
      (scalar : r.result = .scalar rt) (fits : bodyExprFits r (some ⟨t.unmodified,true⟩) = true) :
      BodyValidIn profile catalog r caller body
  | atomicCommands (commands : GeneralCommands profile catalog r caller true cs last) (result : bodyOutputFits r last = true) :
      BodyValidIn profile catalog r caller (.atomicCommands cs none)
  | atomicCommandsReturn (commands : GeneralCommands profile catalog r caller true cs last) (result : ReturnValid profile catalog r e) :
      BodyValidIn profile catalog r caller (.atomicCommands cs (some e))
  | quotedTables (closed : closedTableCatalog catalog caller = true)
      (shape : tablePlan cs = true)
      (queries : GeneralCommands profile catalog r caller false (plannedQueries cs) last)
      (result : bodyOutputFitsAt catalog r caller (tablePlanResult cs last) = true)
      (steps : TableInvocations profile (publicTables catalog) (tableCommands cs)) :
      BodyValidIn profile catalog r caller (.quotedCommands cs)
  | quotedCommands (commands : GeneralCommands profile catalog r caller false cs last) (result : bodyOutputFitsAt catalog r caller last = true) :
      BodyValidIn profile catalog r caller (.quotedCommands cs)
  | direct (valid : ReturnValid profile catalog r e) : BodyValidIn profile catalog r caller (.directReturn e)
  | atomicQuery (valid : QueriesValid profile catalog r qs last) (result : bodyOutputFits r last = true) :
      BodyValidIn profile catalog r caller (.atomic qs none)
  | atomicReturn (commands : QueriesValid profile catalog r qs last) (valid : ReturnValid profile catalog r e) :
      BodyValidIn profile catalog r caller (.atomic qs (some e))
  | quoted (valid : QueriesValid profile catalog r qs last) (result : bodyOutputFitsAt catalog r caller last = true) :
      BodyValidIn profile catalog r caller (.quoted qs)
  | plpgsql (signature : plContext? r catalog caller = some ctx)
      (valid : PLpgSQL.Compiled profile ctx ctx.entryLocals block)
      (returns : ctx.needsReturn = true → ¬ PLpgSQL.FallsThrough block) :
      BodyValidIn profile catalog r caller (.plpgsql block)
  | plpgsqlCaught (signature : plContext? r catalog caller = some ctx)
      (valid : PLpgSQL.Compiled profile ctx ctx.entryLocals block)
      (entry : ctx.canReadDiagnostics = false)
      (returns : PLpgSQL.SelectedExit block.core) :
      BodyValidIn profile catalog r caller (.plpgsql block)

abbrev BodyValid (profile : Profile) (catalog : Catalog) (r : Routine) := BodyValidIn profile catalog r {}

structure ConcreteCertificate (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller := {}) : Prop where
  environment : WellFormedEnvironment catalog (scalarParameters r)
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog (scalarParameters r)
  header : headerSupportedAt catalog caller r = true
  bodyAccess : bodyAccessSupported r = true
  defaults : DefaultsValid profile catalog r r.defaults
  body : BodyValidIn profile catalog r caller r.body

inductive Certificate (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller := {}) : Prop where
  | atInvocation (resolution : invocationRoutine r caller.routineInvocationTypes (arrayPolymorphic r) caller.enumInvocation = .ok concrete)
      (checked : ConcreteCertificate profile catalog concrete caller) : Certificate profile catalog r caller

structure DeclaredCertificate (p : Profile) (catalog : Catalog) (source : Routine) (caller : PLpgSQL.Caller := {}) where
  effective : Routine
  resolution : resolveSignature catalog source = .ok effective
  valid : Certificate p catalog effective caller

end SQLean.RoutineContract
