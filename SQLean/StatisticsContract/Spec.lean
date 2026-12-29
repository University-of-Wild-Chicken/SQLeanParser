import SQLean.PrivilegeContract.Spec

namespace SQLean.StatisticsContract
open Advanced SelectContract

def profileName := "sqlean-pg16-extended-statistics-v0.1"

inductive Definition where
  | stored (sql : String)
  | expression (expr : Advanced.Expr)
  deriving Repr, BEq, Inhabited

structure Entry where
  schema : Name
  name : Name
  owner : Name
  table : PrivilegeContract.ObjectId
  keys : List Name
  kinds : List String
  expressions : List Definition
  target : Int
  deriving Repr, BEq, Inhabited

structure State where
  creationSchema : Name
  createSchemas : List Name
  entries : List Entry
  deriving Repr, BEq, Inhabited

def kindCodes := [("ndistinct","d"),("dependencies","f"),("mcv","m")]

def wellFormed (p : PrivilegeContract.State) (s : State) : Bool :=
  PrivilegeContract.wellFormed p && p.usableSchemas.contains s.creationSchema &&
  s.createSchemas.Nodup && s.createSchemas.all p.namespaces.contains &&
  (s.entries.map (fun e => (e.schema,e.name))).Nodup && s.entries.all (fun e =>
    PrivilegeContract.nameOK e.name && p.namespaces.contains e.schema && p.roles.contains e.owner &&
    e.table.kind == .table && p.objects.any (fun t => t.id == e.table && e.keys.all t.columns.contains) &&
    e.keys.Nodup && e.kinds == (["d","f","m","e"].filter e.kinds.contains) &&
    e.kinds.contains "e" == !e.expressions.isEmpty && e.target >= -1 && e.target <= 10000)

inductive Error where
  | outside | relation | crossDatabase | missingSchema | missing | duplicate | privilege | low | lookup | upperArity | lowerArity
  | singleKind | badKind | duplicateColumn | systemColumn | unsortable
  deriving Repr, BEq, DecidableEq

private def findEntry (s : State) (path : List Name) (n : Name) : Option Entry :=
  path.findSome? (fun ns => s.entries.find? (fun e => e.name == n && e.schema == ns))

def alter (p : PrivilegeContract.State) (s : State) (ns : List Name) (ifExists : Bool) (target : Int) : Except Error State := do
  if target < -1 then throw .low
  if let [sc,_] := ns then
    unless p.namespaces.contains sc do
      if sc == "pg_temp" then throw .lookup
      if ifExists then return s else throw .missingSchema
  let (path,n) ← match ns with
    | [n] => pure (p.searchPath,n)
    | [sc,n] => if p.usableSchemas.contains sc then pure ([sc],n) else throw .lookup
    | _ => throw .lookup
  let some old := findEntry s path n | if ifExists then return s else throw .missing
  unless old.owner == p.currentUser do throw .privilege
  return {s with entries := s.entries.map fun e => if e == old then {e with target := min target 10000} else e}

def sourceObject (p : PrivilegeContract.State) (source : From) : Except Error PrivilegeContract.Object := do
  let .table n none [] schema := source | throw .outside
  let some t := PrivilegeContract.resolve p .table ⟨n,schema,none⟩ | throw .lookup
  unless t.owner == p.currentUser do throw .privilege
  if t.id.schema == some "pg_catalog" then throw .privilege
  return t

def StatisticsExpr : StatisticsElement → Advanced.Expr
  | .column n => .column none n
  | .expression e => e

/-- PostgreSQL clamps precisions above six. Retain only syntax that
preserves the SQL value function and its exact typmod. -/
def exactSQLValue : ContextValue → Bool
  | .currentTime p | .currentTimestamp p | .localTime p | .localTimestamp p => p.all (· ≤ 6)
  | _ => true

/-- PostgreSQL stores bare Vars as attribute numbers, even inside parentheses.
The covered non-Var constructors retain an expression node after analysis. -/
def keyName (e : StatisticsElement) : Except Error (Option Name) :=
  match StatisticsExpr e with
  | .column _ n _ => pure (some n)
  | .binary .. | .concat .. | .isNull .. | .regex .. | .pattern .. | .decimal .. | .literal (.bool _) | .literal (.int _) => pure none
  | .contextValue v => if exactSQLValue v then pure none else throw .outside
  | _ => throw .outside

def chooseName (s : State) (table : PrivilegeContract.Object) (ns : List Name)
    (els : List StatisticsElement) : Except Error (Name × Name) := do
  match ns with
  | [n] => return (s.creationSchema,n)
  | [sc,n] => return (sc,n)
  | [] =>
    let some sc := table.id.schema | throw .outside
    let part := String.intercalate "_" (els.map fun | .column n => n | .expression _ => "expr")
    let stem := table.id.name ++ "_" ++ part ++ "_stat"
    let some n := (List.range (s.entries.length+1)).map (fun i => if i == 0 then stem else stem ++ toString i)
      |>.find? (fun n => (findEntry s [sc] n).isNone) | throw .outside
    unless PrivilegeContract.nameOK n do throw .outside
    return (sc,n)
  | _ => throw .lookup

/-- In this fragment PostgreSQL retains every operator application, and each Var
binds to the same relation regardless of its written qualification. -/
inductive ExpressionIdentity where
  | column (name : Name)
  | int (value : Int)
  | bool (value : Bool)
  | sqlValue (v : ContextValue)
  | binary (op : BinOp) (left right : ExpressionIdentity)
  | isNull (value : ExpressionIdentity) (negated : Bool)
  deriving DecidableEq, BEq

def expressionIdentity : Advanced.Expr → Option ExpressionIdentity
  | .column _ n _ => some (.column n)
  | .literal (.int i) => if i ≤ 2147483647 then some (.int i) else none
  | .literal (.bool b) => some (.bool b)
  | .contextValue v => if exactSQLValue v then some (.sqlValue v) else none
  | .binary op l r => do
    guard (op != .and && op != .or)
    return .binary op (← expressionIdentity l) (← expressionIdentity r)
  | .isNull x neg => return .isNull (← expressionIdentity x) neg
  | _ => none

def dimensions (kinds : List Name) (els : List StatisticsElement)
    (slots : List (Option Name)) : Except Error Unit := do
  let keys := slots.filterMap id
  let exprCount := slots.length - keys.length
  if els.length == 1 && exprCount == 1 && !kinds.isEmpty then throw .singleKind
  unless kinds.all (kindCodes.map Prod.fst).contains do throw .badKind
  if els.length < 2 && exprCount != 1 then throw .lowerArity
  unless keys.Nodup do throw .duplicateColumn

def create (p : PrivilegeContract.State) (s : State) (t : PrivilegeContract.Object)
    (ns : List Name) (conditional : Bool) (kinds : List Name) (els : List StatisticsElement)
    (output : List OutputColumn) : Except Error State := do
  let (schema,name) ← chooseName s t ns els
  unless p.namespaces.contains schema do throw .lookup
  unless s.createSchemas.contains schema do throw .privilege
  if (findEntry s [schema] name).isSome then
    if conditional then return s else throw .duplicate
  if els.length > 8 then throw .upperArity
  let slots ← els.mapM keyName
  let keys := slots.filterMap id
  let exprCount := slots.length - keys.length
  let expressions := (els.zip slots).filterMap fun (e,k) =>
    if k.isNone then some (Definition.expression (StatisticsExpr e)) else none
  unless output.length == els.length do throw .outside
  unless keys.all t.columns.contains do throw .lookup
  if els.length > 1 || exprCount == 0 then
    unless output.all (·.type.base.orderable) do throw .unsortable
  dimensions kinds els slots
  if exprCount > 1 then
    let exprs := (els.zip slots).filterMap fun (el,k) => if k.isNone then some (StatisticsExpr el) else none
    let some ids := exprs.mapM expressionIdentity | throw .outside
    unless ids.Nodup do throw .duplicateColumn
  let enabled := kindCodes.filter fun (k,_) => if kinds.isEmpty then els.length >= 2 else kinds.contains k
  let entry := Entry.mk schema name p.currentUser t.id (t.columns.filter keys.contains)
    (enabled.map Prod.snd ++ if exprCount == 0 then [] else ["e"]) expressions (-1)
  return {s with entries := s.entries ++ [entry]}

def items (els : List StatisticsElement) := els.map (fun e => Advanced.SelectItem.expression (StatisticsExpr e) none)

def expressionItems (els : List StatisticsElement) : List Advanced.SelectItem :=
  els.filterMap fun
    | .column _ => none
    | .expression e => some (.expression e none)

def resolvedColumns (catalog : Catalog) (source : From) : List (Option Name × Name × List Name) :=
  match source with
  | .table n _ _ schema => (catalog.filter (fun t => t.matchesReference n schema)).map
      (fun t => (t.schema,t.name,t.columns.map Column.name))
  | _ => []

/-- ProcessUtility checks the FROM list and RangeVar node before opening a relation.
The analyzer binds expression Vars to the relation's own name, independently of aliases. -/
def simpleSource : StatisticsDDL → Bool
  | .create _ _ _ _ (.table ..) | .createSources _ _ _ _ [.relation _ _ _ none] | .alter .. => true
  | _ => false

def normalize (p : PrivilegeContract.State) : StatisticsDDL → Except Error StatisticsDDL
  | .create ns guard kinds els (.table n _ _ sc) => pure (.create ns guard kinds els (.table n none [] sc))
  | .createSources ns guard kinds els [.relation t _ _ none] => do
    unless t.database.all (· == p.database) do throw .crossDatabase
    return .create ns guard kinds els (.table t.name none [] t.schema)
  | .alter ns guard target => pure (.alter ns guard target)
  | _ => throw .relation

def bare (els : List StatisticsElement) :=
  els.all fun | .column _ => true | .expression _ => false

def namedExisting (p : PrivilegeContract.State) (s : State) (t : PrivilegeContract.Object)
    (ns : List Name) (els : List StatisticsElement) : Bool :=
  match chooseName s t ns els with
  | .error _ => false
  | .ok (sc,n) => !ns.isEmpty && sc != "pg_temp" && p.namespaces.contains sc &&
      s.createSchemas.contains sc && s.entries.any (fun e => e.schema == sc && e.name == n)

inductive BaseTransition (profile : Profile) (tables : Catalog) (p : PrivilegeContract.State) (s : State) :
    StatisticsDDL → State → Prop where
  | alterTarget (step : alter p s name conditional target = .ok after) :
    BaseTransition profile tables p s (.alter name conditional target) after
  /-- A preexisting explicitly named statistics object can short-circuit
  bare attribute lookup. Parenthesized expressions have already been bound. -/
  | existingName (relation : sourceObject p source = .ok obj)
      (identity : resolvedColumns tables source = [(obj.id.schema,obj.id.name,obj.columns)])
      (input : SourceValid profile tables [] [] (some source) scope [])
      (expressions : ItemsValidCore NoSubqueries profile [] [] scope (expressionItems els) output [])
      (existsName : namedExisting p s obj name els = true) :
    BaseTransition profile tables p s (.create name true kinds els source) s
  | createObject (relation : sourceObject p source = .ok obj)
      (identity : resolvedColumns tables source = [(obj.id.schema,obj.id.name,obj.columns)])
      (input : SourceValid profile tables [] [] (some source) scope [])
      (fields : ItemsValidCore NoSubqueries profile [] [] scope (items els) output [])
      (step : create p s obj name conditional kinds els output = .ok after) :
    BaseTransition profile tables p s (.create name conditional kinds els source) after

inductive Transition (profile : Profile) (tables : Catalog) (p : PrivilegeContract.State) (s : State) :
    StatisticsDDL → State → Prop where
  | analyzed (single : simpleSource cmd = true) (range : normalize p cmd = .ok base)
      (step : BaseTransition profile tables p s base after) : Transition profile tables p s cmd after

theorem non_table_excludes_transition (h : simpleSource cmd = false)
    (step : Transition profile tables p s cmd after) : False := by
  cases step with
  | analyzed single _ _ => simp [h] at single

structure Certificate (profile : Profile) (tables : Catalog) (auth : Option PrivilegeContract.State)
    (state : Option State) (cmd : StatisticsDDL) where
  ownership : PrivilegeContract.State
  before : State
  after : State
  supplied : auth = some ownership ∧ state = some before
  input : wellFormed ownership before = true
  environment : WellFormedEnvironment tables [] ∧ SupportedEnvironment tables [] ∧ CollationEnvironment profile tables
  step : Transition profile tables ownership before cmd after
  output : wellFormed ownership after = true

end SQLean.StatisticsContract
