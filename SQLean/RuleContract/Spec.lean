import SQLean.RuleSyntax
import SQLean.MutationTreeContract.Spec
import SQLean.UtilityRules
namespace SQLean.RuleContract
open Advanced SelectContract
abbrev Definition := RuleDefinition ConstraintRef Advanced.Expr WithBody MutationTree

def profileName := "sqlean-pg16-rule-v0.1"

structure Target where
  schema : Name
  name : Name
  kind : String
  owned : Bool
  systemProtected : Bool
  droppedAttributes : Bool
  deriving Repr, BEq, Inhabited

structure Entry where
  schema : Name
  relation : Name
  name : Name
  event : String
  instead : Bool
  qualified : Bool
  enabled : String
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  searchPath : List Name
  usableSchemas : List Name
  targets : List Target
  rules : List Entry
  deriving Repr, BEq, Inhabited

def legal (ts : Catalog) (s : State) := !s.database.isEmpty && s.searchPath.Nodup &&
  s.searchPath.all s.usableSchemas.contains && (s.targets.map fun t => (t.schema,t.name)).Nodup &&
  s.targets.all (fun t => ts.any fun r => r.schema == some t.schema && r.name == t.name) &&
  (s.rules.map fun r => (r.schema,r.relation,r.name)).Nodup &&
  s.rules.all (fun r => ["SELECT","INSERT","UPDATE","DELETE"].contains r.event && ["O","A","R","D"].contains r.enabled)

def resolve (s : State) (r : ConstraintRef) : Option Target := do
  guard (r.database.all (· == s.database) && r.schema.all s.usableSchemas.contains)
  ((r.schema.map List.singleton).getD s.searchPath).findSome? fun ns => s.targets.find? fun t => t.schema == ns && t.name == r.name

def rowScope (e : RuleEvent) (cols : List OutputColumn) :=
  let old := Scope.ofOutput "old" cols
  let newScope := Scope.ofOutput "new" cols
  match e with | .select | .delete => old | .insert => newScope | .update => old.append newScope

def actionScope (e : RuleEvent) (cols : List OutputColumn) : Scope :=
  if e == .select then .empty else {rowScope e cols with output := []}

def plainInsert (ins : Insert) := ins.onConflict.isNone && ins.returning.isEmpty &&
  ins.alias.isNone && (match ins.source with | .values _ | .valuesWithDefaults _ => true | _ => false)

def ordinaryMutation (s : State) (n : Name) (ns : Option Name) : Bool :=
  (resolve s ⟨n,ns,none⟩).any fun t => ["r","p"].contains t.kind && !(ns.isNone && ["old","new"].contains n)

def actionTarget (s : State) : WithBody → Bool
  | .query _ => true
  | .insert i => ordinaryMutation s i.table i.schema
  | .update u => ordinaryMutation s u.table u.schema
  | .delete d => ordinaryMutation s d.table d.schema

def pseudoName : Advanced.Expr → Option Name
  | .pgScalar (.recordStar [n]) [] | .column (some n) _ none => if ["old","new"].contains n then some n else none
  | _ => none

def allows (e : RuleEvent) (n : Name) : Bool :=
  (n == "old" && (e == .delete || e == .update)) || (n == "new" && (e == .insert || e == .update))

def expandCell (cols : List OutputColumn) (x : Advanced.Expr) : List Advanced.Expr :=
  match x with
  | .pgScalar (.recordStar [n]) [] =>
    if ["old","new"].contains n then cols.map (fun c => .column (some n) c.name) else [x]
  | _ => [x]

def expandInput (cols : List OutputColumn) : InsertSource → InsertSource
  | .values rs => .values (rs.map (·.flatMap (expandCell cols)))
  | .valuesWithDefaults rs => .valuesWithDefaults (rs.map (·.flatMap fun x =>
    match x with | none => [none] | some expr => (expandCell cols expr).map some))
  | src => src

def allowedCells (e : RuleEvent) (row : List Advanced.Expr) :=
  row.all fun x => (pseudoName x).all (allows e)

def allowedInput (e : RuleEvent) : InsertSource → Bool
  | .values rs => rs.all (allowedCells e)
  | .valuesWithDefaults rs => rs.all (fun r => allowedCells e (r.filterMap id))
  | _ => true

def writtenTargets (s : State) : Nat → MutationTree → Bool
  | 0,_ => false
  | fuel+1,t =>
    let ordinary := fun (target : MutationRelation) =>
      (MutationTreeContract.relationName target.path).any fun (n,ns) => ordinaryMutation s n ns
    match t with
    | .selectQuery .. => true
    | .insert i => ordinary i.target
    | .update target .. | .delete target .. => ordinary target
    | .merge .. | .derivedRange .. => false
    | .common _ bs body => bs.all (fun b => writtenTargets s fuel b.2) && writtenTargets s fuel body

def queryResult : MutationTree → Bool
  | .common _ _ body => queryResult body
  | .selectQuery .. | .derivedRange .. => true
  | _ => false

def queryAction : RuleAction WithBody MutationTree → Bool
  | .statement (.query _) => true
  | .mutation t => queryResult t
  | _ => false

/-- A sole, unqualified SELECT OLD.* or NEW.* inside a top-level CTE binds to the event
row. Checking the replacement against the event table establishes that the entire command
otherwise analyzes before PostgreSQL applies its rule-specific CTE prohibition. -/
def transitionCTE (tab : Target) (t : MutationTree) : Option (Name × MutationTree) := do
  let .common false [(hdr,.selectQuery q none)] last := t | none
  let .select sel := q.body | none
  let [.all (some n) none] := sel.items | none
  guard (["old","new"].contains n && q == {body := .select {items := sel.items}})
  let scan : Advanced.Query := {body := .select {items := [.all],source := some (.table tab.name none [] (some tab.schema))}}
  return (n,.common false [(hdr,.selectQuery scan none)] last)

inductive RuleRow (subqueries : SubqueryJudgment) (profile : Profile)
    (params : ParameterEnv) (scope : Scope) :
    CTEEnv → List Advanced.Expr → List ValuesCell → List Parameter → Prop where
  | nil : RuleRow subqueries profile params scope env [] [] []
  | cons (typed : ExprValidCore subqueries params env scope expr type headUses)
      (collation : ExprCollationValidCore subqueries profile params env scope expr type derivation)
      (tail : RuleRow subqueries profile params scope env exprs cells tailUses) :
      RuleRow subqueries profile params scope env (expr :: exprs)
        (valuesCell expr type derivation :: cells) (headUses ++ tailUses)

inductive RuleRows (subqueries : SubqueryJudgment) (profile : Profile)
    (params : ParameterEnv) (scope : Scope) :
    CTEEnv → List (List Advanced.Expr) → List (List ValuesCell) → List Parameter → Prop where
  | nil : RuleRows subqueries profile params scope env [] [] []
  | cons (head : RuleRow subqueries profile params scope env row cells headUses)
      (tail : RuleRows subqueries profile params scope env rows rest tailUses) :
      RuleRows subqueries profile params scope env (row :: rows) (cells :: rest)
        (headUses ++ tailUses)

inductive ActionValid (p : Profile) (ts : Catalog) (s : State) (e : RuleEvent) (cols : List OutputColumn) :
    RuleAction WithBody MutationTree → List OutputColumn → Prop where
  | notify (valid : UtilityContract.Valid (.notify n payload) [] []) : ActionValid p ts s e cols (.notify n payload) []
  | insert (form : plainInsert i = true) (target : ordinaryMutation s i.table i.schema = true)
      (bound : SourceValid p ts [] [] (some (.table i.table none [] i.schema)) dest [])
      (allowed : allowedInput e i.source = true)
      (values : MutationContract.InsertInput p ts [] [] (actionScope e cols) dest.output i.columns (expandInput cols i.source) []) :
      ActionValid p ts s e cols (.statement (.insert i)) []
  | values (allowed : rs.all (allowedCells e) = true)
      (shape : valuesShape (rs.map (·.flatMap (expandCell cols))) = true)
      (rows : RuleRows NoSubqueries p [] (actionScope e cols) [] (rs.map (·.flatMap (expandCell cols))) cells [])
      (types : ValuesColumnsValid 0 (valuesTranspose cells) out) :
      ActionValid p ts s e cols (.statement (.query {body := .values rs})) out
  | written (targets : writtenTargets s depth tree = true)
      (closed : ts.all (fun t => !(["old","new"].contains t.name)) = true)
      (valid : MutationTreeContract.Valid p ts [] tree out) : ActionValid p ts s e cols (.mutation tree) out
  | body (target : actionTarget s b = true)
      (closed : ts.all (fun t => !(["old","new"].contains t.name)) = true)
      (analyzed : WithContract.BodyValid p ts [] [] b out []) :
      ActionValid p ts s e cols (.statement b) out

inductive ActionsValid (p : Profile) (ts : Catalog) (s : State) (e : RuleEvent) (cols : List OutputColumn) :
    List (RuleAction WithBody MutationTree) → List (List OutputColumn) → Prop where
  | nil : ActionsValid p ts s e cols [] []
  | cons (head : ActionValid p ts s e cols a out) (tail : ActionsValid p ts s e cols as os) :
      ActionsValid p ts s e cols (a::as) (out::os)

inductive Error where | kind | privilege | feature | definition | duplicate | viewExists | outside deriving Repr

def resultShape (names : Bool) (stored actual : List OutputColumn) :=
  stored.length == actual.length && (stored.zip actual).all fun (c,o) =>
    (!names || c.name == o.name) && c.type.base.unmodified == o.type.base.unmodified &&
    (c.type.base == o.type.base || c.type.base == c.type.base.unmodified || o.type.base == o.type.base.unmodified)

def install (s : State) (t : Target) (c : Definition) (cols : List OutputColumn)
    (outputs : List (List OutputColumn)) : Except Error (List Entry) := do
  if c.predicate.isSome && c.actions.any (fun a => a matches .notify ..) then throw .definition
  unless ["r","v","m","p"].contains t.kind do throw .kind
  unless t.owned && !t.systemProtected do throw .privilege
  let prior := s.rules.filter fun x => x.schema == t.schema && x.relation == t.name
  if c.event == .select then
    unless ["v","m"].contains t.kind do throw .kind
    unless c.instead && (c.actions.length == 1 && c.actions.all queryAction) && c.predicate.isNone do throw .feature
    if t.droppedAttributes then throw .feature
    let [out] := outputs | throw .outside
    unless resultShape (t.kind != "m") cols out do throw .definition
    if !c.replace && prior.any (·.event == "SELECT") then throw .viewExists
    unless c.name == "_RETURN" do throw .definition
  else
    let returning := (c.actions.zip outputs).filterMap fun (a,out) =>
      if queryAction a || out.isEmpty then none else some out
    if returning.length > 1 || (!returning.isEmpty && (c.predicate.isSome || !c.instead || t.droppedAttributes)) then throw .feature
    if !returning.all (resultShape false cols) then throw .definition
    if c.name == "_RETURN" then throw .definition
  let prev := prior.find? (·.name == c.name)
  if !c.replace && prev.isSome then throw .duplicate
  let next : Entry := ⟨t.schema,t.name,c.name,c.event.sql,c.instead,c.predicate.isSome,(prev.map (·.enabled)).getD "O"⟩
  return (s.rules.filter (fun x => !(x.schema == t.schema && x.relation == t.name && x.name == c.name))) ++ [next]

structure Certificate (p : Profile) (ts : Catalog) (state : Option State) (c : Definition) where
  inventory : State
  target : Target
  scope : Scope
  outputs : List (List OutputColumn)
  after : List Entry
  supplied : state = some inventory
  environment : WellFormedEnvironment ts [] ∧ SupportedEnvironment ts [] ∧ CollationEnvironment p ts
  consistent : legal ts inventory = true
  bound : resolve inventory c.relation = some target
  source : SourceValid p ts [] [] (some (.table target.name none [] (some target.schema))) scope []
  predicate : PredicateValidCore NoSubqueries p [] [] (rowScope c.event scope.output) c.predicate []
  actions : ActionsValid p ts inventory c.event scope.output c.actions outputs
  transition : install inventory target c scope.output outputs = .ok after
  successor : legal ts {inventory with rules := after} = true
end SQLean.RuleContract
