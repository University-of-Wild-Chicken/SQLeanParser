import SQLean.VisibleScalar.WindowPlan

/-! A certificate links every scalar leaf to a catalog derivation, every
window to its typed arguments and analyzed keys, and every projected
column to the final SELECT. A rejected expression stops the trace at
the first failing operation, before any later declaration is visited. -/
namespace SQLean.VisibleScalar.Window
open Advanced SelectContract Composition

structure Item where
  value : Composition.Value
  reads : List Grouping.Term
  window : Bool
  aggregate : Bool

structure Bound where
  order : List (Grouping.Term × OutputColumn) := []
  framed : Bool := false

structure Context where
  stack : List Item := []
  targets : List (Name × Item) := []
  reads : List Grouping.Term := []
  keys : List Grouping.Term := []
  grouped : Bool := false
  env : List (Name × Bound) := []
  order : List (Grouping.Term × OutputColumn) := []

private def typed? (scope : SelectContract.Scope) (e : E) : Option (Typed scope e) :=
  (checkCompleteExprCore _ [] (checkExpressionSubquery 1024 .basicV37 [] [])
    1024 .basicV37 [] scope e).toOption

def column? (scope : SelectContract.Scope) (v : Composition.Value) : Option OutputColumn := do
  let c ← typed? scope v.term
  let ty ← c.type
  guard (ty.base.orderable && (!ty.base.collatable ||
    (c.derivation.determinate && c.derivation.identity.isSome)))
  return ⟨"",ty,c.derivation.identity⟩

def Context.consume (c : Context) (x : Item) : Context :=
  {c with reads := c.reads ++ x.reads, grouped := c.grouped || x.aggregate}

/-- Only an outer SQL92 reference can reuse an output entry. An input
column of the same name takes priority specifically in GROUP BY. -/
def reference? (scope : SelectContract.Scope) (c : Context) (place : Place)
    (name : Option Name) (pos : Option Nat) : Option (Answer (Option Item)) := do
  if let some n := pos then
    if n != 0 then
      if let some (_,t) := c.targets[n-1]? then return .ok (some t)
    return .error "42P10"
  let some label := name | return .error "42601"
  if place == .grouping && Grouping.inputName scope label then return .ok none
  match c.targets.filter (·.1 == label) with
  | [] => return .ok none
  | [(_,item)] => return .ok (some item)
  | _ => none

/-- Substituted expressions are used only for type and collation.
The grouping reads and the occurrence trace keep the original bindings. -/
def inputs? (scope : SelectContract.Scope) (c : Context) : Op → Option (List Slot)
  | .atom slot => some [slot]
  | .wrap e => do
    let frame ← frame? e
    guard (c.stack.length ≥ frame.slots.length)
    let args := (c.stack.take frame.slots.length).reverse.map (·.value.term)
    return [operand (← frame.fill args)]
  | .reference place name pos => do
    match ← reference? scope c place name pos with
    | .ok none => return [operand (.column none (← name))]
    | _ => return []
  | _ => some []

/-- Retain identities for aggregate sorts as well as ordinary input
expressions. Equal scalar stand-ins alone cannot prove equal sort keys.
Integer casts with the same destination include SQL aliases of int4. -/
private def keyTerm? (s : Snapshot) (scope : SelectContract.Scope) :
    Nat → E → Option Grouping.Term
  | 0,_ => none
  | fuel+1,e => do
    match e with
    | .aggregate fn arg distinct =>
      return .node (.aggregate fn .null distinct) [← keyTerm? s scope fuel arg]
    | .filteredAggregate agg test =>
      return .node (.filteredAggregate .null .null)
        [← keyTerm? s scope fuel agg, ← keyTerm? s scope fuel test]
    | .cast child target =>
      if let some dest := RoutineContract.routineType (stockType target) then
        if target.modifiers.isEmpty && [ScalarType.smallInt,.int32,.int64,.bool].contains dest then
          let term ← keyTerm? s scope fuel child
          if let some t := (typed? scope child).bind (·.type) then
            if t.base == dest then return term
          if let .bound c _ := term then
            if SystemCall.scalarResult c.fact.result == some dest then return term
          return .node (.cast .null (RoutineContract.storedOidType dest)) [term]
    | _ => pure ()
    Grouping.term? s scope fuel e

private def leaf? (s : Snapshot) (scope : SelectContract.Scope) (e : E)
    (v : Composition.Value) : Option Item := do
  let t ← keyTerm? s scope 256 e
  guard t.maskInputs.isEmpty
  return ⟨v,[t],false,t.aggregate⟩

/-- Only the three-argument overloads use anycompatible. The distance
argument is always int4 and never participates in the common type. -/
private def positional? (name : Name) (es : List E) (ts : List SelectContract.ExprType)
    (ds : List CollationDerivation) : Option (Answer OutputColumn) := do
  let inputs := scalarInputs es ts
  let shifted := ["lag","lead"].contains name
  let call : WindowContract.StockCall := ⟨⟨.rowNumber,false,{},none⟩,[],name,es⟩
  if let some code := WindowContract.positionalError? call ts then return .error code
  if (shifted || name == "nth_value") && inputs.length ≥ 2 then
    match ← inputs[1]? with
    | .known t =>
      if t.base == .bool || t.base.isString || t.base == .int64 then return .error "42883"
      guard ([ScalarType.int32,.smallInt].contains t.base)
    | .unknown nullable => guard nullable
  if shifted && inputs.length == 3 then
    let [a,_,b] := inputs | none
    if a == .unknown true && b == .unknown true then return .ok ⟨name,⟨.text,true⟩,some .databaseDefault⟩
    if [a,b].all (fun x => x == .unknown true || x.base == some .bool) then
      return .ok ⟨name,⟨.bool,true⟩,none⟩
  else if name != "ntile" then
    if (← inputs.head?) matches .unknown _ then return .error "42804"
    if shifted && inputs[1]? == some (.unknown true) then
      return .ok (← WindowContract.valueResult name (es.take 1) (ts.take 1) (ds.take 1))
  return .ok (← WindowContract.valueResult name es ts ds)

def result? (scope : SelectContract.Scope) (a : Application) (values : List Composition.Value) :
    Option (Answer OutputColumn) := do
  let es := values.map (·.term)
  let types := values.map (·.type)
  let ds ← es.mapM fun e => do return (← typed? scope e).derivation
  match a.fn with
  | .scalar _ => return .error "42809"
  | .positional n =>
    guard a.windowed
    let answer ← positional? n (es.take a.args.length) (types.take a.args.length) (ds.take a.args.length)
    if a.predicate.isSome && answer.isOk then return .error "0A000"
    return answer
  | .builtin fn =>
    guard (a.windowed || a.fn.aggregate)
    if !a.windowed && (fn matches .aggregate _ true) then failure
    if let .aggregate op _ := fn then
      if op != .count && (types.head?.join.map (·.base)) == some .bool then return .error "42883"
    let w : WindowApplication := ⟨fn,a.predicate.isSome,{},none⟩
    match WindowContract.selectFrame scope scope w es types ds with
    | .error problem => return .error (← problem.sqlstate)
    | .ok result => return .ok result.column

def invoke? (p : Plan) (scope : SelectContract.Scope) (c : Context)
    (a : Application) (place : Place) : Option (Answer Context) := do
  let count := a.args.length + a.predicate.toList.length
  let args := (c.stack.take count).reverse
  guard (args.length == count)
  if a.predicate.isSome then
    let test ← args.getLast?
    if test.window then return .error "42P20"
    if test.aggregate then return .error "42803"
    match requirement (predicate test.value.term) test.value with
    | .refused code => return .error code
    | .accepted => pure ()
    | _ => failure
  let result ← result? scope a (args.map Item.value)
  if let .error code := result then return .error code
  let .ok col := result | none
  if args.any Item.window then return .error (if a.windowed then "42P20" else "42803")
  if !a.windowed && args.any Item.aggregate then return .error "42803"
  if a.windowed then
    if !(place matches .target _ | .ordering) then return .error "42P20"
  else if place matches .condition | .grouping | .filter | .offset _ then return .error "42803"
  if let .named n := a.over then
    if !p.declarations.contains n then return .error "42704"
  let term := aggregateValue col
  let proof ← typed? scope term
  guard (proof.type == some col.type && proof.derivation == expectedCollation col)
  let reads := if a.windowed then args.flatMap Item.reads else []
  let item : Item := ⟨⟨term,proof.type,false⟩,reads,a.windowed,!a.windowed || args.any Item.aggregate⟩
  return .ok {c with stack := item :: c.stack.drop count}

/-- PostgreSQL transforms and coerces one frame bound before visiting
the next. Reuse the frame selection on this operand alone. The original
reads still witness a Var even when a scalar stand-in hides the column. -/
private def offset? (scope : SelectContract.Scope) (c : Context) (mode : WindowMode) (x : Item) :
    Option (Answer Context) := do
  if x.aggregate then return .error "42803"
  let key : WindowColumn := ⟨"key",none,none⟩
  let entries := c.order.map fun (_,col) => {col with name := key.name}
  let readScope := SelectContract.Scope.ofAnonymousOutput entries
  let window : RowNumberWindow := {orderBy := entries.map fun _ => ⟨key,false,none⟩}
  let single : WindowFrame := ⟨mode,.preceding,none,none⟩
  let w : WindowApplication := ⟨.rowNumber,false,window,some single⟩
  let e := x.value.term
  let ty := x.value.type
  let ds := [(← typed? scope e).derivation]
  match WindowContract.selectFrame scope readScope w [e] [ty] ds with
  | .error .unsupported =>
    let order := if mode == .range then c.order.head?.map (·.2.type.base) else none
    return .error (← WindowContract.offsetFailure scope mode order [e] [scalarInput e ty])
  | .error problem => return .error (← problem.sqlstate)
  | .ok _ =>
    if x.reads.all (Grouping.Term.covered []) then return .ok c
    return .error "42P10"

/-- Disallow a window in a predicate before attempting to coerce the
predicate to boolean. A window aggregate retains its free input reads,
while an ordinary aggregate consumes them. -/
def emit? (s : Snapshot) (scope : SelectContract.Scope) (c : Context) (place : Place) (x : Item) (e : E) :
    Option (Answer Context) := do
  if x.window && !(place matches .target _ | .ordering) then return .error "42P20"
  match place with
  | .target label =>
    return .ok {(c.consume x) with targets := c.targets ++ [(label,x)]}
  | .condition | .having =>
    if place == .condition && x.aggregate then return .error "42803"
    match requirement (predicate x.value.term) x.value with
    | .refused code => return .error code
    | .accepted => return .ok (if place == .condition then c else c.consume x)
    | _ => none
  | .grouping =>
    if x.aggregate then return .error "42803"
    let [key] := x.reads | none
    let _ ← column? scope x.value
    return .ok {c with keys := key :: c.keys}
  | .ordering | .key _ =>
    let col ← column? scope x.value
    let next := c.consume x
    if place != .key true then return .ok next
    -- RANGE counts distinct sort references, including when qualified
    -- and unqualified spellings refer to the same input column.
    let key ← keyTerm? s scope 256 e
    if c.order.any (·.1 == key) then return .ok next
    return .ok {next with order := c.order ++ [(key,col)]}
  | .offset mode => offset? scope c mode x
  | .filter => none

/-- A RANGE error based on two keys needs two *distinct* transformed
expressions. Defer if a cast or constant conversion might merge them. -/
private def separate (a b : Grouping.Term × OutputColumn) : Bool :=
  a.2.type.base.unmodified != b.2.type.base.unmodified ||
  (a.1.rigid && b.1.rigid && a.1 != b.1) ||
  match a.1,b.1 with
  | .field _,.node (.binary ..) _ | .node (.binary ..) _,.field _ => true
  | _,_ => false

/-- Referencing a previously framed window is legal. Copying it with
OVER (name) instead enters this inheritance rule and is forbidden. -/
def inherit? (c : Context) (s : WindowSpecification) : Option (Answer Context) := do
  let mut order := c.order
  if let some n := s.inherited then
    let some (_,parent) := c.env.find? (·.1 == n) | return .error "42704"
    if parent.framed || s.partitionCount != 0 || (!parent.order.isEmpty && !order.isEmpty) then
      return .error "42P20"
    if order.isEmpty then order := parent.order
  if let some f := s.frame then
    if !f.legal || (f.mode == .groups && order.isEmpty) then return .error "42P20"
    if f.mode == .range && f.arity != 0 && order.length != 1 then
      guard (order.isEmpty || order.any fun a => order.any (separate a))
      return .error "42P20"
  return .ok {c with order}

def advance? (s : Snapshot) (scope : SelectContract.Scope) (p : Plan) (c : Context) (op : Op)
    (values : List Composition.Value) : Option (Answer Context) := do
  match op with
  | .atom slot =>
    let [v] := values | none
    let x ← leaf? s scope slot.expr v
    return .ok {c with stack := x :: c.stack}
  | .wrap e =>
    let [v] := values | none
    let n := (← Composition.frame? e).slots.length
    let args := (c.stack.take n).reverse
    let x : Item := ⟨v,args.flatMap Item.reads,args.any Item.window,args.any Item.aggregate⟩
    return .ok {c with stack := x :: c.stack.drop n}
  | .apply a place => invoke? p scope c a place
  | .requirePredicate =>
    let x ← c.stack.head?
    match requirement (predicate x.value.term) x.value with
    | .refused code => return .error code
    | .accepted => return .ok c
    | _ => none
  | .emit place e =>
    let x :: rest := c.stack | none
    emit? s scope {c with stack := rest} place x e
  | .reference place name index =>
    match ← reference? scope c place name index with
    | .error state => return .error state
    | .ok (some x) => emit? s scope c place x .null
    | .ok none =>
      let [v] := values | none
      let x ← leaf? s scope (.column none (← name)) v
      emit? s scope c place x .null
  | .startSpec name spec =>
    if name.any (fun n => c.env.any (·.1 == n)) then return .error "42P20"
    if spec.shape.inherited.any (fun n => !c.env.any (·.1 == n)) then return .error "42704"
    return .ok {c with order := []}
  | .checkKeys spec => inherit? c spec.shape
  | .bindSpec name spec =>
    let w : Bound := ⟨c.order,spec.shape.frame.isSome⟩
    return .ok {c with env := (name.toList.map fun n => (n,w)) ++ c.env, order := []}

/-- Every transition consumes exactly the indicated scalar derivation.
No future operand contributes a binding to a rejection. -/
inductive Run (s : Snapshot) (scope : SelectContract.Scope) (p : Plan) :
    Context → List Op → Answer Context → Trace s scope → Prop where
  | done : Run s scope p c [] (.ok c) []
  | scalar (input : inputs? scope c op = some slots)
      (failed : Sequence s scope slots (.error state) calls) :
      Run s scope p c (op :: tail) (.error state) calls
  | reject (input : inputs? scope c op = some slots)
      (bound : Sequence s scope slots (.ok vs) calls)
      (step : advance? s scope p c op vs = some (.error state)) :
      Run s scope p c (op :: tail) (.error state) calls
  | next (input : inputs? scope c op = some slots)
      (bound : Sequence s scope slots (.ok vs) calls)
      (step : advance? s scope p c op vs = some (.ok after))
      (rest : Run s scope p after tail result later) :
      Run s scope p c (op :: tail) result (calls ++ later)

def run? (s : Snapshot) (scope : SelectContract.Scope) (p : Plan) :
    (c : Context) → (ops : List Op) → Option (Checked (Run s scope p c ops))
  | _,[] => some ⟨_,_,.done⟩
  | c,op :: tail => do
    match input : inputs? scope c op with
    | none => none
    | some slots =>
      let ⟨ans,_,bound⟩ ← analyze? s scope slots true
      match ans,bound with
      | .error _,bound => return ⟨_,_,.scalar input bound⟩
      | .ok vs,bound =>
        match step : advance? s scope p c op vs with
        | none => none
        | some (.error _) => return ⟨_,_,.reject input bound step⟩
        | some (.ok after) =>
          let later ← run? s scope p after tail
          return ⟨_,_,.next input bound step later.proof⟩

def Context.projection (c : Context) (p : Plan) : Q :=
  let items := c.targets.map fun (label,x) => Advanced.SelectItem.expression x.value.term (some label)
  {body := .select {items, source := some p.source}}

/-- Windows do not create an implicit GROUP BY, even when the selected
window function is itself an aggregate. Its arguments, FILTER, PARTITION
and ORDER expressions are all consumers at the grouped query level. -/
def freeReads (p : Plan) (c : Context) :=
  (!p.grouped && !c.grouped) || c.reads.all (Grouping.Term.covered c.keys)

inductive Allowed (schema : String) (catalog : Catalog) (p : Plan) (c : Context) : Bool → Prop where
  | direct (good : freeReads p c = true) : Allowed schema catalog p c true
  | dependent (dep : KeyMetadata.dependency? schema catalog p.source (Grouping.fields c.keys) = some true) :
      Allowed schema catalog p c true
  | missing (grouped : (p.grouped || c.grouped) = true)
      (noKey : KeyMetadata.dependency? schema catalog p.source (Grouping.fields c.keys) = some false)
      (rigid : c.keys.all Grouping.Term.rigid = true)
      (witness : ∃ t ∈ c.reads, t.covered c.keys = false) : Allowed schema catalog p c false

theorem Allowed.no_conflict {schema catalog p c}
    (good : Allowed schema catalog p c true) (bad : Allowed schema catalog p c false) : False := by
  cases bad with
  | missing grouped noKey _ witness =>
    cases good with
    | dependent dep => simp [dep] at noKey
    | direct all =>
      have miss : c.reads.all (Grouping.Term.covered c.keys) = false := by
        simpa [List.all_eq_true] using witness
      simp [freeReads,miss] at all
      simp [all] at grouped

theorem prohibited_window {s scope c place x e} (window : x.window = true)
    (bad : (place matches .target _ | .ordering) = false) :
    emit? s scope c place x e = some (.error "42P20") := by
  unfold emit?
  simp [window,bad]

inductive Judgment (schema : String) (catalog : Catalog) (s : Snapshot)
    (scope : SelectContract.Scope) (p : Plan) : Trace s scope → Decision → Prop where
  | failed (error : Run s scope p {} p.ops (.error code) calls) :
      Judgment schema catalog s scope p calls (.reject code)
  | complete (checked : Run s scope p {} p.ops (.ok c) calls)
      (empty : c.stack = [])
      (projection : SelectValid .basicV37 catalog [] (c.projection p) cols)
      (grouping : Allowed schema catalog p c ok) :
      Judgment schema catalog s scope p calls (if ok then .project cols else .reject "42803")

structure Result (schema : String) (catalog : Catalog) (s : Snapshot)
    (scope : SelectContract.Scope) (p : Plan) where
  calls : Trace s scope
  decision : Decision
  valid : Judgment schema catalog s scope p calls decision

def derive? (schema : String) (catalog : Catalog) (s : Snapshot) (scope : SelectContract.Scope)
    (p : Plan) : Option (Result schema catalog s scope p) := do
  let ⟨ans,_,proof⟩ ← run? s scope p {} p.ops
  match ans,proof with
  | .error _,proof => return ⟨_,_,.failed proof⟩
  | .ok c,proof =>
    if empty : c.stack = [] then
      let cols ← (SelectContract.checkQuery .basicV37 catalog [] (c.projection p)).toOption
      if good : freeReads p c = true then
        return ⟨_,_,.complete proof empty cols.valid (.direct good)⟩
      else
        match dep : KeyMetadata.dependency? schema catalog p.source (Grouping.fields c.keys) with
        | none => none
        | some true => return ⟨_,_,.complete proof empty cols.valid (.dependent dep)⟩
        | some false =>
          if rigid : c.keys.all Grouping.Term.rigid = true then
            have miss : (p.grouped || c.grouped) = true ∧ ∃ t ∈ c.reads, t.covered c.keys = false := by
              simp [freeReads,List.all_eq_true] at good
              exact ⟨by simp; grind,good.2⟩
            return ⟨_,_,.complete proof empty cols.valid (.missing miss.1 dep rigid miss.2)⟩
          else none
    else none

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decodeIncludingSystem schema = some snapshot
  catalog : Catalog
  tables : Advanced.decodeCatalogJson schema = .ok catalog
  environment : EnvironmentEvidence .basicV37 catalog []
  plan : Plan
  shape : plan? q true = some plan
  scope : SelectContract.Scope
  source : SourceValid .basicV37 catalog [] [] (some plan.source) scope []
  registry : plan.ops.all (Op.inScope snapshot scope) = true
  calls : Trace snapshot scope
  decision : Decision
  valid : Judgment schema catalog snapshot scope plan calls decision

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  match shape : plan? q true, supplied : decodeIncludingSystem schema, tables : Advanced.decodeCatalogJson schema with
  | some p,some s,.ok catalog =>
    let ⟨env⟩ ← (checkEnvironment .basicV37 catalog []).toOption
    let src ← (checkSource 1024 .basicV37 catalog [] [] (some p.source)).toOption
    if ok : src.uses = [] ∧ p.ops.all (Op.inScope s src.scope) = true then
      let r ← derive? schema catalog s src.scope p
      guard (r.calls.any fun | .system _ => true | _ => false)
      return ⟨s,supplied,catalog,tables,env,p,shape,src.scope,ok.1 ▸ src.valid,ok.2,r.calls,r.decision,r.valid⟩
    none
  | _,_,_ => none

end SQLean.VisibleScalar.Window
