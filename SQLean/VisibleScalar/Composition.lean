import SQLean.InitialCatalog.Routines
import SQLean.VisibleScalar.RowField

/-! Compositional checking of scalar calls under a supplied routine path.
The derivation follows PostgreSQL's order of analysis. Every function
result used by an enclosing expression has its own binding, type and
collation derivation. The lifted query is only a static type judgment. -/
namespace SQLean.VisibleScalar.Composition
open Advanced SelectContract

/-- Bare sort names are resolved against the output namespace by the
complete SELECT judgment. Other column references use the FROM scope. -/
inductive Role where
  | scalar
  | predicate
  | sort

structure Slot where
  expr : E
  role : Role := .scalar
  inFilter : Bool := false

def operand (e : E) : Slot := ⟨e,.scalar,false⟩
def predicate (e : E) : Slot := ⟨e,.predicate,false⟩

/-- A frame specifies both the ordered subexpressions and how to rebuild
the same syntax after checking them. No unchecked expression may be
introduced by a caller. -/
structure Frame (α : Type) where
  slots : List Slot
  fill : List E → Option α

/-- The WHERE restriction on aggregate calls also applies below casts,
boolean operands, function arguments and CASE branches. -/
def Frame.children (f : Frame E) (slot : Slot) : List Slot :=
  if slot.inFilter then f.slots.map (fun child => {child with inFilter := true})
  else f.slots

private def unary (f : E → E) (a : Slot) : Frame E :=
  ⟨[a], fun | [x] => some (f x) | _ => none⟩

private def binary (f : E → E → E) (a b : E) (slot : E → Slot := operand) : Frame E :=
  ⟨[slot a,slot b], fun | [x,y] => some (f x y) | _ => none⟩

private def many (f : List E → E) (args : List E) : Frame E :=
  ⟨args.map operand, some ∘ f⟩

private def pairs : List E → Option (List (E × E))
  | [] => some []
  | a :: b :: rest => (pairs rest).map ((a,b) :: ·)
  | _ => none

/-- A searched CASE requires a boolean at each WHEN, before analyzing
its result. All branches participate in analysis, even after WHEN TRUE. -/
private def caseFrame (base : Option E) (branches : List (E × E)) (last : Option E) : Frame E :=
  let condition := if base.isSome then operand else predicate
  let slots := base.toList.map operand ++
    branches.flatMap (fun (a,b) => [condition a,operand b]) ++ last.toList.map operand
  ⟨slots, fun xs => do
    let body := xs.drop base.toList.length
    let size := 2 * branches.length
    let ps ← pairs (body.take size)
    return .caseExpr (if base.isSome then xs.head? else none) ps (body[size]?)⟩

def frame? (e : E) : Option (Frame E) :=
  match e with
  | .literal _ | .decimal _ | .null | .column .. => some ⟨[],fun _ => some e⟩
  | .unary op a => some (unary (.unary op) (if op == .not then predicate a else operand a))
  | .isNull a neg => some (unary (.isNull · neg) (operand a))
  | .cast a t => some (unary (.cast · (stockType t)) (operand a))
  | .binary op a b => some (binary (.binary op) a b
      (if op matches .and | .or then predicate else operand))
  | .concat a b => some (binary .concat a b)
  | .nullIf a b => some (binary .nullIf a b)
  | .distinctFrom a b neg => some (binary (.distinctFrom · · neg) a b)
  | .pattern a b i => some (binary (.pattern · · i) a b)
  | .regex a b i neg => some (binary (.regex · · i neg) a b)
  | .jsonAccess op a b => some (binary (.jsonAccess op) a b)
  | .jsonExistence op a b => some (binary (.jsonExistence op) a b)
  | .containment a b inv => some (binary (.containment · · inv) a b)
  | .overlap a b => some (binary .overlap a b)
  | .call path args => some (many (.call path) args)
  | .pgScalar form@(.quantifiedCall .variadic ..) args => some (many (.pgScalar form) args)
  | .array args => some (many .array args)
  | .coalesce args => some (many .coalesce args)
  | .greatest args => some (many .greatest args)
  | .least args => some (many .least args)
  | .caseExpr base branches last => some (caseFrame base branches last)
  | _ => none

def direct (term : E) : Site := ⟨.target,none,.direct,term⟩

structure Occurrence (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  call : Call
  application : visibleApplication s term = some call
  proof : Invocation s scope (direct term) call

inductive Event (s : Snapshot) (scope : SelectContract.Scope) where
  | routine (binding : Occurrence s scope)
  | field (binding : RowField.Binding s scope)
  | named (binding : RowField.Named s scope)
  | recordCast (binding : RowField.RecordCast s scope)
  | printed (term : E) (checked : RowField.rowText scope term = true)

def Event.aggregate {s scope} : Event s scope → Bool
  | .field binding => binding.declaration.kind == .aggregate
  | _ => false

/-- Keep the explicit expression as well as its type. Bare strings and
NULL are unknown inputs, unlike a call with a known result OID. -/
structure Value where
  term : E
  type : SelectContract.ExprType
  /-- A reference to an input row outside an aggregate argument. -/
  free : Bool

private def readsRow (term : E) (args : List Value) : Bool :=
  (term matches .column ..) || args.any Value.free

abbrev Typed (scope : SelectContract.Scope) (term : E) :=
  CompleteExprCertificateCore (QueryValid .basicV37 [] []) [] .basicV37 [] scope term

private def type? (scope : SelectContract.Scope) (term : E) : Option (Typed scope term) :=
  (checkCompleteExprCore _ [] (checkExpressionSubquery 1024 .basicV37 [] [])
    1024 .basicV37 [] scope term).toOption

/-- Casting NAME to TEXT carries the implicit C collation. An explicit
COLLATE clause would change its precedence in an enclosing expression. -/
def standIn (col : OutputColumn) : E :=
  let seed := if col.collation == some .c && col.type.base.defaultCollation != some .c
    then Advanced.Expr.cast .null (RoutineContract.storedOidType .name) else .null
  .cast seed (RoutineContract.storedOidType col.type.base)

def expectedCollation (col : OutputColumn) : CollationDerivation :=
  match col.collation with
  | some id => .implicit id
  | none => .none

def Value.base (a : Value) : Option ScalarType := (scalarInput a.term a.type).base

/-- A known scalar first argument cannot match an application row
signature. Unknown literals still need the full candidate inventory. -/
def ordinary (s : Snapshot) (args : List Value) : E → Bool
  | .call [n] _ => !s.names.contains n &&
      (!s.rows.any (·.name == n) || args.head?.any (·.base.isSome))
  | .call ["pg_catalog",_] _ => true
  | .call .. | .pgScalar .. => false
  | _ => true

private def isNumber (a : Value) := a.base.any fun t => t.numericRank.isSome
private def isBool (a : Value) := a.base == some .bool

/-- A boolean context is checked before continuing with the next
operand. A bare string is converted at that point. -/
def requirement (slot : Slot) (value : Value) : LiteralInput.Outcome :=
  match slot.role with
  | .predicate =>
    match value.base with
    | some .bool => .accepted
    | some _ => .refused "42804"
    | none => positionalLiteralInputs [.bool] [functionStringLiteral value.term]
  | _ => .accepted

private def differentCategories (args : List Value) : Bool :=
  args.any isBool && args.any isNumber && args.all (fun v => isBool v || isNumber v)

/-- For a missing qualified field, also exclude a valid whole-row
application. A system attribute is hidden from the supplied table metadata
but does not exist on a derived VALUES source. -/
def columnFailure? (s : Snapshot) (scope : SelectContract.Scope) (e : E) : Option String := do
  let .column qualifier n ns := e | none
  guard (!scope.relations.isEmpty && TableNamespace.idOK n && ns.all (· == "public"))
  if let some q := qualifier then
    guard (TableNamespace.idOK q)
    match scope.matchingRelations q ns with
    | [] => return "42P01"
    | [_] => pure ()
    | _ => none
  else guard (ns.isNone && (scope.matchingRelations n).isEmpty)
  guard (!RowField.systemColumn n || scope.relations.all (·.origin == .derived))
  match (scope.columns qualifier ns).filter (fun c => c.name == n) with
  | [] =>
    if let some q := qualifier then
      guard ((n != "record" && !s.allNames.contains n && !InitialCatalog.routineNames.contains n) ||
        (RowField.vacant s scope q n ns && (RowStock.lookup n).isNone))
    return "42703"
  | [_] => none
  | _ => return "42702"

/-- Only certify absence for closed operator families. In particular
a missing rule in binarySignature is insufficient by itself. -/
def failure? (s : Snapshot) (scope : SelectContract.Scope) (expr : E) (args : List Value) : Option String :=
  match expr, args with
  | .column .., [] => columnFailure? s scope expr
  | .binary op .., [a,b] =>
    if (op matches .add | .sub | .mul | .div | .mod) &&
        (isBool a || isBool b) && (isBool a || isNumber a) && (isBool b || isNumber b) &&
        (binarySignature op a.type b.type).isNone then some "42883" else none
  | .coalesce _, _ | .greatest _, _ | .least _, _ =>
    if differentCategories args then some "42804" else none
  | .caseExpr none _ last, _ =>
    let results := (args.zipIdx.filterMap fun (v,i) => if i % 2 == 1 then some v else none) ++
      (if last.isSome then args.getLast?.toList else [])
    if differentCategories results then some "42804" else none
  | _,_ => none

abbrev Trace (s : Snapshot) (scope : SelectContract.Scope) := List (Event s scope)
abbrev Answer (α : Type) := Except String α

variable {s : Snapshot} {scope : SelectContract.Scope}

inductive Step (s : Snapshot) (scope : SelectContract.Scope) (e : E) (args : List Value) :
    Answer Value → Trace s scope → Prop where
  | plain (safe : ordinary s args e = true) (c : Typed scope e) :
      Step s scope e args (.ok ⟨e,c.type,readsRow e args⟩) []
  | invalid (safe : ordinary s args e = true) (known : failure? s scope e args = some code) :
      Step s scope e args (.error code) []
  | call (r : Occurrence s scope) (atNode : r.term = e)
      (result : r.proof.decision = .project [col]) (c : Typed scope (standIn col))
      (same : c.type = some col.type) (effect : c.derivation = expectedCollation col) :
      Step s scope e args (.ok ⟨standIn col,some col.type,args.any Value.free⟩) [.routine r]
  | refused (r : Occurrence s scope) (atNode : r.term = e)
      (error : r.proof.decision = .reject code) :
      Step s scope e args (.error code) [.routine r]

/- A failure carries only occurrences through the failing node, in
analysis order. No type is assigned to its unexamined siblings. -/
mutual
  inductive Visits (s : Snapshot) (scope : SelectContract.Scope) : Slot →
      Answer Value → Trace s scope → Prop where
    | children (shape : frame? slot.expr = some f)
        (stop : Sequence s scope (f.children slot) (.error code) calls) :
        Visits s scope slot (.error code) calls
    | node (shape : frame? slot.expr = some f)
        (done : Sequence s scope (f.children slot) (.ok args) before)
        (lift : f.fill (args.map Value.term) = some term)
        (step : Step s scope term args result after) :
        Visits s scope slot result (before ++ after)
    | field (r : RowField.Binding s scope) (atNode : r.term = slot.expr)
        (resolved : r.outcome slot.inFilter = some (.ok col))
        (c : Typed scope (standIn col)) (same : c.type = some col.type)
        (effect : c.derivation = expectedCollation col) :
        Visits s scope slot (.ok ⟨standIn col,some col.type,r.declaration.kind == .scalar⟩) [.field r]
    | wrongField (r : RowField.Binding s scope) (atNode : r.term = slot.expr)
        (error : r.outcome slot.inFilter = some (.error code)) :
        Visits s scope slot (.error code) [.field r]
    | named (r : RowField.Named s scope) (atNode : r.term = slot.expr)
        (resolved : r.outcome = some (.ok col))
        (c : Typed scope (standIn col)) (same : c.type = some col.type)
        (effect : c.derivation = expectedCollation col) :
        Visits s scope slot (.ok ⟨standIn col,some col.type,true⟩) [.named r]
    | wrongNamed (r : RowField.Named s scope) (atNode : r.term = slot.expr)
        (error : r.outcome = some (.error code)) :
        Visits s scope slot (.error code) [.named r]
    | recordText (r : RowField.RecordCast s scope) (atNode : r.term = slot.expr)
        (text : r.ref.toText = true) (c : Typed scope (standIn (RowField.column .text)))
        (same : c.type = some (RowField.column .text).type)
        (effect : c.derivation = expectedCollation (RowField.column .text)) :
        Visits s scope slot (.ok ⟨standIn (RowField.column .text),c.type,true⟩) [.recordCast r]
    | printed (value : RowField.rowText scope slot.expr = true)
        (c : Typed scope (standIn (RowField.column .text)))
        (same : c.type = some (RowField.column .text).type)
        (effect : c.derivation = expectedCollation (RowField.column .text)) :
        Visits s scope slot (.ok ⟨standIn (RowField.column .text),c.type,true⟩) [.printed slot.expr value]
  inductive Sequence (s : Snapshot) (scope : SelectContract.Scope) :
      List Slot → Answer (List Value) → Trace s scope → Prop where
    | nil : Sequence s scope [] (.ok []) []
    | abort {slot : Slot} (head : Visits s scope slot (.error code) calls) :
        Sequence s scope (slot :: slots) (.error code) calls
    | mismatch {slot : Slot} (head : Visits s scope slot (.ok v) calls)
        (wrong : requirement slot v = .refused code) :
        Sequence s scope (slot :: slots) (.error code) calls
    | next {slot : Slot} (head : Visits s scope slot (.ok v) first)
        (fits : requirement slot v = .accepted)
        (tail : Sequence s scope slots rest more) :
        Sequence s scope (slot :: slots) (rest.map (v :: ·)) (first ++ more)
    | sortName (tail : Sequence s scope slots rest calls) :
        Sequence s scope (⟨.column none n none,.sort,false⟩ :: slots)
          (rest.map (⟨.column none n none,none,false⟩ :: ·)) calls
end

structure Checked {s : Snapshot} {scope : SelectContract.Scope} {α : Type}
    (valid : Answer α → Trace s scope → Prop) where
  result : Answer α
  calls : Trace s scope
  proof : valid result calls

private def step? (s : Snapshot) (scope : SelectContract.Scope) (e : E) (args : List Value) :
    Option (Checked (Step s scope e args)) := do
  if safe : ordinary s args e = true then
    match type? scope e with
    | some c => return ⟨_,_,.plain safe c⟩
    | none =>
      match known : failure? s scope e args with
      | some _ => return ⟨_,_,.invalid safe known⟩
      | none => none
  else
    match app : visibleApplication s e with
    | none => none
    | some call =>
      let bound ← invoke? s scope (direct e) call
      let r : Occurrence s scope := ⟨e,call,app,bound⟩
      match result : r.proof.decision with
      | .reject _ => return ⟨_,_,.refused r rfl result⟩
      | .project [col] =>
        let c ← type? scope (standIn col)
        if same : c.type = some col.type then
          if effect : c.derivation = expectedCollation col then
            return ⟨_,_,.call r rfl result c same effect⟩
        none
      | _ => none

private def sequence? (visit : (slot : Slot) → Option (Checked (Visits s scope slot))) :
    (slots : List Slot) → Option (Checked (Sequence s scope slots))
  | [] => some ⟨_,_,.nil⟩
  | ⟨.column none n none,.sort,false⟩ :: slots => do
    let rest ← sequence? visit slots
    return ⟨_,_,.sortName (n := n) rest.proof⟩
  | slot :: slots => do
    let ⟨head,_,p⟩ ← visit slot
    match head,p with
    | .error _,p => return ⟨_,_,.abort p⟩
    | .ok v,p =>
      match fits : requirement slot v with
      | .refused _ => return ⟨_,_,.mismatch p fits⟩
      | .accepted =>
        let rest ← sequence? visit slots
        return ⟨_,_,.next p fits rest.proof⟩
      | .outside => none

private def visit? (s : Snapshot) (scope : SelectContract.Scope) :
    (fuel : Nat) → (slot : Slot) → Option (Checked (Visits s scope slot))
  | 0, _ => none
  | fuel+1, slot => do
    if text : RowField.rowText scope slot.expr = true then
      let col := RowField.column .text
      let c ← type? scope (standIn col)
      if same : c.type = some col.type then
        if effect : c.derivation = expectedCollation col then
          return ⟨_,_,.printed text c same effect⟩
      none
    else if let some r := RowField.recordCast? s scope slot.expr then
      if atNode : r.term = slot.expr then
        if text : r.ref.toText = true then
          let col := RowField.column .text
          let c ← type? scope (standIn col)
          if same : c.type = some col.type then
            if effect : c.derivation = expectedCollation col then
              return ⟨_,_,.recordText r atNode text c same effect⟩
      none
    else if let some r := RowField.named? s scope slot.expr then
      if atNode : r.term = slot.expr then
        match result : r.outcome with
        | some (.error _) => return ⟨_,_,.wrongNamed r atNode result⟩
        | some (.ok col) =>
          let c ← type? scope (standIn col)
          if same : c.type = some col.type then
            if effect : c.derivation = expectedCollation col then
              return ⟨_,_,.named r atNode result c same effect⟩
          none
        | none => none
      else none
    else if let some r := RowField.bind? s scope slot.expr then
      if atNode : r.term = slot.expr then
        match result : r.outcome slot.inFilter with
        | some (.error _) => return ⟨_,_,.wrongField r atNode result⟩
        | some (.ok col) =>
          let c ← type? scope (standIn col)
          if same : c.type = some col.type then
            if effect : c.derivation = expectedCollation col then
              return ⟨_,_,.field r atNode result c same effect⟩
          none
        | none => none
      else none
    else
      match shape : frame? slot.expr with
      | none => none
      | some f =>
        let ⟨result,_,steps⟩ ← sequence? (visit? s scope fuel) (f.children slot)
        match result,steps with
        | .error _,steps => return ⟨_,_,.children shape steps⟩
        | .ok args,steps =>
          match lift : f.fill (args.map Value.term) with
          | none => none
          | some term =>
            let step ← step? s scope term args
            return ⟨_,_,.node shape steps lift step.proof⟩

/-- Ordinary table references and literal VALUES cannot introduce
another unresolved call. Their row descriptor and column aliases
are certified by checkSource before expression analysis. -/
def permittedSource : Option Advanced.From → Bool
  | none | some (.table ..) => true
  | some (.derived ⟨.values rows,[],false,[],none,none,[],false⟩ _ _ false)
  | some (.derivedAnonymous ⟨.values rows,[],false,[],none,none,[],false⟩ false) =>
    rows.all fun row => row.all fun e => (e matches .literal _ | .decimal _ | .null)
  | _ => false

private def target? : Advanced.SelectItem → Option (Slot × Name)
  | .expression e label => do
    guard (label.all TableNamespace.idOK)
    return (operand e,outputName e label)
  | _ => none

/-- ORDER BY compares the original target expressions. Two distinct
arguments can produce the same type, so comparing their stand-ins is
insufficient. Do not conclude inequality from spelling differences
that PostgreSQL might erase during analysis. -/
private def differentConstants : E → E → Bool
  | .literal (.int x),.literal (.int y) =>
      x != y && x ≤ 2147483647 && y ≤ 2147483647
  | .literal (.bool x),.literal (.bool y) => x != y
  | _,_ => false

private def differentTargets (s : Snapshot) : E → E → Bool
  | .call [n] xs,.call [m] ys =>
      s.names.contains n && n == m && xs.length == ys.length &&
        (xs.zip ys).any (fun (x,y) => differentConstants x y)
  | a,b => differentConstants a b

def sortConflict? (s : Snapshot) (q : Q) : Option Bool := do
  let .select sel := q.body | none
  let [⟨.column none n none,_,_⟩] := q.orderBy | return false
  let targets ← sel.items.mapM target?
  let first :: rest := targets.filterMap (fun (slot,label) =>
    if label == n then some slot.expr else none) | return false
  if rest.all (· == first) then return false
  guard (rest.any (differentTargets s first))
  return true

/-- Preserve inferred names from the original targets. A replacement
cast must not change the name consulted by ORDER BY. -/
def queryFrame? (q : Q) : Option (Option Advanced.From × Frame Q) := do
  let ⟨.select ⟨items,source,whereClause,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ := q
    | none
  guard (!items.isEmpty && items.length ≤ 1664 && orders.length ≤ 1 && permittedSource source)
  let targets ← items.mapM target?
  let slots := targets.map Prod.fst ++ whereClause.toList.map (fun e => Slot.mk e .predicate true) ++
    orders.map fun o => ⟨o.expr,.sort,false⟩
  return (source,⟨slots,fun xs => do
    guard (xs.length == slots.length)
    let output := targets.zipWith (fun (_,label) e => Advanced.SelectItem.expression e (some label)) xs
    let condition := if whereClause.isSome then xs[items.length]? else none
    let sort := orders.zipWith (fun o e => {o with expr := e})
      (xs.drop (items.length + whereClause.toList.length))
    return {body := .select {items := output, source, whereClause := condition},orderBy := sort}⟩)

/-- The supported SELECT has no GROUP BY. A row aggregate in a target
or sort key therefore groups the entire input. Check references only
after binding the complete SELECT, including the original sort names.
The WHERE clause reads the input rows before aggregation. -/
def groupedResult (q : Q) (calls : Trace s scope) (values : List Value)
    (cols : List OutputColumn) : Decision := Id.run do
  unless calls.any Event.aggregate do return .project cols
  if (values.take cols.length).any Value.free then return .reject "42803"
  match q.orderBy with
  | [] => return .project cols
  | [⟨.column none n none,_,_⟩] =>
    if !cols.any (·.name == n) then return .reject "42803"
  | _ =>
    if values.getLast?.any Value.free then return .reject "42803"
  return .project cols

inductive Judgment (s : Snapshot) (catalog : Catalog) (scope : SelectContract.Scope) (q : Q) (f : Frame Q) :
    Trace s scope → Decision → Prop where
  | reject (failure : Sequence s scope f.slots (.error code) calls) :
      Judgment s catalog scope q f calls (.reject code)
  | ambiguous (done : Sequence s scope f.slots (.ok values) calls)
      (lift : f.fill (values.map Value.term) = some query)
      (conflict : sortConflict? s q = some true)
      (beforeSort : SelectValid .basicV37 catalog [] {query with orderBy := []} cols) :
      Judgment s catalog scope q f calls (.reject "42702")
  | project (unique : sortConflict? s q = some false) (done : Sequence s scope f.slots (.ok values) calls)
      (lift : f.fill (values.map Value.term) = some query)
      (checked : SelectValid .basicV37 catalog [] query cols) :
      Judgment s catalog scope q f calls (groupedResult q calls values cols)

/-- The table projection is complete for ordinary visible application
relations. Do not deduce absence of system objects, or of a qualified
table whose legacy entry lacks an explicit schema. -/
def absentSource (catalog : Catalog) : Option Advanced.From → Bool
  | some src@(.table n _ _ ns) =>
    TableNamespace.idOK n && ns.all (· == "public") && !needsSystemSource src &&
      !catalog.any (fun t => t.matchesReference n ns ||
        (ns.isSome && t.schema.isNone && t.name == n))
  | _ => false

inductive Analysis (s : Snapshot) (catalog : Catalog) (q : Q) (source : Option Advanced.From)
    (f : Frame Q) : (scope : SelectContract.Scope) → Trace s scope → Decision → Prop where
  | missing (absent : absentSource catalog source = true) :
      Analysis s catalog q source f .empty [] (.reject "42P01")
  | scoped {scope : SelectContract.Scope} {calls : Trace s scope} {decision : Decision}
      (fromValid : SourceValid .basicV37 catalog [] [] source scope [])
      (valid : Judgment s catalog scope q f calls decision) :
      Analysis s catalog q source f scope calls decision

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decode schema = some snapshot
  catalog : Catalog
  tables : Advanced.decodeCatalogJson schema = .ok catalog
  environment : EnvironmentEvidence .basicV37 catalog []
  source : Option Advanced.From
  frame : Frame Q
  shape : queryFrame? q = some (source,frame)
  scope : SelectContract.Scope
  calls : Trace snapshot scope
  decision : Decision
  valid : Analysis snapshot catalog q source frame scope calls decision

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  match supplied : decode schema, tables : Advanced.decodeCatalogJson schema, shape : queryFrame? q with
  | some s,.ok catalog,some (source,frame) =>
    let ⟨env⟩ ← (checkEnvironment .basicV37 catalog []).toOption
    if absent : absentSource catalog source then
      return ⟨s,supplied,catalog,tables,env,source,frame,shape,.empty,[],_,.missing absent⟩
    let src ← (checkSource 1024 .basicV37 catalog [] [] source).toOption
    if closed : src.uses = [] then
      let ⟨result,calls,steps⟩ ← sequence? (visit? s src.scope 256) frame.slots
      match result,steps with
      | .error code,steps =>
        guard (!calls.isEmpty || (source.isSome && ["42703","42P01","42702"].contains code))
        return ⟨s,supplied,catalog,tables,env,source,frame,shape,src.scope,calls,_,
          .scoped (closed ▸ src.valid) (.reject steps)⟩
      | .ok values,steps =>
        guard (!calls.isEmpty)
        match lift : frame.fill (values.map Value.term) with
        | none => none
        | some lifted =>
          match order : sortConflict? s q with
          | none => none
          | some true =>
            let c ← (SelectContract.checkQuery .basicV37 catalog [] {lifted with orderBy := []}).toOption
            return ⟨s,supplied,catalog,tables,env,source,frame,shape,src.scope,calls,_,
              .scoped (closed ▸ src.valid) (.ambiguous steps lift order c.valid)⟩
          | some false =>
            let c ← (SelectContract.checkQuery .basicV37 catalog [] lifted).toOption
            return ⟨s,supplied,catalog,tables,env,source,frame,shape,src.scope,calls,_,
              .scoped (closed ▸ src.valid) (.project order steps lift c.valid)⟩
    else none
  | _,_,_ => none

end SQLean.VisibleScalar.Composition
