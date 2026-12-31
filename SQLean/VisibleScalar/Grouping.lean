import SQLean.VisibleScalar.Composition
import SQLean.VisibleScalar.KeyMetadata

/-! Explicit grouping over one relation with visible routines on system
columns. Group membership is about analyzed expressions. The type-only
substitutes used for projection cannot witness equality of two expressions.
Keep the resolved routine and attribute through the final grouping check. -/
namespace SQLean.VisibleScalar.Grouping
open Advanced SelectContract Composition

/-- The single physical input has no column renamings. After resolution
each exposed column has one unique name. An application candidate includes
the schema and the entire declared input vector, even for omitted defaults. -/
inductive Term where
  | field (name : Name)
  | mask (arguments : List Term)
  | bound (choice : SystemCall.Candidate) (attr : Name)
  | stock (expr : E)
  | toText (child : Term)
  | node (shape : E) (children : List Term)
  deriving BEq

/-- Use the same binding as the expression judgment. Qualification of
the field and the callee can disappear only after both have resolved. -/
def term? (s : Snapshot) (scope : SelectContract.Scope) : Nat → E → Option Term
  | 0, _ => none
  | fuel+1, e => do
    if let some slots := maskArgs? e then
      let args ← slots.mapM fun slot => do
        match SystemAttributeContract.hiddenField? scope (.expression slot.expr none) with
        | some (.system _ _ key _ false) => return Term.field key
        | _ => term? s scope fuel slot.expr
      return .mask args
    if stockAggregate s scope e then
      match e with
      | .countAll => return .stock .countAll
      | .aggregate fn (.column _ n _) distinct => return .stock (.aggregate fn (.column none n) distinct)
      | _ => none
    if let some b := SystemCall.bind? s scope e then
      let c ← b.winner
      let app := Term.bound c b.key
      if b.ref.toText && c.fact.result != 25 then return .toText app
      return app
    if let .column qualifier n schema := e then
      let [_] := (scope.columns qualifier schema).filter (·.name == n) | none
      return .field n
    let f ← frame? e
    -- Ordinary composition can also recognize whole-row applications.
    -- Those require an independent identity check.
    guard (!(e matches .call .. | .pgScalar ..))
    let args ← f.slots.mapM fun slot => term? s scope fuel slot.expr
    if let .cast _ t := e then
      if let [.bound c n] := args then
        if SystemCall.scalarResult c.fact.result == some .bool &&
            RoutineContract.routineType (stockType t) == some .bool then return .bound c n
    return .node (← f.fill (List.replicate args.length .null)) args

def Term.aggregate : Term → Bool
  | .stock _ | .mask _ => true
  | .bound c _ => c.fact.kind == .aggregate
  | .toText x => x.aggregate
  | .node _ xs => xs.attach.any fun x => have := List.sizeOf_lt_of_mem x.property; x.val.aggregate
  | .field _ => false

/-- Positive matches use complete expression identity. Negative matches
also need assurance that an implicit conversion or constant transformation
cannot erase the difference. In particular, two different cast spellings
do not by themselves establish unequal GROUP BY expressions. -/
def Term.rigid : Term → Bool
  | .stock _ | .field _ => true
  | .mask xs => xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; x.val.rigid
  | .bound c _ => c.fact.kind != .cast
  | .toText x => x.rigid
  | .node (.unary .not _) xs | .node (.coalesce _) xs =>
    xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; x.val.rigid
  | .node (.literal (.bool _)) [] | .node .null [] => true
  | _ => false

/-- A complete grouped expression masks its children. Otherwise every
free reference needs to be grouped. An aggregate consumes its arguments
before grouping and contributes no free reference. -/
def Term.covered (keys : List Term) (term : Term) : Bool :=
  keys.contains term || match term with
    | .stock _ | .mask _ => true
    | .field _ => false
    | .bound c n => c.fact.kind == .aggregate || keys.contains (.field n)
    | .toText x => x.covered keys
    | .node _ xs =>
      xs.attach.all fun x => have := List.sizeOf_lt_of_mem x.property; x.val.covered keys

theorem covered_exact (keys : List Term) (t : Term) (hit : keys.contains t = true) :
    t.covered keys = true := by
  rw [Term.covered.eq_def, hit]
  rfl

theorem covered_bound (keys : List Term) (c : SystemCall.Candidate) (n : Name) :
    (Term.bound c n).covered keys = true ↔ keys.contains (.bound c n) = true ∨
      (c.fact.kind == .aggregate) = true ∨ keys.contains (.field n) = true := by
  simp [Term.covered]

/-- GROUPING accepts exact grouping expressions only. A primary key
dependency can cover an ordinary reference without making that
reference a grouping expression. -/
def Term.maskInputs : Term → List Term
  | .mask args => args
  | .toText x => x.maskInputs
  | .node _ xs => xs.attach.flatMap fun x => have := List.sizeOf_lt_of_mem x.property; x.val.maskInputs
  | _ => []

structure Target where
  position : Nat
  name : Name
  term : Term
  value : Composition.Value

inductive Role where
  | having
  | ordering
  | grouping
  | distinctOn
  deriving BEq

structure Clause where
  role : Role
  expr : E

def Clause.slot (c : Clause) : Slot :=
  if c.role == .having then predicate c.expr else operand c.expr

structure Plan where
  source : Advanced.From
  projection : Frame Q
  labels : List Name
  clauses : List Clause
  groups : List E
  grouped : Bool
  distinct : Bool

/-- Bind the SELECT list and WHERE first, then HAVING, ORDER BY and
finally GROUP BY. Reuse the ordinary projection checker only for the
first two. Its predicate and output columns retain their original labels. -/
def plan? (q : Q) : Option Plan := do
  let ⟨.select ⟨items,some src@(.table _ _ [] _),wh,gs,h,distinct,onKeys⟩,[],false,orders,none,none,[],false⟩ := q
    | none
  let grouped := !gs.isEmpty || h.isSome
  guard (!(distinct && !onKeys.isEmpty) && orders.all (fun o => o.direction.stock))
  let shape ← AggregateContract.groupingShape gs
  let (_,proj) ← queryFrame? {body := .select {items, source := some src, whereClause := wh}}
  let targets ← items.mapM target?
  guard (grouped || distinct || !onKeys.isEmpty ||
    targets.any (fun (slot,_) => (maskArgs? slot.expr).isSome))
  let clauses := (h.toList.map fun e => Clause.mk .having e) ++
    (orders.map fun o => Clause.mk .ordering o.expr) ++ (shape.keys.map fun e => Clause.mk .grouping e) ++
    (onKeys.map fun e => Clause.mk .distinctOn e)
  return ⟨src,proj,targets.map Prod.snd,clauses,gs,grouped,distinct⟩

def Plan.slots (p : Plan) := p.projection.slots ++ p.clauses.map Clause.slot

def targets? (s : Snapshot) (scope : SelectContract.Scope) (p : Plan) (values : List Composition.Value) :
    Option (List Target) := do
  guard (values.length == p.projection.slots.length)
  (p.labels.zip (p.projection.slots.zip values)).zipIdx.mapM fun ((label, slot, value), pos) => do
    return ⟨pos,label, ← term? s scope 256 slot.expr, value⟩

def inputName (scope : SelectContract.Scope) (n : Name) : Bool :=
  (scope.columns none).any (·.name == n) || (SystemAttributeContract.attribute? n).isSome

/-- GROUP BY consults the FROM namespace first. ORDER BY has the
opposite priority. HAVING cannot reuse SELECT labels or ordinals. -/
def labelTargets (scope : SelectContract.Scope) (targets : List Target) (role : Role) (n : Name) :=
  if role == .having || (role == .grouping && inputName scope n) then []
  else targets.filter (·.name == n)

theorem input_first (scope : SelectContract.Scope) (targets : List Target) (n : Name)
    (found : inputName scope n = true) : labelTargets scope targets .grouping n = [] := by
  unfold labelTargets
  rw [found]
  rfl

theorem output_first (scope : SelectContract.Scope) (targets : List Target) (n : Name) :
    labelTargets scope targets .ordering n = targets.filter (·.name == n) := by
  rfl

/-- A reference can fail, reuse a target, or require a fresh SQL99
expression derivation. Defer if equivalent analyzed targets might have
different surface forms beyond the supported identity rules. -/
def reference? (scope : SelectContract.Scope) (targets : List Target) (c : Clause) :
    Option (Answer (Option Target)) := do
  if c.role == .having then return .ok none
  match sortSyntax c.expr with
  | .integer n =>
    if n > 0 then
      if let some t := targets[n.toNat - 1]? then return .ok (some t)
    return .error "42P10"
  | .numericConstant | .otherConstant => return .error "42601"
  | .expression =>
    let .column none n none := c.expr | return .ok none
    let t :: ts := labelTargets scope targets c.role n | return .ok none
    if ts.all (·.term == t.term) then return .ok (some t)
    guard (t.term.rigid && ts.any fun u => u.term.rigid && u.term != t.term)
    return .error "42702"

/-- Only the ORDER BY key needs a sort operator. The stock xid and cid
types have hash equality sufficient for grouping, but no default B-tree
ordering. A system attribute is never a boolean predicate. -/
def physical (role : Role) (name : Name) (attr : SystemAttributeContract.Native) : Answer Term :=
  match role with
  | .having => .error "42804"
  | .ordering => if attr == .xid || attr == .cid then .error "42883" else .ok (.field name)
  | .grouping | .distinctOn => .ok (.field name)

def keyResult? (scope : SelectContract.Scope) (role : Role) (t : Term) (v : Composition.Value) :
    Option (Answer Term) := do
  if role == .having then return .ok t -- required boolean already checked by Sequence
  if role == .grouping && t.aggregate then return .error "42803"
  let base ← v.base
  let valid ← (checkCompleteExprCore _ [] (checkExpressionSubquery 1024 .basicV37 [] [])
    1024 .basicV37 [] scope v.term).toOption
  guard (AggregateContract.comparable true base base valid.derivation)
  return .ok t

variable {s : Snapshot} {scope : SelectContract.Scope} {targets : List Target}

/-- Prove a clause either by an existing output reference, by the
hidden-attribute namespace, or by an independent expression derivation.
For the latter only, add the calls actually visited to the trace. -/
inductive Resolved (s : Snapshot) (scope : SelectContract.Scope) (targets : List Target)
    (c : Clause) : Answer Term → Trace s scope → Prop where
  | invalid (failed : reference? scope targets c = some (.error code)) :
      Resolved s scope targets c (.error code) []
  | reference (found : reference? scope targets c = some (.ok (some t)))
      (checked : keyResult? scope c.role t.term t.value = some answer) :
      Resolved s scope targets c answer []
  | hidden (fresh : reference? scope targets c = some (.ok none))
      (found : SystemAttributeContract.hiddenField? scope (.expression c.expr none) =
        some (.system table label name attr false)) :
      Resolved s scope targets c (physical c.role name attr) []
  | failed (fresh : reference? scope targets c = some (.ok none))
      (invalid : Sequence s scope [c.slot] (.error code) calls) :
      Resolved s scope targets c (.error code) calls
  | expression (fresh : reference? scope targets c = some (.ok none))
      (valid : Sequence s scope [c.slot] (.ok [v]) calls)
      (bound : term? s scope 256 c.expr = some t)
      (checked : keyResult? scope c.role t v = some answer) :
      Resolved s scope targets c answer calls

def resolve? (s : Snapshot) (scope : SelectContract.Scope) (targets : List Target) (c : Clause) :
    Option (Checked (Resolved s scope targets c)) := do
  match ref : reference? scope targets c with
  | none => none
  | some (.error _) => return ⟨_,_,.invalid ref⟩
  | some (.ok (some t)) =>
    match result : keyResult? scope c.role t.term t.value with
    | some _ => return ⟨_,_,.reference ref result⟩
    | none => none
  | some (.ok none) =>
    match hidden : SystemAttributeContract.hiddenField? scope (.expression c.expr none) with
    | some (.system _ _ _ _ false) => return ⟨_,_,.hidden ref hidden⟩
    | _ =>
      let ⟨a,_,proof⟩ ← analyze? s scope [c.slot] true
      match a,proof with
      | .error _,proof => return ⟨_,_,.failed ref proof⟩
      | .ok [v],proof =>
        match bound : term? s scope 256 c.expr with
        | none => none
        | some t =>
          match checked : keyResult? scope c.role t v with
          | some _ => return ⟨_,_,.expression ref proof bound checked⟩
          | none => none
      | _,_ => none

/-- PostgreSQL uses target entry identities for DISTINCT ON. Two
equal expressions can occupy different numbered positions. A fresh
expression reuses the first equal output, or gets a hidden sort key. -/
inductive SortRef where
  | output (index : Nat)
  | hidden (term : Term)
  deriving BEq

def sortRef (scope : SelectContract.Scope) (ts : List Target) (c : Clause) (t : Term) : SortRef :=
  match reference? scope ts c with
  | some (.ok (some target)) => .output target.position
  | _ => match ts.find? (·.term == t) with
    | some target => .output target.position
    | none => .hidden t

theorem sort_position (scope : SelectContract.Scope) (ts : List Target) (c : Clause) (t : Term)
    (ref : reference? scope ts c = some (.ok (some a))) :
    sortRef scope ts c t = .output a.position := by
  simp [sortRef,ref]

structure Terms where
  keys : List Term := []
  consumers : List Term := []
  orders : List SortRef := []
  distinctOn : List SortRef := []

def Terms.insert (scope : SelectContract.Scope) (ts : List Target)
    (c : Clause) (t : Term) (rest : Terms) : Terms :=
  let user := {rest with consumers := t :: rest.consumers}
  match c.role with
  | .grouping => {rest with keys := t :: rest.keys}
  | .having => user
  | .ordering => {user with orders := sortRef scope ts c t :: rest.orders}
  | .distinctOn => {user with distinctOn := sortRef scope ts c t :: rest.distinctOn}

inductive Clauses (s : Snapshot) (scope : SelectContract.Scope) (targets : List Target) :
    List Clause → Answer Terms → Trace s scope → Prop where
  | nil : Clauses s scope targets [] (.ok {}) []
  | failed (bad : Resolved s scope targets c (.error code) calls) :
      Clauses s scope targets (c :: cs) (.error code) calls
  | next {c : Clause} (head : Resolved s scope targets c (.ok value) first)
      (tail : Clauses s scope targets cs rest more) :
      Clauses s scope targets (c :: cs) (rest.map (Terms.insert scope targets c value)) (first ++ more)

def clauses? (s : Snapshot) (scope : SelectContract.Scope) (targets : List Target) :
    (cs : List Clause) → Option (Checked (Clauses s scope targets cs))
  | [] => some ⟨_,_,.nil⟩
  | c :: cs => do
    let ⟨a,_,proof⟩ ← resolve? s scope targets c
    match a,proof with
    | .error _,proof => return ⟨_,_,.failed proof⟩
    | .ok _,proof =>
      let rest ← clauses? s scope targets cs
      return ⟨_,_,.next proof rest.proof⟩

/-- Traverse the grouping tree in the same order as groupShape, consuming
the *resolved* keys. For example the intersection of (m.i) and (i)
includes the same field even if neither spelling is shared. Both ROLLUP
and CUBE include an empty alternative. -/
def mandatory : Nat → E → StateT (List Term) Option (List Term)
  | 0,_ => failure
  | fuel+1,.pgScalar (.grouping kind _) xs => do
    let gs ← xs.mapM (mandatory fuel)
    match kind with
    | .empty | .rollup | .cube => return []
    | .tuple | .all | .distinct => return gs.flatten
    | .sets => return (gs.head?.getD []).filter fun t => gs.all (·.contains t)
  | _+1,_ => do
    let t :: rest ← get | failure
    set rest
    return [t]

def common? (groups : List E) (keys : List Term) : Option (List Term) := do
  let (parts,[]) ← (groups.mapM (mandatory 128)).run keys | none
  return parts.flatten

def fields (keys : List Term) := keys.filterMap fun | .field n => some n | _ => none

/-- Recheck expression nullability in a subtotal row. An exact key stops
the traversal. The key itself can disappear, but an expression present
in every set is unaffected by its components. Replace an optional key
with a nullable value of the same type. Rebuilding the enclosing frame
distinguishes strict arithmetic from IS NULL and COALESCE with a
non-null fallback. Aggregate inputs belong to the original table. -/
private def subtotal? (scope : SelectContract.Scope) (keys common : List Term) :
    Nat → Term → E → Option E
  | 0,_,_ => none
  | fuel+1,t,e => do
    if keys.contains t then
      if common.contains t then return e
      let info ← (checkCompleteExprCore _ [] (checkExpressionSubquery 1024 .basicV37 [] [])
        1024 .basicV37 [] scope e).toOption
      let ty ← info.type
      return standIn ⟨"",ty,info.derivation.identity⟩
    match t with
    | .node _ children =>
      let f ← frame? e
      guard (f.slots.length == children.length)
      f.fill (← (children.zip f.slots).mapM fun (child,slot) =>
        subtotal? scope keys common fuel child slot.expr)
    | _ => return e

private def subtotalNullable (scope : SelectContract.Scope) (keys common : List Term)
    (t : Target) : Bool :=
  let nullable : Option Bool := do
    let e ← subtotal? scope keys common 256 t.term t.value.term
    let info ← (checkCompleteExprCore _ [] (checkExpressionSubquery 1024 .basicV37 [] [])
      1024 .basicV37 [] scope e).toOption
    return (← info.type).nullable
  nullable.getD true

def adjusted (scope : SelectContract.Scope) (ts : List Target) (keys common : List Term)
    (cols : List OutputColumn) :=
  if keys.all common.contains then cols
  else ts.zipWith (fun target col =>
    if col.type.nullable || subtotalNullable scope keys common target then
      {col with type.nullable := true}
    else col) cols

def consumers (ts : List Target) (terms : Terms) := ts.map Target.term ++ terms.consumers

/-- ORDER BY may end partway through the DISTINCT ON list. After the
first unrelated sort key it is too late to add another DISTINCT ON key. -/
def prefixAllowed (keys orders : List SortRef) : Bool :=
  let unique := orders.eraseDups
  let leading := unique.takeWhile keys.contains
  leading.length == unique.length || keys.all leading.contains

def SortRef.rigid : SortRef → Bool
  | .output _ => true
  | .hidden t => t.rigid

def distinct? (plain : Bool) (ts : List Target) (terms : Terms)
    (cols : List OutputColumn) : Option Bool := do
  if plain then guard (cols.all AggregateContract.sortable)
  let good := if plain then terms.orders.all (· matches .output _)
    else prefixAllowed terms.distinctOn terms.orders
  if good then return true
  guard (ts.all (·.term.rigid) && terms.orders.all SortRef.rigid && terms.distinctOn.all SortRef.rigid)
  return false

/-- Ordinary reads can also be justified by a nondeferrable primary
key common to every alternative. GROUPING arguments have the separate
exact-membership obligation below, even when the key suffices. -/
def readable? (schema : String) (catalog : Catalog) (p : Plan) (reads keys common : List Term) :
    Option Bool := do
  if !p.grouped && !reads.any Term.aggregate then return true
  if reads.all (Term.covered keys) then return true
  let dep ← KeyMetadata.dependency? schema catalog p.source (fields common)
  guard (dep || keys.all Term.rigid)
  return dep

theorem dependency_required {schema catalog p reads keys common}
    (grouping : (p.grouped || reads.any Term.aggregate) = true)
    (missing : ∃ t ∈ reads, t.covered keys = false)
    (valid : readable? schema catalog p reads keys common = some true) :
    KeyMetadata.dependency? schema catalog p.source (fields common) = some true := by
  have fail : reads.all (Term.covered keys) = false := by simpa [List.all_eq_true] using missing
  have need : (!p.grouped && !reads.any Term.aggregate) = false := by
    simp only [Bool.or_eq_true] at grouping
    rcases grouping with h | h <;> simp [h]
  simp [readable?, need, fail] at valid
  cases h : KeyMetadata.dependency? schema catalog p.source (fields common) with
  | none => simp [h] at valid
  | some b => cases b <;> simp_all [Option.bind_eq_some_iff]

def arguments (ts : List Target) (terms : Terms) :=
  (consumers ts terms).flatMap Term.maskInputs

inductive Membership (schema : String) (catalog : Catalog) (p : Plan)
    (ts : List Target) (terms : Terms) (common : List Term) (cols : List OutputColumn) : Decision → Prop where
  | sortError (invalid : distinct? p.distinct ts terms cols = some false) :
      Membership schema catalog p ts terms common cols (.reject "42P10")
  | invalidMask (sorted : distinct? p.distinct ts terms cols = some true)
      (safe : terms.keys.all Term.rigid = true)
      (missing : ∃ t ∈ arguments ts terms, t.rigid = true ∧ terms.keys.contains t = false) :
      Membership schema catalog p ts terms common cols (.reject "42803")
  | ungrouped (sorted : distinct? p.distinct ts terms cols = some true)
      (invalid : readable? schema catalog p (consumers ts terms) terms.keys common = some false) :
      Membership schema catalog p ts terms common cols (.reject "42803")
  | project (sorted : distinct? p.distinct ts terms cols = some true)
      (masks : ∀ t ∈ arguments ts terms, terms.keys.contains t = true)
      (valid : readable? schema catalog p (consumers ts terms) terms.keys common = some true) :
      Membership schema catalog p ts terms common cols (.project cols)

theorem Membership.no_conflict {schema catalog p ts terms common cols out}
    (valid : Membership schema catalog p ts terms common cols (.project out))
    (bad : Membership schema catalog p ts terms common cols (.reject code)) : False := by
  cases valid with
  | project sorted masks ok =>
    cases bad with
    | sortError bad => simp [sorted] at bad
    | ungrouped _ bad => simp [ok] at bad
    | invalidMask _ _ missing =>
      obtain ⟨t,mem,_,miss⟩ := missing
      simp [masks t mem] at miss

def membership? (schema : String) (catalog : Catalog) (p : Plan) (ts : List Target)
    (terms : Terms) (common : List Term) (cols : List OutputColumn) :
    Option {d // Membership schema catalog p ts terms common cols d} := do
  match sort : distinct? p.distinct ts terms cols with
  | none => none
  | some false => return ⟨_,.sortError sort⟩
  | some true =>
    if bad : terms.keys.all Term.rigid = true ∧
        (arguments ts terms).any (fun t => t.rigid && !terms.keys.contains t) = true then
      return ⟨_,.invalidMask sort bad.1 (by simpa [List.any_eq_true] using bad.2)⟩
    match ok : readable? schema catalog p (consumers ts terms) terms.keys common with
    | none => none
    | some false => return ⟨_,.ungrouped sort ok⟩
    | some true =>
      if hit : (arguments ts terms).all terms.keys.contains = true then
        return ⟨_,.project sort (List.all_eq_true.mp hit) ok⟩
      none

inductive Judgment (schema : String) (s : Snapshot) (catalog : Catalog) (scope : SelectContract.Scope) (p : Plan) :
    Trace s scope → Decision → Prop where
  | early (error : Sequence s scope p.projection.slots (.error code) calls) :
      Judgment schema s catalog scope p calls (.reject code)
  | clause (items : Sequence s scope p.projection.slots (.ok values) first)
      (bound : targets? s scope p values = some ts)
      (error : Clauses s scope ts p.clauses (.error code) more) :
      Judgment schema s catalog scope p (first ++ more) (.reject code)
  | complete (items : Sequence s scope p.projection.slots (.ok values) first)
      (bound : targets? s scope p values = some ts)
      (analyzed : Clauses s scope ts p.clauses (.ok terms) more)
      (lift : p.projection.fill (values.map Composition.Value.term) = some q)
      (projection : SelectValid .basicV37 catalog [] q cols)
      (normalized : common? p.groups terms.keys = some common)
      (membership : Membership schema catalog p ts terms common
        (adjusted scope ts terms.keys common cols) decision) :
      Judgment schema s catalog scope p (first ++ more) decision

structure Result (schema : String) (s : Snapshot) (catalog : Catalog) (scope : SelectContract.Scope) (p : Plan) where
  calls : Trace s scope
  decision : Decision
  proof : Judgment schema s catalog scope p calls decision

def derive? (schema : String) (s : Snapshot) (catalog : Catalog) (scope : SelectContract.Scope) (p : Plan) :
    Option (Result schema s catalog scope p) := do
  let ⟨a,_,items⟩ ← analyze? s scope p.projection.slots true
  match a,items with
  | .error _,items => return ⟨_,_,.early items⟩
  | .ok vs,items =>
    match bound : targets? s scope p vs with
    | none => none
    | some ts =>
      let ⟨b,_,other⟩ ← clauses? s scope ts p.clauses
      match b,other with
      | .error _,other => return ⟨_,_,.clause items bound other⟩
      | .ok terms,other =>
        match lift : p.projection.fill (vs.map Composition.Value.term) with
        | none => none
        | some q =>
          let projection ← (SelectContract.checkQuery .basicV37 catalog [] q).toOption
          match normalized : common? p.groups terms.keys with
          | none => none
          | some common =>
            let ⟨_,member⟩ ← membership? schema catalog p ts terms common
              (adjusted scope ts terms.keys common projection.output)
            return ⟨_,_,.complete items bound other lift projection.valid normalized member⟩

def closed (s : Snapshot) (scope : SelectContract.Scope) (p : Plan) : Bool :=
  s.extended.isEmpty || p.projection.slots.all (fun slot => registrySafe s scope 256 slot.expr) &&
    p.clauses.all fun c =>
      -- A bare target label or an unqualified input has no function
      -- arguments. Only qualified field notation can imply a row call.
      (c.expr matches .column none _ none) || registrySafe s scope 256 c.expr

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decodeIncludingSystem schema = some snapshot
  catalog : Catalog
  tables : Advanced.decodeCatalogJson schema = .ok catalog
  environment : EnvironmentEvidence .basicV37 catalog []
  plan : Plan
  shape : plan? q = some plan
  scope : SelectContract.Scope
  source : SourceValid .basicV37 catalog [] [] (some plan.source) scope []
  registry : closed snapshot scope plan = true
  calls : Trace snapshot scope
  decision : Decision
  valid : Judgment schema snapshot catalog scope plan calls decision

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  match shape : plan? q, supplied : decodeIncludingSystem schema, tables : Advanced.decodeCatalogJson schema with
  | some p,some s,.ok catalog =>
    let ⟨env⟩ ← (checkEnvironment .basicV37 catalog []).toOption
    let src ← (checkSource 1024 .basicV37 catalog [] [] (some p.source)).toOption
    if ok : src.uses = [] ∧ closed s src.scope p = true then
      let r ← derive? schema s catalog src.scope p
      guard (r.calls.any fun | .system _ | .maskLimit => true | _ => false)
      return ⟨s,supplied,catalog,tables,env,p,shape,src.scope,ok.1 ▸ src.valid,ok.2,r.calls,r.decision,r.proof⟩
    none
  | _,_,_ => none

end SQLean.VisibleScalar.Grouping
