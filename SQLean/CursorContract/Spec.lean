import SQLean.SelectContract.Spec

namespace SQLean.CursorContract
open Advanced SelectContract

def profileName := "sqlean-pg16-cursor-v0.1"

inductive Phase where | idle | active | failed deriving Repr, BEq, DecidableEq
inductive Position where | before | onRow | after | unknown deriving Repr, BEq, DecidableEq

structure Entry where
  declaration : CursorDeclaration
  parameters : SelectContract.ParameterEnv
  output : List OutputColumn
  position : Position
  scrollable : Option Bool
  committed : Bool
  deriving Repr, BEq

structure State where
  transaction : Phase
  readOnly : Bool
  cursors : List Entry
  deriving Repr, BEq

def named (s : State) (name : Name) := s.cursors.filter (fun e => e.declaration.name == name)

def held (d : CursorDeclaration) := d.hold.getD false

/-- A top-level locking clause only marks real relations. In particular,
SELECT 1 FOR UPDATE has no row mark. Complex lock-target propagation
requires a richer account of range-table entries. -/
def topRowLock? (q : Advanced.Query) : Option Bool :=
  if q.locking.isEmpty then some false else
  match q.body with
  | .select s => match s.source with
    | none => some false
    | some (.table _ _ _ schema) => if schema.isSome || q.ctes.isEmpty then some true else none
    | _ => none
  | _ => none

private def plainExpr : Advanced.Expr → Bool
  | .literal .. | .null | .column .. | .parameter .. | .decimal .. | .contextValue .. | .countAll => true
  | .cast a _ | .collate a _ | .unary _ a | .extract _ a | .isNull a _ | .aggregate _ a _ => plainExpr a
  | .binary _ a b | .pattern a b _ | .regex a b .. | .concat a b | .overlap a b
  | .jsonAccess _ a b | .containment a b _ | .distinctFrom a b _ | .nullIf a b => plainExpr a && plainExpr b
  | _ => false

/-- Small syntactically query-free expression fragment for read-only sessions.
A row lock inside a nested subquery can be checked by the executor even
when the top-level query has no row mark. -/
def readOnlyShape (q : Advanced.Query) : Bool :=
  q.ctes.isEmpty && q.orderBy.all (fun o => plainExpr o.expr) && q.limit.all plainExpr && q.offset.all plainExpr &&
  match q.body with
  | .select s => (s.source.all fun | .table .. => true | _ => false) &&
      s.items.all (fun | .all .. => true | .expression e _ => plainExpr e) &&
      s.whereClause.all plainExpr && s.having.all plainExpr && s.groupBy.all plainExpr && s.distinctOn.all plainExpr
  | .values rows => rows.all (·.all plainExpr)
  | .namedWindows .. | .fetchWithTies _ | .set .. => false

def declaredScroll (d : CursorDeclaration) : Option Bool :=
  if d.options.contains .noScroll || topRowLock? d.query == some true then some false
  else if d.options.contains .scroll then some true else none

def optionsValid (d : CursorDeclaration) : Bool :=
  !(d.options.contains .scroll && d.options.contains .noScroll) &&
    !(d.options.contains .insensitive && d.options.contains .asensitive) &&
    (topRowLock? d.query != some true || (!held d && !d.options.contains .scroll && !d.options.contains .insensitive))

def nameValid (n : Name) := !n.isEmpty && n.utf8ByteSize ≤ 63 && !n.contains (Char.ofNat 0)

structure DefinitionValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (d : CursorDeclaration) (output : List OutputColumn) : Prop where
  name : nameValid d.name = true
  noInto : d.into = none
  resolvedLocks : (topRowLock? d.query).isSome = true
  options : optionsValid d = true
  environment : WellFormedEnvironment catalog params
  collations : CollationEnvironment profile catalog
  supported : SupportedEnvironment catalog params
  child : ∃ uses, QueryValid profile catalog params [] d.query output uses ∧
    ∀ p ∈ uses, ∃ n > 0, p = Parameter.numbered n

def entryStateValid (phase : Phase) (e : Entry) : Bool :=
  (!e.committed || held e.declaration) && (phase != .idle || e.committed) &&
    (declaredScroll e.declaration).all (fun b => e.scrollable == some b)

structure StateValid (profile : Profile) (catalog : Catalog) (state : State) : Prop where
  distinct : (state.cursors.map (·.declaration.name)).Nodup
  cursors : ∀ e ∈ state.cursors, DefinitionValid profile catalog e.parameters e.declaration e.output ∧
    entryStateValid state.transaction e = true

/-- A forward-only portal may still perform a repositioning operation whose
implementation only moves forward. Unknown position or planner scrollability
is kept as an explicit proof boundary. -/
inductive BackwardScan where | no | yes | positionDependent deriving Repr, BEq, DecidableEq

private def rewindNeeds : Position → BackwardScan
  | .before => .no | .unknown => .positionDependent | _ => .yes

def backwardScan (move : Bool) (p : Position) : CursorDirection → BackwardScan
  | .forward none => .no
  | .backward none => if move then rewindNeeds p else .yes
  | .absolute n =>
    -- From a current row or the end of the portal, even ABSOLUTE 1
    -- requires a rewind. For later rows the exact position matters.
    if n < 0 then .yes else if n == 0 || n == 1 then rewindNeeds p
    else if p == .before then .no else .positionDependent
  | .relative n | .forward (some n) =>
    if n > 0 then .no else if n < 0 then .yes else
    if move || p == .before || p == .after then .no else if p == .onRow then .yes else .positionDependent
  | .backward (some n) => if n < 0 || (n == 0 && move) then .no else .yes

def nextPosition (move : Bool) (p : Position) : CursorDirection → Position
  | .forward none => .after
  | .backward none => if move then .before else if p == .before then .before else .unknown
  | .absolute n => if n == 0 then .before else .unknown
  | .forward (some n) | .relative n =>
    if n == 0 || (n > 0 && p == .after) || (n < 0 && p == .before) then p else .unknown
  | .backward (some n) =>
    if n == 0 || (n < 0 && p == .after) || (n > 0 && p == .before) then p else .unknown

def countValid : CursorDirection → Bool
  | .forward none | .backward none => true
  | .forward (some n) | .backward (some n) | .absolute n | .relative n => n.natAbs ≤ 2147483647

theorem selectIntoExcluded (h : d.into = some target) :
    ¬ DefinitionValid profile catalog params d output := fun valid => by simp_all [valid.noInto]

def opened (s : State) (d : CursorDeclaration) (params : SelectContract.ParameterEnv) (output : List OutputColumn) : State :=
  {s with cursors := ⟨d, params, output, .before, declaredScroll d, s.transaction == .idle⟩ :: s.cursors}

def advanced (s : State) (e : Entry) (move : Bool) (d : CursorDirection) : State :=
  {s with cursors := s.cursors.map fun x => if x.declaration.name == e.declaration.name then
    {x with position := nextPosition move x.position d} else x}

def closed (s : State) (name : Option Name) : State :=
  {s with cursors := match name with
    | none => []
    | some n => s.cursors.filter (fun e => e.declaration.name != n)}

/-- Model the ordinary end of a top-level transaction. Earlier committed
holdable cursors survive rollback; a new WITH HOLD cursor survives commit. -/
def finishTransaction (s : State) (commit : Bool) (defaultReadOnly : Bool := false) : State :=
  {transaction := .idle, readOnly := defaultReadOnly, cursors := s.cursors.filterMap fun e =>
    if e.committed || (commit && s.transaction == .active && held e.declaration) then some {e with committed := true} else none}

inductive Transition (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (s : State) :
    CursorCommand → State → List OutputColumn → Prop where
  | declare (query : DefinitionValid profile catalog params d output) (fresh : named s d.name = [])
      (transaction : s.transaction = .active ∨ held d = true)
      (locking : s.readOnly = false ∨ (topRowLock? d.query = some false ∧ readOnlyShape d.query = true)) :
      Transition profile catalog params s (.declare d) (opened s d params output) []
  | fetch (binding : named s n = [e]) (count : countValid d = true)
      (scan : backwardScan move e.position d = .no ∨ e.scrollable = some true) :
      Transition profile catalog params s (.fetch move d n) (advanced s e move d) (if move then [] else e.output)
  | close (binding : named s n = [e]) : Transition profile catalog params s (.close (some n)) (closed s (some n)) []
  | closeAll : Transition profile catalog params s (.close none) (closed s none) []

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (environment : Option State) (cmd : CursorCommand) where
  before : State
  supplied : environment = some before
  after : State
  output : List OutputColumn
  live : before.transaction ≠ .failed
  validBefore : StateValid profile catalog before
  transition : Transition profile catalog params before cmd after output
  validAfter : StateValid profile catalog after

end SQLean.CursorContract
