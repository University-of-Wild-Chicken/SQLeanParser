import SQLean.PLpgSQL.CursorEntry

/-! First use of table-independent integer queries. A descriptor gives the
column type, but cannot by itself decide whether the destination is assigned
SQL NULL. Count rows and nulls separately, without choosing a scan order.
All judgments are about an invocation after successful compilation. -/
namespace SQLean.PLpgSQL.ClosedQuery
open Advanced SelectContract
open Lean (Json toJson)

inductive Rows where
  | data (nullBits : List Bool)
  | division
  | overflow

private def singleton? (q : Advanced.Query) : Option Rows := do
  let base := match q.body with
    | .select sel => if sel.whereClause == some (.literal (.bool true)) then
        {q with body := .select {sel with whereClause := none}} else q
    | _ => q
  let s ← CursorEntry.scalar? base
  match s.value with
  | .value (.int v) => return .data (if s.predicate.isSome then [] else [v.isNone])
  | .division => do guard s.predicate.isNone; return .division
  | .overflow => do guard s.predicate.isNone; return .overflow
  | _ => none

private def integerRow? : List Advanced.Expr → Option Bool
  | [.literal (.int n)] | [.unary .neg (.literal (.int n))] => do
    guard (n ≤ 2147483647)
    return false
  | [.cast .null ⟨.int,[]⟩] => some true
  | _ => none

/-- A one-column int4 ordering determines the null bucket even when
the order of equal non-null values is unknown. The default is NULLS LAST
for ASC and NULLS FIRST for DESC. -/
private def nullsFirst? (q : Advanced.Query) : Option Bool := do
  let [⟨_,.basic desc,nf⟩] := q.orderBy | none
  return nf.getD desc

private def buckets (first : Bool) (xs : List Bool) :=
  let nulls := List.replicate (xs.count true) true
  let values := List.replicate (xs.length - xs.count true) false
  if first then nulls ++ values else values ++ nulls

theorem orderedWindow {xs ys : List Bool} (perm : xs.Perm ys) (first : Bool) (off lim : Nat) :
    ((buckets first xs).drop off).take lim = ((buckets first ys).drop off).take lim := by
  simp only [buckets, perm.count_eq, perm.length_eq]

private def amount? (fallback : Nat) : Option Advanced.Expr → Option Nat
  | none => some fallback
  | some (.literal (.int n)) => do guard (n ≤ 2147483647); return n
  | _ => none

private def window? (q : Advanced.Query) (xs : List Bool) : Option Rows := do
  let off ← amount? 0 q.offset
  let lim ← amount? xs.length q.limit
  if off ≥ xs.length || lim == 0 then return .data []
  if off == 0 && lim ≥ xs.length then return .data xs
  if let some first := nullsFirst? q then
    return .data (((buckets first xs).drop off).take lim)
  -- A proper unordered slice of a mixed bag may contain different
  -- numbers of nulls. No witness should come from the spelling order.
  guard (xs.count true == 0 || xs.count true == xs.length)
  return .data ((xs.drop off).take lim)

/-- No reference to a caller relation or a PL variable can occur here.
UNION ALL uses independently typed, total branches. VALUES has exactly one
int4 per row and the projection must be the sole, unambiguous column. -/
private def rows? (reserved : List Name) (q : Advanced.Query) : Option Rows := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  let ordinal := match q.orderBy with
    | [] | [⟨.literal (.int 1),.basic _,_⟩] => true
    | _ => false
  if let .values rows := q.body then
    guard (ordinal && !rows.isEmpty)
    return ← window? q (← rows.mapM integerRow?)
  if let .set .union true a b := q.body then
    guard ordinal
    let .data left ← singleton? a | none
    let .data right ← singleton? b | none
    return ← window? q (left ++ right)
  if let .select ⟨[.expression (.column none col none) none],
      some (.derived sub rel [key] false),pred,[],none,false,[]⟩ := q.body then
    guard (col == key && TableNamespace.idOK col && TableNamespace.idOK rel &&
      !reserved.contains col && !reserved.contains rel)
    if !ordinal then
      let [⟨.column none n none,.basic _,_⟩] := q.orderBy | none
      guard (n == col)
    let .values rows := sub.body | none
    guard (!rows.isEmpty && sub == {body := .values rows})
    let bits ← rows.mapM integerRow?
    match pred with
    | none | some (.literal (.bool true)) => return ← window? q bits
    | some (.literal (.bool false)) => return ← window? q []
    | _ => none
  guard ordinal
  match ← singleton? {body := q.body} with
  | .data bits => window? q bits
  | error => do guard (q.limit.isNone && q.offset.isNone); return error

inductive Action where
  | into (strict : Bool)
  | scalar (store : Bool)
  | queryLoop | drain
  | cursorLoop
  | fetch (count : Nat)

def Action.name : Action → String
  | .into true => "strict-into"
  | .into false => "select-into"
  | .scalar true => "scalar-assignment"
  | .scalar false => "scalar-return"
  | .queryLoop => "query-loop"
  | .drain => "query-drain"
  | .cursorLoop => "cursor-loop"
  | .fetch _ => "fetch-next"

structure Site where
  action : Action
  query : Advanced.Query
  locals : List Name
  notNull : Bool
  noReturn : Bool

private def userName (n : Name) : Bool :=
  localNameValid n && !n.startsWith "$" && !["found","sqlstate","sqlerrm"].contains n

private def initOK (x : PLLocalDecl) : Bool :=
  userName x.name && !x.constant && x.type == ⟨.int,[]⟩ &&
    match x.initializer with
    | some (.literal (.int n)) => n ≤ 2147483647
    | none => !x.notNull
    | _ => false

private def returns (x : Name) : PLProgram → Bool
  | .returnValue (.literal (.int n)) .done => n ≤ 2147483647
  | .returnValue (.column none n none) .done => n == x
  | _ => false

private def finish (inlineBlock : Bool) (x : Name) (tail : PLProgram) :=
  tail == .done || (!inlineBlock && returns x tail)

private def fetches? (c x : Name) (inlineBlock : Bool) : PLProgram → Option (Nat × Bool)
  | .cursorAction name (.fetch .next [target]) rest => do
    guard (name == c && target == x)
    let (n,missing) ← fetches? c x inlineBlock rest
    return (n+1,missing)
  | .cursorAction name .closeCursor tail => do
    guard (name == c && finish inlineBlock x tail)
    return (0,!inlineBlock && tail == .done)
  | tail => do
    guard (finish inlineBlock x tail)
    return (0,!inlineBlock && tail == .done)

private def site? (inlineBlock : Bool) (p : PLProgram) : Option Site := do
  let .declared (.scalar x :: more) body .done := p | none
  guard (initOK x)
  let names := ["found",x.name]
  let simple : Action → Advanced.Query → PLProgram → Option Site := fun a q tail => do
    guard (finish inlineBlock x.name tail)
    return Site.mk a q names x.notNull (!inlineBlock && tail == .done)
  match more,body with
  | [],.selectInto [e] strict [target] pred tail =>
    guard (target == x.name)
    simple (.into strict) {body := .select {items := [.expression e none],whereClause := pred}} tail
  | [],.intoRows q strict [target] tail =>
    guard (target == x.name)
    simple (.into strict) q tail
  | [],.assign target (.scalarQuery q) tail =>
    guard (target == x.name)
    simple (.scalar true) q tail
  | [],.returnValue (.scalarQuery q) .done =>
    guard (!inlineBlock)
    return ⟨.scalar false,q,names,false,false⟩
  | [],.forQuery none [target] q loop tail =>
    guard (target == x.name)
    if loop == .done || loop == .skip .done then return ← simple .drain q tail
    guard (!inlineBlock && returns x.name loop)
    simple .queryLoop q tail
  | [.cursor c none q []],.cursorAction n .openCursor rest =>
    guard (n == c && userName c && c != x.name)
    let (count,missing) ← fetches? c x.name inlineBlock rest
    guard (count > 0)
    return ⟨.fetch count,q,c::names,x.notNull,missing⟩
  | [.cursor c none q []],.forCursor none recName n loop tail [] =>
    guard (n == c && userName c && c != x.name && userName recName && recName != x.name &&
      recName != c && !inlineBlock && returns x.name loop && finish false x.name tail)
    return ⟨.cursorLoop,q,recName::c::names,false,tail == .done⟩
  | _,_ => none

/-- Reaching a missing scalar RETURN is different from completing a DO.
An exhausted fetch and an empty scalar FOR assign NULL. An implicit cursor
record can hold a null field. No order is assumed for a mixed set of rows. -/
inductive Exit where
  | complete | fallthrough | nullTarget | scalarMany | strictEmpty | strictMany
  | division | overflow
  deriving DecidableEq

def Exit.state : Exit → Option String
  | .complete => none
  | .fallthrough => some "2F005"
  | .nullTarget => some "22004"
  | .scalarMany => some "21000"
  | .strictEmpty => some "P0002"
  | .strictMany => some "P0003"
  | .division => some "22012"
  | .overflow => some "22003"

def resolve (s : Site) (size nulls : Nat) : Option Exit := do
  let tail := if s.noReturn then Exit.fallthrough else .complete
  match s.action with
  | .into true =>
    if size == 0 then return .strictEmpty
    if size > 1 then return .strictMany
  | .into false =>
    -- plpgsql.extra_errors = too_many_rows would change the outcome.
    guard (size ≤ 1)
  | .scalar store =>
    if size > 1 then return .scalarMany
    if !store then return .complete
  | .cursorLoop => return if size == 0 then tail else .complete
  | .fetch k =>
    if k > size && s.notNull then return .nullTarget
    if size - nulls < k && s.notNull then return .nullTarget
  | .drain => return if s.notNull && (size == 0 || nulls > 0) then .nullTarget else tail
  | .queryLoop => pure ()
  if s.notNull then
    if size == 0 || nulls == size then return .nullTarget
    if nulls > 0 then
      let first ← nullsFirst? s.query
      if first then return .nullTarget
  if let .queryLoop := s.action then
    if size > 0 then return .complete
  return tail

def decideEntry (s : Site) : Rows → Option Exit
  | .division => some .division
  | .overflow => some .overflow
  | .data xs => resolve s xs.length (xs.count true)

theorem orderIndependent (s : Site) {xs ys : List Bool} (perm : xs.Perm ys) :
    decideEntry s (.data xs) = decideEntry s (.data ys) := by
  simp only [decideEntry, perm.length_eq, perm.count_eq]

theorem zeroLoopTarget (q : Advanced.Query) (names : List Name) (missing : Bool) :
    decideEntry ⟨.queryLoop,q,names,true,missing⟩ (.data []) = some .nullTarget := by
  rfl

/-- Even an unspecified ordering forces a failed write when there
are fewer non-null rows than requested FETCH commands. -/
theorem nullInPrefix (before after : List Bool)
    (few : (before ++ after).length - (before ++ after).count true < before.length) :
    true ∈ before := by
  apply Classical.byContradiction
  intro h
  rw [List.length_append, List.count_append, List.count_eq_zero_of_not_mem h] at few
  have bound : after.count true ≤ after.length := List.count_le_length
  omega

/-- An unordered mixed bag with enough non-null rows to satisfy every
FETCH also admits a different execution that fails on the first row. -/
theorem unknownPrefix (q : Advanced.Query) (names : List Name) (missing : Bool)
    (k size nulls : Nat) (unordered : q.orderBy = []) (someNull : 0 < nulls)
    (positive : 0 < k) (fits : k ≤ size - nulls) :
    resolve ⟨.fetch k,q,names,true,missing⟩ size nulls = none := by
  have ne : nulls ≠ size := by omega
  have nonempty : size ≠ 0 := by omega
  have enough : ¬ k > size := by omega
  simp [resolve, nullsFirst?, unordered, someNull, ne, nonempty, enough, Nat.not_lt.mpr fits]

theorem eof (q : Advanced.Query) (names : List Name) (missing : Bool)
    (k size nulls : Nat) (past : k > size) :
    resolve ⟨.fetch k,q,names,true,missing⟩ size nulls = some .nullTarget := by
  simp [resolve,past]

/-- The result is tied to the entire source block and the checked descriptor
for its actual query. There is no imported row count or return-value oracle. -/
structure Evaluation (isInline : Bool) (p : PLProgram) where
  site : Site
  parsed : site? isInline p = some site
  typed : Descriptor.Certificate .basicV37 [] [] site.query
  int4 : typed.output.map (·.type.base) = [.int32]
  rows : Rows
  projected : rows? site.locals site.query = some rows
  outcome : Exit
  first : decideEntry site rows = some outcome

def evaluate? (isInline : Bool) (p : PLProgram) : Option (Evaluation isInline p) := do
  match h : site? isInline p with
  | none => none
  | some s =>
    let typed ← (Descriptor.check .basicV37 [] [] s.query 512).toOption
    if int4 : typed.output.map (·.type.base) = [.int32] then
      match b : rows? s.locals s.query with
      | none => none
      | some rows =>
        match v : decideEntry s rows with
        | none => none
        | some out => return ⟨s,h,typed,int4,rows,b,out,v⟩
    none

/-! SET effective_io_concurrency is USERSET. The integer check hook may
reject a nonzero setting on a build without prefetch support. A caught
invalid_parameter_value proves the control outcome in either build,
without predicting the value of the setting after this block. -/
structure Setting where
  scope : GucScope
  value : Int
  handlers : PLHandlers

def Setting.cmd (s : Setting) :=
  GucCommand.assign s.scope ["effective_io_concurrency"] (.values [.integer s.value])

private def setting? (p : PLProgram) : Option Setting := do
  let .handled [] (.sqlStatement (.setting (.assign scope ["effective_io_concurrency"]
      (.values [.integer n]))) .done) hs .done := p | none
  let .last [_] _ := hs | none
  guard (0 ≤ n && n ≤ 1000 && knownHandlers hs)
  return ⟨scope,n,hs⟩

private def noOp (p : PLProgram) : Bool := p == .done || p == .skip .done

inductive Completes (hs : PLHandlers) : Option String → Prop where
  | applied : Completes hs none
  | caught (handler : Selects state hs arm) (empty : noOp arm = true) : Completes hs (some state)

def Setting.status (s : Setting) (prefetch : Bool) : Option String :=
  if prefetch || s.value == 0 then none else some "22023"

structure SettingProof (p : PLProgram) where
  site : Setting
  source : setting? p = some site
  state : SessionGucContract.State
  projected : InitialCatalog.settings site.cmd = some state
  enabled : SessionGucContract.Certificate {state with phase := "active"} site.cmd
  arm : Initial.Choice "22023" site.handlers
  empty : noOp arm.action = true
  universal : ∀ prefetch, Completes site.handlers (site.status prefetch)

def settingProof? (p : PLProgram) : Option (SettingProof p) := do
  match h : setting? p with
  | none => none
  | some site =>
    match state : InitialCatalog.settings site.cmd with
    | none => none
    | some s =>
      let enabled ← (SessionGucContract.check {s with phase := "active"} site.cmd).toOption
      let arm ← Initial.choose "22023" site.handlers
      if empty : noOp arm.action = true then
        return ⟨site,h,s,state,enabled,arm,empty,by
          intro prefetch
          unfold Setting.status
          split
          · exact .applied
          · exact .caught arm.selected empty⟩
      none

inductive Result where
  | query (act : Action) (rows : Rows) (outcome : Exit)
  | setting (n : Int)

def Result.issue : Result → Option Diagnostic
  | .setting _ => none
  | .query _ _ outcome =>
    outcome.state.map fun code => ⟨"postgresql." ++ code,match outcome with
      | .nullTarget => "The query assigns NULL to an integer variable declared NOT NULL"
      | .scalarMany => "A scalar subquery returns more than one row"
      | .fallthrough => "The selected path reaches the end of a scalar function without RETURN"
      | .strictEmpty => "SELECT INTO STRICT finds no rows"
      | .strictMany => "SELECT INTO STRICT finds more than one row"
      | .division => "Integer division by zero while evaluating the closed query"
      | .overflow => "Integer arithmetic overflows int4 while evaluating the closed query"
      | .complete => ""⟩

def Result.conditions : Result → List String
  | .setting _ => [
    "After successful inline compilation, an ordinary top-level transaction runs PostgreSQL 16.15's USERSET hook for effective_io_concurrency, with or without prefetch support. There are no custom hooks, parallel restrictions or resource failures.",
    "Completion does not specify the subsequent session value. An unsupported setting is caught by the matching handler."]
  | .query .. => [
    "After successful compilation, use ordinary PostgreSQL 16.15 integer arithmetic and PL/pgSQL name resolution, without custom hooks or resource failures. The query has no external table inputs.",
    "PostgreSQL 16 supplies a fresh portal for an unassigned bound cursor. Only an explicit one-column ORDER BY determines null placement. No returned integer is asserted."]

def Result.report (r : Result) (isInline : Bool) : Json :=
  let stage := if isInline then "inline-entry" else "function-invocation"
  match r with
  | .setting n => Json.mkObj [("stage",stage),("action","prefetch-setting"),
      ("requested",toJson n),("caughtIfRejected","22023"),("sqlstate",.null)]
  | .query a rows out =>
    let counts := match rows with
      | .data xs => [("rows",toJson xs.length),("nullRows",toJson (xs.count true))]
      | _ => []
    let ops := match a with | .fetch n => [("fetchCommands",toJson n)] | _ => []
    Json.mkObj ([("stage",toJson stage),("action",toJson a.name),("sqlstate",toJson out.state)] ++ counts ++ ops)

private def fallback (reason : String) : Bool :=
  ["plpgsql_query_null","plpgsql_query_shape","plpgsql_nullable_value","plpgsql_into_no_rows",
    "routine_plpgsql_fallthrough"].contains reason

private def ordinary (r : Routine) : Bool :=
  r.schema.all (· == "public") && r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩ &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.properties.isEmpty &&
    r.defaults.isEmpty && RoutineContract.headerSupported r

private def emptyTables (source : String) : Bool :=
  (Json.parse source).toOption == some (Json.mkObj [("tables",.arr #[])])

structure Invocation (source : String) (r : Routine) where
  tables : emptyTables source = true
  header : ordinary r = true
  program : PLProgram
  body : r.body = .plpgsql program
  proof : Evaluation false program

def Invocation.result {source r} (cert : Invocation source r) : Result :=
  .query cert.proof.site.action cert.proof.rows cert.proof.outcome

private def invocation? (source : String) (r : Routine) : Option (Invocation source r) := do
  if h : emptyTables source = true ∧ ordinary r = true then
    match b : r.body with
    | .plpgsql p => return ⟨h.1,h.2,p,b,← evaluate? false p⟩
    | _ => none
  else none

def function? (source : String) (r : Routine) (reason : String) : Option (Invocation source r) := do
  guard (fallback reason)
  invocation? source r

/-- A well-typed scalar subquery can still yield more than one row.
Only a proved cardinality violation can override a positive body check. -/
def scalarMany? (source : String) (r : Routine) :
    Option {cert : Invocation source r // cert.proof.outcome = .scalarMany} := do
  let cert ← invocation? source r
  if h : cert.proof.outcome = .scalarMany then return ⟨cert,h⟩
  none

inductive Inline (source : String) (p : PLProgram) where
  | query (tables : emptyTables source = true) (proof : Evaluation true p)
  | setting (tables : emptyTables source = true) (proof : SettingProof p)

def Inline.result {source p} : Inline source p → Result
  | .query _ cert => .query cert.site.action cert.rows cert.outcome
  | .setting _ cert => .setting cert.site.value

def inline? (source : String) (p : PLProgram) (reason : String) : Option (Inline source p) := do
  if h : emptyTables source = true then
    if reason == "guc.catalog" then return .setting h (← settingProof? p)
    guard (fallback reason)
    return .query h (← evaluate? true p)
  none

end SQLean.PLpgSQL.ClosedQuery
