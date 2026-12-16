import SQLean.PLpgSQL.LocalValue
import SQLean.PLpgSQL.EntryFlow
import SQLean.CallContract.Json
import SQLean.PLpgSQL.Portal
import SQLean.RoutineContract.TriggerJson

/-! First-use judgments for scalar PL/pgSQL functions, trigger sites
and anonymous blocks. A successful function installation does not open
a cursor, assign a local, fire a trigger or follow an EXIT. -/
namespace SQLean.PLpgSQL.ControlEntry
open Advanced SelectContract

inductive Outcome where
  | noRow | noIteration | queryNull | queryEnd | argument | exit | returned (value : Nat)
  | triggerEnd | transition | noPublicFunction
  | noCursor | wrongTarget | noParameter | missingTarget | absentPortal (name : Name)
  deriving Repr

def Outcome.reason : Outcome → String
  | .noRow | .queryNull => "plpgsql_query_null"
  | .noPublicFunction => "plpgsql_expression"
  | .noIteration | .queryEnd | .exit | .triggerEnd => "routine_plpgsql_fallthrough"
  | .argument => "plpgsql_assignment_cast"
  | .returned _ => "plpgsql_label_shadow"
  | .transition => "trigger_invocation_context"
  | .noCursor => "plpgsql_portal_descriptor"
  | .wrongTarget => "plpgsql_cursor_target"
  | .noParameter | .missingTarget => "plpgsql_cursor_origin"
  | .absentPortal _ => "plpgsql_portal_rebinding"

def Outcome.rule : Outcome → String
  | .noRow => "empty-cursor-fetch"
  | .queryNull => "empty-query-target"
  | .queryEnd => "empty-query-loop"
  | .noPublicFunction => "missing-public-row-call"
  | .noIteration => "empty-cursor-loop"
  | .argument => "cursor-integer-input"
  | .exit => "exit-to-function-end"
  | .returned _ => "qualified-local"
  | .triggerEnd => "trigger-end"
  | .transition => "before-transition-table"
  | .noCursor => "null-refcursor-fetch"
  | .wrongTarget => "disjoint-positioned-target"
  | .noParameter => "null-positioned-parameter"
  | .missingTarget => "missing-positioned-relation"
  | .absentPortal _ => "absent-rebound-portal"

def Outcome.issue : Outcome → Option Diagnostic
  | .noRow => some ⟨"postgresql.22004","Empty FETCH would set a NOT NULL local to NULL"⟩
  | .queryNull => some ⟨"postgresql.22004","The empty query loop assigns NULL to a NOT NULL local"⟩
  | .noPublicFunction => some ⟨"postgresql.42883","No function in the explicitly named public schema accepts the trigger row"⟩
  | .noIteration | .queryEnd | .exit => some ⟨"postgresql.2F005","Control reaches the end of the scalar function without RETURN"⟩
  | .triggerEnd => some ⟨"postgresql.2F005","The supplied firing reaches the end of the trigger function without RETURN"⟩
  | .argument => some ⟨"postgresql.22P02","Cursor argument assignment fails integer input before opening the portal"⟩
  | .transition => some ⟨"postgresql.42P17","CREATE TRIGGER cannot request a transition relation for a BEFORE trigger"⟩
  | .noCursor => some ⟨"postgresql.22004","The refcursor is NULL at FETCH"⟩
  | .wrongTarget => some ⟨"postgresql.24000","CURRENT OF references a cursor over another base relation"⟩
  | .missingTarget => some ⟨"postgresql.42P01","The explicitly public mutation target must resolve before CURRENT OF can inspect its cursor argument"⟩
  | .noParameter => some ⟨"postgresql.42704","A NULL refcursor supplies no usable CURRENT OF parameter"⟩
  | .absentPortal _ => some ⟨"postgresql.34000","The rebound cursor name does not identify an open portal"⟩
  | .returned _ => none

def Outcome.conditions (result : Outcome) : List String :=
  ["Stock PostgreSQL 16.15 PL/pgSQL with built-in types, assignment I/O and operators, default settings, sufficient resources and privileges. No interfering hooks or concurrent changes."] ++
  match result with
  | .noPublicFunction => ["The supplied INSERT trigger fires on the ordinary table. routineRegistry includes every possible public candidate. The public schema is accessible and contains no same-named type or aggregate."]
  | .triggerEnd => ["The data trigger actually fires on the supplied ordinary table. CREATE FUNCTION and CREATE TRIGGER must have succeeded."]
  | .transition => ["CREATE TRIGGER on the supplied ordinary table with a fresh trigger name and the installed trigger function. This failure precedes any firing."]
  | .missingTarget => ["The empty table catalog is complete for the accessible public schema. There are no views, foreign tables or other objects with the target name."]
  | .wrongTarget | .noParameter =>
    ["Ordinary writable tables without inheritance, partitions, rules, generated columns, triggers or row security. Different names denote different base relations. CURRENT OF uses the simple base scan under stock planning."]
  | .absentPortal _ =>
    ["plpgsqlOpenPortals lists all portal names at entry. No changes except the fresh unnamed portal opened by this block."]
  | .noCursor => ["This is the first FETCH in an inline block with a NULL cursor variable."]
  | _ => ["First call of the selected zero-input function after successful installation. The supplied ordinary table descriptors are complete. No assumption about table contents."]

def Outcome.fields (o : Outcome) : List (String × Lean.Json) :=
  let stage := match o with
    | .triggerEnd | .noPublicFunction => "trigger-firing"
    | .transition => "trigger-registration"
    | .noCursor | .wrongTarget | .noParameter | .missingTarget | .absentPortal _ => "inline-execution"
    | _ => "function-invocation"
  [("controlStage",Lean.toJson stage),("controlRule",Lean.toJson o.rule)] ++
  match o with
  | .triggerEnd | .noPublicFunction => [("triggerInvocationChecked",Lean.toJson true)]
  | .returned v => [("returnedInteger",Lean.toJson v)]
  | .absentPortal n => [("absentPortal",Lean.toJson n)]
  | _ => []

private def plain (name : Name) : Bool :=
  localNameValid name && !["found","sqlstate","sqlerrm"].contains name &&
    name.toList.all (fun c => c.isAlphanum || c == '_') && !name.toList.head?.any Char.isDigit

/-! Block scopes. As in plpgsql_ns_lookup, a qualified reference searches
a matching label *and* name at each level. An inner block that repeats a
label shadows only the variables that it actually declares. -/
structure Frame where
  label : Name
  cells : List (Name × Nat) := []

abbrev Stack := List Frame

def lookup (qualifier : Option Name) (name : Name) : Stack → Option Nat
  | [] => none
  | frame :: rest =>
    if qualifier.all (· == frame.label) then
      (frame.cells.lookup name).orElse fun _ => lookup qualifier name rest
    else lookup qualifier name rest

theorem repeatedLabel (label name : Name) (cells : List (Name × Nat)) (outer : Stack)
    (missing : cells.lookup name = none) :
    lookup (some label) name (⟨label,cells⟩ :: outer) = lookup (some label) name outer := by
  simp [lookup,missing]

private def bounded (v : Nat) : Option Nat := if v ≤ 2147483647 then some v else none

private def integer (env : Stack) : Advanced.Expr → Option Nat
  | .literal (.int n) => bounded n
  | .column q n none => lookup q n env
  | .binary .add a b => do bounded ((← integer env a) + (← integer env b))
  | _ => none

private def frame? (outer : Stack) (frame : Frame) : List PLDeclaration → Option Frame
  | [] => some frame
  | .scalar ⟨n,⟨.int,[]⟩,false,_,some expr⟩ :: ds => do
    guard (plain n && (frame.cells.lookup n).isNone)
    let value ← integer (frame :: outer) expr
    frame? outer {frame with cells := (n,value) :: frame.cells} ds
  | _ => none

private def write (label name : Name) (v : Nat) : Stack → Option Stack
  | [] => none
  | f :: fs => do
    if f.label == label && (f.cells.lookup name).isSome then
      return {f with cells := (name,v) :: f.cells.filter (·.1 != name)} :: fs
    return f :: (← write label name v fs)

inductive Signal where
  | normal | leave (label : Name) | returned (value : Nat)
  deriving BEq, DecidableEq

/-- A transfer does not resume the skipped continuation. The label is
consumed exactly at its target. Unresolved, unbounded and non-integer
expressions give no evidence. -/
def run : Nat → Stack → PLProgram → Option (Stack × Signal)
  | 0,_,_ => none
  | _+1,env,.done => some (env,.normal)
  | _+1,env,.returnValue e .done => do return (env,.returned (← integer env e))
  | _+1,env,.transfer false (some name) none .done => do
    guard (env.any (·.label == name))
    return (env,.leave name)
  | k+1,env,.assignField l n expr next => do
    run k (← write l n (← integer env expr) env) next
  | k+1,env,.namedBlock label ds body next => do
    guard (plain label)
    let frame ← frame? env ⟨label,[]⟩ ds
    let (_ :: outer,signal) ← run k (frame :: env) body | none
    if signal == .normal || signal == .leave label then run k outer next
    else return (outer,signal)
  | _,_,_ => none

/-! Cursor declarations. All non-cursor locals must initialize normally,
in declaration order, before a first cursor operation can be observed. -/
structure Bound where
  name : Name
  scroll : Option Bool
  query : Advanced.Query
  formals : Locals
  locals : LocalValue.State

private def bound? (ds : List PLDeclaration) : Option Bound := do
  let [.cursor n s q args] := ds.filter (fun d => !(d matches .scalar _)) | none
  let st ← LocalValue.initialize? [] (ds.filter (fun d => d matches .scalar _))
  guard (plain n && (st.val.lookup n).isNone)
  let formals ← cursorFormals? args
  guard (args.all (fun (name,t) => plain name && name != n && t == ⟨.int,[]⟩))
  return ⟨n,s,q,formals,st.val⟩

private def table? (catalog : Catalog) (ns : Option Name) (n : Name) : Option CatalogTable := do
  let [t] := catalog.filter (·.matchesReference n ns) | none
  guard (t.schema.all (· == "public") && plain t.name && !t.columns.isEmpty &&
    (t.columns.map Column.name).Nodup && t.columns.all (fun col => plain col.name && col.type == ⟨.int,[]⟩))
  return t

/-- A simple SELECT of an unambiguous field, without grouping, CTEs,
or an outer row generator. No data can survive the closed predicate. -/
private def emptyQuery? (catalog : Catalog) (locals : LocalValue.State) (q : Advanced.Query) : Option Name := do
  let ⟨.select ⟨[.expression (.column none field none) none],some (.table table none [] schema),
      some pred,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let t ← table? catalog schema table
  guard (field != "found" && (locals.lookup field).isNone &&
    t.columns.any (·.name == field) && LocalValue.excludesRow [] pred)
  return field

private def emptyScan? (catalog : Catalog) (c : Bound) : Option Name := do
  let field ← emptyQuery? catalog c.locals c.query
  guard (c.formals.isEmpty && c.name != field)
  return field

private def fetchTarget (env : LocalValue.State) (n : Name) (required : Bool) : Bool :=
  (env.lookup n).any fun cell => !cell.constant && cell.required == required

private def badArgument (c : Bound) (args : List CallArgument) : Bool := Id.run do
  let some slots := cursorActuals? c.formals args | return false
  let mut refused := false
  for (e,formal) in slots do
    unless formal.type.base == .int32 do return false
    match e with
    | .literal (.int v) => unless v ≤ 2147483647 do return false
    | .literal (.text raw) =>
      unless LiteralInput.classify .int32 raw == .refused "22P02" do return false
      refused := true
    | _ => return false
  return refused

/-- A first OPEN binds and assigns *all* actual arguments before preparing
the bound SQL. This derivation does not claim the cursor query is valid. -/
inductive CursorAction (catalog : Catalog) (c : Bound) : PLProgram → Outcome → Prop where
  | fetch (empty : (emptyScan? catalog c).isSome = true) (target : fetchTarget c.locals n true = true)
      (opened : observePortal .unassigned .openCursor scroll (fun _ => 0) 0 =
        .complete ⟨.live .before, none, .unchanged⟩)
      (noRow : observePortal (.live .before) (.fetch .next [n]) scroll (fun _ => 0) 0 =
        .complete ⟨.live .unknown,some false,.nulls [n]⟩) :
      CursorAction catalog c (.cursorAction c.name .openCursor
        (.cursorAction c.name (.fetch .next [n]) (.returnValue (.column none n none) .done))) .noRow
  | exhausted (empty : emptyScan? catalog c = some field) (name : plain record = true)
      (finished : finishCursorLoop .unassigned false = .complete ⟨.unassigned,some false,.unchanged⟩) :
      CursorAction catalog c (.forCursor none record c.name
        (.returnValue (.column (some record) field none) .done) .done []) .noIteration
  | actuals (bad : badArgument c args = true) (target : fetchTarget c.locals n false = true) :
      CursorAction catalog c (.cursorAction c.name (.openWith args)
        (.cursorAction c.name (.fetch .next [n]) (.returnValue (.column none n none) .done))) .argument

private def cursor? (cat : Catalog) (c : Bound) :
    (p : PLProgram) → Option {o // CursorAction cat c p o}
  | .cursorAction name action (.cursorAction which (.fetch .next [n])
      (.returnValue (.column none result none) .done)) => do
    if same : name = c.name ∧ which = c.name ∧ result = n then
      match openEq : action with
      | .openCursor =>
        if ok : (emptyScan? cat c).isSome = true ∧ fetchTarget c.locals n true = true then
          return ⟨.noRow,by
            rw [openEq,same.1,same.2.1,same.2.2]
            exact .fetch (scroll := c.scroll.getD false) ok.1 ok.2 rfl (by cases c.scroll.getD false <;> rfl)⟩
        else none
      | .openWith args =>
        if ok : badArgument c args = true ∧ fetchTarget c.locals n false = true then
          return ⟨.argument,by
            rw [openEq,same.1,same.2.1,same.2.2]
            exact .actuals ok.1 ok.2⟩
        else none
      | _ => none
    else none
  | .forCursor none recName name (.returnValue (.column (some r) field none) .done) .done [] => do
    if h : name = c.name ∧ r = recName ∧ emptyScan? cat c = some field ∧ plain recName = true then
      return ⟨.noIteration,by
        rw [h.1,h.2.1]
        exact .exhausted h.2.2.1 h.2.2.2 rfl⟩
    else none
  | _ => none

/-- exec_for_query clears a simple loop target on an empty stream before
consulting the loop body. A NOT NULL failure thus precedes fallthrough. -/
inductive QueryLoop (cat : Catalog) (env : LocalValue.State) : PLProgram → Outcome → Prop where
  | empty (scan : (emptyQuery? cat env q).isSome = true) (required : fetchTarget env name true = true) :
      QueryLoop cat env (.forQuery none [name] q (.skip .done)
        (.returnValue (.column none name none) .done)) .queryNull
  | fall (scan : (emptyQuery? cat env q).isSome = true) (nullable : fetchTarget env name false = true) :
      QueryLoop cat env (.forQuery none [name] q (.returnValue (.column none name none) .done) .done) .queryEnd

private def queryLoop? (cat : Catalog) (env : LocalValue.State) :
    (p : PLProgram) → Option {o // QueryLoop cat env p o}
  | .forQuery none [n] q (.skip .done) (.returnValue (.column none result none) .done) =>
    if h : result = n ∧ (emptyQuery? cat env q).isSome = true ∧ fetchTarget env n true = true then
      some ⟨.queryNull,by rw [h.1]; exact .empty h.2.1 h.2.2⟩
    else none
  | .forQuery none [n] q (.returnValue (.column none result none) .done) .done =>
    if h : result = n ∧ (emptyQuery? cat env q).isSome = true ∧ fetchTarget env n false = true then
      some ⟨.queryEnd,by rw [h.1]; exact .fall h.2.1 h.2.2⟩
    else none
  | _ => none

abbrev Site := RoutineContract.TriggerSite

private def missingPublic (schema : String) (cat : Catalog) (name : Name) : Bool := Id.run do
  let .ok (some registry) := CallContract.decodeRegistry schema | return false
  return registry.searchPath == ["public"] && ["to_json","to_jsonb","row_to_json"].contains name &&
    !registry.definitions.any (·.name == name) && !cat.any (·.name == name)

/-- A requested transition table fails at CREATE TRIGGER even if a
registration without REFERENCING would supply a valid firing descriptor.
Require a single legal event/image pair, distinct relation name, and the
otherwise valid ordinary-table context. -/
private def beforeTransition (cat : Catalog) (r : Routine) (s : Site) : Bool :=
  let plainSite := {s with oldTable := none, newTable := none}
  s.timing == "before" && !s.valid && !(s.oldTable.isSome && s.newTable.isSome) &&
    (s.oldTable.isSome || s.newTable.isSome) &&
    ({s with timing := "after"} : Site).valid &&
    (s.oldTable.toList ++ s.newTable.toList).all (fun n => plain n && n != s.table) &&
    (RoutineContract.triggerContext? r cat plainSite).isSome

private def closedHeader (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.properties.isEmpty &&
    r.defaults.isEmpty && r.schema.all (· == "public") && r.result matches .scalar _

private def regularTrigger (r : Routine) : Bool :=
  RoutineContract.triggerKind? r == some .data

private def noCommands : PLProgram → Bool
  | .done | .skip .done => true
  | _ => false

inductive Call (cat : Catalog) (r : Routine) (source : String) :
    Option Site → PLProgram → Outcome → Prop where
  | cursor (returns : (r.result == .scalar ⟨.int,[]⟩) = true) (bound : bound? ds = some c)
      (action : CursorAction cat c p o) : Call cat r source none (.declared ds p .done) o
  | query (returns : (r.result == .scalar ⟨.int,[]⟩) = true) (locals : LocalValue.Initialized [] ds env)
      (action : QueryLoop cat env p o) : Call cat r source none (.declared ds p .done) o
  | missing (entry : (RoutineContract.triggerContext? r cat site).isSome = true)
      (firing : site.operation = "insert" ∧ site.rowLevel = true)
      (absent : missingPublic source cat name = true) :
      Call cat r source (some site) (.raiseMessage .notice "%" [.call ["public",name] [.column none "new" none]]
        (.returnValue (.column none "new" none) .done)) .noPublicFunction
  | leaves (returns : (r.result == .scalar ⟨.int,[]⟩) = true) (exec : run 128 [] p = some ([],.normal)) :
      Call cat r source none p .exit
  | returns (returns : (r.result == .scalar ⟨.int,[]⟩) = true) (exec : run 128 [] p = some ([],.returned v)) :
      Call cat r source none p (.returned v)
  | fired (data : regularTrigger r = true)
      (entry : (RoutineContract.triggerContext? r cat site).isSome = true)
      (endReached : noCommands p = true) : Call cat r source (some site) p .triggerEnd
  | refused (data : regularTrigger r = true) (invalid : beforeTransition cat r site = true) :
      Call cat r source (some site) (.returnValue .null .done) .transition

private def call? (cat : Catalog) (r : Routine) (source : String) :
    (site : Option Site) → (p : PLProgram) → Option { o // Call cat r source site p o }
  | none,.declared ds p .done => do
    if ret : (r.result == .scalar ⟨.int,[]⟩) = true then
      match h : bound? ds with
      | some c =>
        let a ← cursor? cat c p
        return ⟨a.val,.cursor ret h a.property⟩
      | none =>
        let st ← LocalValue.initialize? [] ds
        let q ← queryLoop? cat st.val p
        return ⟨q.val,.query ret st.property q.property⟩
    else none
  | none,.namedBlock label ds body next => do
    let p := PLProgram.namedBlock label ds body next
    if ret : (r.result == .scalar ⟨.int,[]⟩) = true then
      match h : run 128 [] p with
      | some ([],.normal) => return ⟨.exit,.leaves ret h⟩
      | some ([],.returned v) => return ⟨.returned v,.returns ret h⟩
      | _ => none
    else none
  | some s,.raiseMessage .notice "%" [.call ["public",name] [.column none "new" none]]
      (.returnValue (.column none "new" none) .done) =>
    if ok : (RoutineContract.triggerContext? r cat s).isSome = true ∧
        (s.operation = "insert" ∧ s.rowLevel = true) ∧ missingPublic source cat name = true then
      some ⟨.noPublicFunction,.missing ok.1 ok.2.1 ok.2.2⟩
    else none
  | some s,.returnValue .null .done =>
    if ok : regularTrigger r = true ∧ beforeTransition cat r s = true then
      some ⟨.transition,.refused ok.1 ok.2⟩
    else none
  | some s,p =>
    if ok : regularTrigger r = true ∧ (RoutineContract.triggerContext? r cat s).isSome = true ∧
        noCommands p = true then
      some ⟨.triggerEnd,.fired ok.1 ok.2.1 ok.2.2⟩
    else none
  | _,_ => none

private def simpleInput (source : String) (site : Option Site) : Bool := Id.run do
  if site.isNone then return LocalValue.tablesOnly source
  let .ok doc := Lean.Json.parse source | return false
  let .ok tables := doc.getObjVal? "tables" | return false
  let .ok trigger := doc.getObjVal? "triggerInvocation" | return false
  let extra := (doc.getObjVal? "routineRegistry").toOption.toList.map fun j => ("routineRegistry",j)
  return tables.getArr?.isOk && doc == Lean.Json.mkObj ([("tables",tables),("triggerInvocation",trigger)] ++ extra) &&
    (RoutineContract.decodeTriggerSite source).toOption == some site

structure Certificate (cat : Catalog) (r : Routine) (site : Option Site) (schema : String) where
  header : closedHeader r = true
  input : simpleInput schema site = true
  block : PLProgram
  body : r.body = .plpgsql block
  result : Outcome
  proof : Call cat r schema site block result

def check? (cat : Catalog) (r : Routine) (site : Option Site) (schema : String) :
    Option (Certificate cat r site schema) := do
  if ok : closedHeader r = true ∧ simpleInput schema site = true then
    match lang : r.body with
    | .plpgsql p =>
      let call ← call? cat r schema site p
      return ⟨ok.1,ok.2,p,lang,call.val,call.property⟩
    | _ => none
  else none

/-- Reuse only fixed zero-input entry proofs in caller-supplied schemas.
A witness on a particular array, bound or branch must never be generalized
to an arbitrary argument, nor may a missing name in a fresh catalog be
assumed absent from a supplied catalog. -/
def closedFlow? (r : Routine) (schema reason : String) : Option (EntryFlow.Judgment r) := do
  guard (r.arguments.isEmpty && RoutineContract.headerSupported r &&
    ["routine_plpgsql_fallthrough","plpgsql_assignment_cast","plpgsql_block_exit"].contains reason)
  let doc ← (Lean.Json.parse schema).toOption
  let tables ← (doc.getObjVal? "tables").toOption
  let extra := (doc.getObjVal? "routineRegistry").toOption.toList.map fun j => ("routineRegistry",j)
  guard (tables.getArr?.isOk && doc == Lean.Json.mkObj ([("tables",tables)] ++ extra))
  let j ← EntryFlow.derive? r reason
  match j.witness with
  | .fall f =>
    guard (f.route matches .anonymous | .escape)
    return j
  | .boolean .. | .exit .. => return j
  | _ => none

/-! Local refcursor state for inline statements. The first FETCH checks
for a NULL name before descriptor resolution. CURRENT OF uses a different
SPI parameter lookup. A successful fetch from a disjoint source cannot
make that portal eligible, regardless of FETCH's FOUND flag. -/
private def refLocals (ds : List PLDeclaration) : Option (Name × LocalValue.State) := do
  let .scalar ⟨n,⟨.named schema "refcursor",[]⟩,false,false,none⟩ :: rest := ds | none
  guard (plain n && schema.all (· == "pg_catalog"))
  let env ← LocalValue.initialize? [] rest
  guard (env.val.lookup n).isNone
  return (n,env.val)

/-- Relation lookup is part of planning. In an empty schema it precedes
the SPI cursor parameter lookup, including for a NULL refcursor. -/
private def missingWrite (cat : Catalog) (cmd : PLPositionedWrite) : Bool :=
  cat.isEmpty && (writeOrigin? {catalog := cat} cmd).isNone &&
    match cmd with
    | .delete (some "public") table none => plain table
    | .update (some "public") table none [⟨field,.literal (.int n)⟩] =>
      plain table && plain field && n ≤ 2147483647
    | _ => false

private def write? (cat : Catalog) (cmd : PLPositionedWrite) : Option RelationIdentity := do
  let target ← writeOrigin? {catalog := cat} cmd
  let table ← table? cat target.schema target.name
  guard (table.identity == target)
  match cmd with
  | .delete _ _ none => pure ()
  | .update _ _ none [⟨field,.literal (.int n)⟩] =>
    guard (n ≤ 2147483647 && table.columns.any (·.name == field))
  | _ => none
  return target

private def disjointScan (cat : Catalog) (env : LocalValue.State) (q : Advanced.Query)
    (dest : List Name) (cmd : PLPositionedWrite) : Bool := Id.run do
  let .select ⟨[.all none none],some (.table source none [] schema),none,[],none,false,[]⟩ := q.body
    | return false
  let some scan := cursorOrigin? {catalog := cat} q | return false
  let some target := write? cat cmd | return false
  let some t := table? cat schema source | return false
  return scan == t.identity && scan.name != target.name && dest.length == t.columns.length &&
    dest.Nodup && dest.all (fun n => fetchTarget env n false)

def afterFetch (found : Bool) : PortalState :=
  .live (if found then .onRow else .after)

theorem disjointFailure (found writable : Bool) :
    observePositioned (afterFetch found) false writable = .sqlstate "24000" := by
  cases found <;> rfl

/-- A literal rebinding is unresolved by default. A caller can supply the
complete entry set of portal names. An ordinary identifier cannot coincide
with PostgreSQL's generated <unnamed portal ...> name. -/
private def absent (schema : String) (name : String) : Bool := Id.run do
  let .ok doc := Lean.Json.parse schema | return false
  let .ok tables := doc.getObjVal? "tables" | return false
  let .ok names := doc.getObjValAs? (List String) "plpgsqlOpenPortals" | return false
  return tables.getArr?.isOk && plain name && !(names.contains name) && names.all plain &&
    names.Nodup && doc == Lean.Json.mkObj [("tables",tables),("plpgsqlOpenPortals",Lean.toJson names)]

inductive Inline (cat : Catalog) (schema : String) (c : Name) (env : LocalValue.State) :
    PLProgram → Outcome → Prop where
  | unassigned (input : LocalValue.tablesOnly schema = true) (target : fetchTarget env n false = true)
      (failure : observePortal .unassigned (.fetch .next [n]) false (fun _ => 0) 0 = .sqlstate "22004") :
      Inline cat schema c env (.cursorAction c (.fetch .next [n]) .done) .noCursor
  | missing (input : LocalValue.tablesOnly schema = true) (absent : missingWrite cat cmd = true) :
      Inline cat schema c env (.positioned cmd c .done) .missingTarget
  | positioned (input : LocalValue.tablesOnly schema = true) (target : (write? cat cmd).isSome = true)
      (failure : observePositioned .unassigned false false = .sqlstate "42704") :
      Inline cat schema c env (.positioned cmd c .done) .noParameter
  | wrong (input : LocalValue.tablesOnly schema = true) (shape : disjointScan cat env q dest cmd = true)
      (opened : observeOpenFor .unassigned false = .complete ⟨.live .before,none,.unchanged⟩)
      (failure : ∀ found writable, observePositioned (afterFetch found) false writable = .sqlstate "24000") :
      Inline cat schema c env (.openQuery c scroll q (.cursorAction c (.fetch .next dest)
        (.positioned cmd c .done))) .wrongTarget
  | rebound (literal : v ≤ 2147483647) (fresh : absent schema name = true)
      (target : fetchTarget env n false = true)
      (failure : observePortal .closed (.fetch .next [n]) false (fun _ => 0) 0 = .sqlstate "34000") :
      Inline cat schema c env (.openQuery c none
        {body := .select {items := [.expression (.literal (.int v)) none]}}
        (.assign c (.literal (.text name)) (.cursorAction c (.fetch .next [n]) .done))) (.absentPortal name)

private def inline? (cat : Catalog) (schema : String) (c : Name) (env : LocalValue.State) :
    (p : PLProgram) → Option {o // Inline cat schema c env p o}
  | .cursorAction name (.fetch .next [n]) .done =>
    if h : name = c ∧ LocalValue.tablesOnly schema = true ∧ fetchTarget env n false = true then
      some ⟨.noCursor,by rw [h.1]; exact .unassigned h.2.1 h.2.2 rfl⟩
    else none
  | .positioned cmd name .done =>
    if h : name = c ∧ LocalValue.tablesOnly schema = true ∧ missingWrite cat cmd = true then
      some ⟨.missingTarget,by rw [h.1]; exact .missing h.2.1 h.2.2⟩
    else if h : name = c ∧ LocalValue.tablesOnly schema = true ∧ (write? cat cmd).isSome = true then
      some ⟨.noParameter,by rw [h.1]; exact .positioned h.2.1 h.2.2 rfl⟩
    else none
  | .openQuery a _ q (.cursorAction b (.fetch .next dest) (.positioned cmd d .done)) =>
    if h : a = c ∧ b = c ∧ d = c ∧ LocalValue.tablesOnly schema = true ∧ disjointScan cat env q dest cmd = true then
      some ⟨.wrongTarget,by
        rw [h.1,h.2.1,h.2.2.1]
        exact .wrong h.2.2.2.1 h.2.2.2.2 rfl disjointFailure⟩
    else none
  | .openQuery a none ⟨.select ⟨[.expression (.literal (.int v)) none],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ (.assign b (.literal (.text name)) (.cursorAction d (.fetch .next [n]) .done)) =>
    if h : a = c ∧ b = c ∧ d = c ∧ v ≤ 2147483647 ∧ absent schema name = true ∧ fetchTarget env n false = true then
      some ⟨.absentPortal name,by
        rw [h.1,h.2.1,h.2.2.1]
        exact .rebound h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rfl⟩
    else none
  | _ => none

inductive Started (cat : Catalog) (schema : String) : PLProgram → Outcome → Prop where
  | block (bindings : refLocals ds = some (c,env)) (action : Inline cat schema c env p o) :
      Started cat schema (.declared ds p .done) o

def checkInline? (cat : Catalog) (schema : String) :
    (p : PLProgram) → Option {o // Started cat schema p o}
  | .declared ds p .done => do
    match h : refLocals ds with
    | some (c,env) =>
      let action ← inline? cat schema c env p
      return ⟨action.val,.block h action.property⟩
    | _ => none
  | _ => none
end SQLean.PLpgSQL.ControlEntry
