import SQLean.PLpgSQL.DynamicInto

/-! RETURN QUERY EXECUTE inside an exception block. PostgreSQL delivers
each completed member of a SQL batch to a shared tuple store. Completing
the entire command updates ROW_COUNT and FOUND. A later failure preserves
prior tuples without performing that update. -/
namespace SQLean.PLpgSQL.DynamicRows

open Advanced SelectContract
open Lean (Json toJson)
open DynamicInto (Cell Selection E)

structure Buffer where
  cells : List Cell := []
  ordered : Bool := true
  deriving Repr, DecidableEq, Inhabited

def Buffer.append (a b : Buffer) : Buffer :=
  ⟨a.cells ++ b.cells, a.ordered && b.ordered⟩

theorem Buffer.append_count (a b : Buffer) :
    (a.append b).cells.length = a.cells.length + b.cells.length :=
  List.length_append

theorem Buffer.append_assoc (a b c : Buffer) :
    (a.append b).append c = a.append (b.append c) := by
  simp [append,List.append_assoc,Bool.and_assoc]

/-- When there is no ordering key the complete bag can still be delivered.
A strict subset of different, unordered values needs more information. -/
def receive? (s : Selection) : Option Buffer := do
  let cells := s.selected
  let ordered := s.ord.isSome || cells.isEmpty || s.cells.all (· == s.cells.head?.join)
  if ordered || cells.length == s.cells.length then some ⟨cells,ordered⟩ else none

theorem receive_count (ok : receive? s = some b) : b.cells.length = s.summary.count := by
  simp only [receive?] at ok
  split at ok <;> try contradiction
  cases Option.some.inj ok
  exact s.count

theorem receive_complete_bag (ok : receive? s = some b) (unordered : b.ordered = false) :
    b.cells.Perm s.cells := by
  simp only [receive?] at ok
  split at ok <;> try contradiction
  rename_i guarded
  cases Option.some.inj ok
  simp only at unordered ⊢
  have len : s.selected.length = s.cells.length := by
    simpa [unordered] using guarded
  rw [Selection.count,Selection.summary,DynamicInto.window_count] at len
  have h : s.cells.length ≤ s.limit := by omega
  have m := DynamicInto.ordered_perm s.ord s.cells
  have lm := m.length_eq
  by_cases zero : s.cells.length = 0
  · have empty := List.eq_nil_of_length_eq_zero zero
    simp [Selection.selected,empty,DynamicInto.ordered]
    cases s.ord <;> simp
  · have off : s.offset = 0 := by omega
    rw [Selection.selected,off,List.drop_zero,List.take_of_length_le (by omega)]
    exact m

private def literalItem : Advanced.SelectItem → Bool
  | .expression (.literal (.bool _)) _ | .expression (.literal (.text _)) _
  | .expression .null _ => true
  | .expression (.literal (.int n)) _ => n ≤ 2147483647
  | _ => false

/-- A receiver descriptor mismatch is detected at startup even for an
empty scan. Avoid inferring a type when parameters or operators may fail. -/
private def wrongShape (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  unless q == {body := .select {items := s.items,whereClause := s.whereClause}} &&
      s.items.all literalItem && s.whereClause.all (fun e => e matches .literal (.bool _)) do
    return false
  return !(s.items matches [.expression (.literal (.int _)) _])

def member? (values : List Cell) : WithBody → Option (Except String Buffer)
  | .query q => do
    if wrongShape q then return .error "42804"
    match ← DynamicInto.selection? values q with
    | .error f => return .error f.state
    | .ok s =>
      if !s.exactInt4 then return .error "42804"
      return .ok (← receive? s)
  | _ => none

/-- A receiver checks the descriptor even when no row is selected. -/
theorem wrong_descriptor (select : DynamicInto.selection? values q = some (.ok s))
    (shape : s.exactInt4 = false) :
    member? values (.query q) = some (.error "42804") := by
  simp [member?,select,shape]

theorem delivered_descriptor (select : DynamicInto.selection? values q = some (.ok s))
    (rows : member? values (.query q) = some (.ok b)) :
    s.exactInt4 = true ∧ receive? s = some b := by
  cases different : wrongShape q <;> cases exact : s.exactInt4 <;>
    simp [member?,select,different,exact,Option.bind_eq_some_iff] at rows ⊢
  exact rows

structure Delivery where
  buffer : Buffer
  error : Option String
  deriving DecidableEq, Repr

def Delivery.prepend (b : Buffer) (d : Delivery) : Delivery :=
  {d with buffer := b.append d.buffer}

/-- The rest of the batch is not evaluated once the receiver fails. -/
inductive Delivers (values : List Cell) : List WithBody → Delivery → Prop where
  | done : Delivers values [] ⟨{},none⟩
  | failed (bad : member? values q = some (.error code)) :
      Delivers values (q :: qs) ⟨{},some code⟩
  | next (ok : member? values q = some (.ok b)) (later : Delivers values qs d) :
      Delivers values (q :: qs) (d.prepend b)

def deliver? (values : List Cell) : List WithBody → Option Delivery
  | [] => some ⟨{},none⟩
  | q :: qs => do
    match ← member? values q with
    | .error code => return ⟨{},some code⟩
    | .ok b => return (← deliver? values qs).prepend b

theorem delivery_exact : deliver? vs qs = some d ↔ Delivers vs qs d := by
  constructor
  · induction qs generalizing d with
    | nil => intro h; cases Option.some.inj h; exact .done
    | cons q qs ih =>
      cases e : member? vs q with
      | none => simp [deliver?,e]
      | some answer =>
        cases answer with
        | error code =>
          intro h
          simp [deliver?,e] at h
          subst d
          exact .failed e
        | ok b =>
          intro h
          simp [deliver?,e,Option.bind_eq_some_iff] at h
          obtain ⟨_,later,rfl⟩ := h
          exact .next e (ih later)
  · intro h
    induction h with
    | done => rfl
    | failed bad => simp [deliver?,bad]
    | next ok _ ih => simp [deliver?,ok,ih]

theorem Delivers.unique (a : Delivers vs qs i) (b : Delivers vs qs j) : i = j :=
  Option.some.inj ((delivery_exact.mpr a).symm.trans (delivery_exact.mpr b))

theorem first_failure (h : Delivers vs qs ⟨b,some state⟩) (rest : List WithBody) :
    Delivers vs (qs ++ rest) ⟨b,some state⟩ := by
  generalize eq : Delivery.mk b (some state) = d at h
  have failure : d.error = some state := by rw [← eq]
  clear eq
  induction h with
  | done => contradiction
  | failed bad => exact .failed bad
  | next ok _ ih => exact .next ok (ih failure)

def parse? (env : CommandArguments.Env) (source : E) (emptyState := "42601") :
    Option (Except String PLCommand) := do
  if let some (.error problem) := CommandArguments.formatted env source then
    return .error (problem.issue.code.drop "postgresql.".length).toString
  let some text ← CommandArguments.evaluate env source | return .error "22004"
  guard (text.utf8ByteSize ≤ 4096 && !text.contains (Char.ofNat 0))
  if let some code := PostgresGrammar.routineBodyError? text then return .error code
  if emptyDynamicText text then return .error emptyState
  return .ok (← CommandBinding.template text)

def execute? (env : CommandArguments.Env) (command : PLCommand) (args : List E) :
    Option Delivery := do
  let values ← args.mapM (DynamicInto.argument? env)
  let parsed ← match command with
    | .runtime source => parse? env source
    | _ => some (.ok command)
  match parsed with
  | .error code => return ⟨{},some code⟩
  | .ok (.template q) => deliver? values [q]
  | .ok (.batch q mid last) => deliver? values (q :: (mid ++ [last]))
  | _ => none

structure State where
  env : CommandArguments.Env
  buffer : Buffer := {}
  rowCount : Nat := 0
  /-- A query FOR loop updates FOUND independently of ROW_COUNT. -/
  found : Bool := false

def State.receive (s : State) (d : Delivery) : State :=
  {s with buffer := s.buffer.append d.buffer,
          rowCount := if d.error.isSome then s.rowCount else d.buffer.cells.length,
          found := if d.error.isSome then s.found else d.buffer.cells.length != 0}

theorem command_complete (s : State) (b : Buffer) :
    (s.receive ⟨b,none⟩).rowCount = b.cells.length ∧
    (s.receive ⟨b,none⟩).found = (b.cells.length != 0) := ⟨rfl,rfl⟩

/-- The receiver writes tuples before the statement completes. Switching
to an exception handler keeps these rows and the old diagnostics. -/
theorem interrupted (s : State) (b : Buffer) (code : String) :
    (s.receive ⟨b,some code⟩).buffer.cells = s.buffer.cells ++ b.cells ∧
    (s.receive ⟨b,some code⟩).rowCount = s.rowCount ∧
    (s.receive ⟨b,some code⟩).found = s.found := ⟨rfl,rfl,rfl⟩

def write? (s : State) (name : Name) (value : CommandArguments.Datum) : Option State := do
  let [v] := s.env.filter (·.name == some name) | none
  guard (!v.formal && !v.constant)
  match v.value,value with
  | .integer _,.integer _ | .text _,.text _ => pure ()
  | _,_ => none
  return {s with env := s.env.map fun x => if x.name == some name then {x with value} else x}

private def test? (s : State) (caught : Option String) : E → Option Bool
  | .column none "found" none => some s.found
  | .unary .not (.column none "found" none) => some (!s.found)
  | .binary .eq (.column none name none) (.literal (.text text)) => do
    guard (text.length == 5)
    if name == "sqlstate" then return (← caught) == text
    let .text code ← CommandArguments.read s.env (.column none name none) | none
    return code == some text
  | .isNull e neg => do return (← DynamicInto.argument? s.env e).isNone != neg
  | .binary .eq e (.literal (.int n)) => do
    guard (n ≤ 2147483647)
    return (← DynamicInto.argument? s.env e) == some (Int.ofNat n)
  | _ => none

inductive Transfer where
  | proceed | returned | leave | again | failed (state : String)
  deriving DecidableEq, Repr

structure Step where
  state : State
  transfer : Transfer

def Step.problem (step : Step) : Option String :=
  match step.transfer with
  | .failed code => some code
  | _ => none

/-- A local integer assignment or RETURN NEXT may evaluate one strict
arithmetic operator over two bound int4 values. Reuse the same arithmetic
and fault judgments as dynamic SQL without exposing PL names to SQL. -/
def scalar? (env : CommandArguments.Env) (e : E) : Option (Except String Cell) := do
  if e == .null then return .ok none
  let .binary op a b := e | return .ok (← DynamicInto.argument? env e)
  guard (InvocationFlow.arithmeticOperator op)
  let args := DynamicInto.scope [← DynamicInto.argument? env a, ← DynamicInto.argument? env b]
  let expr := Advanced.Expr.binary op (.parameter (.numbered 1)) (.parameter (.numbered 2))
  if let some v := InvocationFlow.integer? args expr then return .ok v
  return .error (← InvocationFlow.integerFault? args expr).val.sqlstate

/-- A RETURN NEXT appends one tuple without updating FOUND or ROW_COUNT.
A command failure exits this sequence immediately. Only route? may enter
a matching arm, so an exception raised by the handler cannot be recaught
at the same level. -/
def actions? (inLoop : Bool) (caught : Option String) (s : State) : PLProgram → Option Step
  | .done => some ⟨s,.proceed⟩
  | .skip next => actions? inLoop caught s next
  | .returnVoid _ => some ⟨s,.returned⟩
  | .rethrow _ => do return ⟨s,.failed (← caught)⟩
  | .raiseMessage .exception msg [] _ => do
    guard (!msg.contains '%')
    return ⟨s,.failed "P0001"⟩
  | .returnNext e next => do
    match ← scalar? s.env e with
    | .error code => return ⟨s,.failed code⟩
    | .ok value => actions? inLoop caught {s with buffer := s.buffer.append ⟨[value],true⟩} next
  | .assign name e next => do
    match ← scalar? s.env e with
    | .error code => return ⟨s,.failed code⟩
    | .ok value =>
      let s' ← write? s name (.integer value)
      actions? inLoop caught s' next
  | .transfer again none condition next => do
    guard inLoop
    let take ← match condition with
      | none => some true
      | some e => test? s caught e
    if take then return ⟨s,if again then .again else .leave⟩
    actions? inLoop caught s next
  | .executeSQL command args .returnRows next => do
    let d ← execute? s.env command args
    let s' := s.receive d
    if let some code := d.error then return ⟨s',.failed code⟩
    actions? inLoop caught s' next
  | .diagnostics false [(name,.rowCount)] next => do
    guard (s.rowCount ≤ 2147483647)
    let s' ← write? s name (.integer (some (Int.ofNat s.rowCount)))
    actions? inLoop caught s' next
  | .diagnostics true [(name,.sqlstate)] next => do
    let s' ← write? s name (.text (some (← caught)))
    actions? inLoop caught s' next
  | .branch e yes no next => do
    let branch ← if ← test? s caught e then actions? inLoop caught s yes else actions? inLoop caught s no
    match branch.transfer with
    | .proceed => actions? inLoop caught branch.state next
    | _ => return branch
  | _ => none

def perform? := actions? false

theorem rethrow (s : State) (code : String) (next : PLProgram) :
    perform? (some code) s (.rethrow next) = some ⟨s,.failed code⟩ := by
  simp [perform?,actions?]

theorem interrupted_exit (h : execute? s.env cmd args = some ⟨b,some code⟩) :
    perform? caught s (.executeSQL cmd args .returnRows next) =
      some ⟨s.receive ⟨b,some code⟩,.failed code⟩ := by
  simp [perform?,actions?,h]

structure Frame where
  initial : State
  body : PLProgram
  handlers : PLHandlers

private def firstRuntime : PLProgram → Bool
  | .skip next | .returnNext _ next => firstRuntime next
  | .executeSQL (.runtime _) _ .returnRows _ => true
  | .executeSQL _ _ .returnRows next => firstRuntime next
  | _ => false

def bind? (r : Routine) (schema : String) : Option Frame := do
  guard (RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.result == .setOf ⟨.int,[]⟩ && !r.arguments.isEmpty &&
    r.arguments.all (fun a => a.type == ⟨.int,[]⟩ || a.type == ⟨.text,[]⟩))
  let .plpgsql (.handled ds body handlers .done) := r.body | none
  guard (knownHandlers handlers && ds.all fun
    | .scalar d => d.type == ⟨.int,[]⟩ || d.type == ⟨.text,[]⟩
    | _ => false)
  let arguments ← CommandArguments.arguments r.arguments schema
  let env ← ds.foldlM CommandArguments.localDecl arguments
  return ⟨{env},body,handlers⟩

def frame? (r : Routine) (schema : String) : Option Frame := do
  let f ← bind? r schema
  guard (firstRuntime f.body)
  return f

inductive Routes (arms : PLHandlers) (initial : Step) : Option Nat → Step → Prop where
  | normal (ok : initial.problem = none) : Routes arms initial none initial
  | caught (error : initial.problem = some code)
      (position : DynamicInto.select code arms = some (index,action))
      (chosen : Selects code arms action)
      (completed : perform? (some code) initial.state action = some result) :
      Routes arms initial (some index) result
  | unhandled (error : initial.problem = some code) (absent : DynamicInto.select code arms = none)
      (missing : ∀ action, ¬Selects code arms action) : Routes arms initial none initial

theorem Routes.unique (a : Routes hs raw i r) (b : Routes hs raw j t) :
    i = j ∧ r = t := by
  cases a <;> cases b <;> grind

structure Exit (arms : PLHandlers) (initial : Step) where
  index : Option Nat
  finalStep : Step
  proof : Routes arms initial index finalStep

def route? (arms : PLHandlers) (initial : Step) : Option (Exit arms initial) :=
  match err : initial.problem with
  | none => some ⟨_,_,.normal err⟩
  | some code =>
    match pos : DynamicInto.select code arms with
    | none => some ⟨_,_,.unhandled err pos (by
        intro p selected
        obtain ⟨_,ok⟩ := DynamicInto.select_complete selected
        simp [pos] at ok)⟩
    | some (_,action) =>
      match h : perform? (some code) initial.state action with
      | none => none
      | some _ => some ⟨_,_,.caught err pos (DynamicInto.select_sound pos) h⟩

structure Certificate (r : Routine) (schema : String) where
  frame : Frame
  bound : frame? r schema = some frame
  protectedStep : Step
  executed : perform? none frame.initial frame.body = some protectedStep
  exit : Exit frame.handlers protectedStep

theorem Certificate.unique (a b : Certificate r schema) :
    a.exit.index = b.exit.index ∧ a.exit.finalStep = b.exit.finalStep := by
  obtain ⟨f,h,x,e,p⟩ := a
  obtain ⟨g,k,y,l,q⟩ := b
  have fg := Option.some.inj (h.symm.trans k)
  subst g
  have xy := Option.some.inj (e.symm.trans l)
  subst y
  exact p.proof.unique q.proof

def certify? (r : Routine) (schema : String) : Option (Certificate r schema) := do
  let ⟨f,bound⟩ ← (frame? r schema).attach
  let ⟨step,run⟩ ← (perform? none f.initial f.body).attach
  return ⟨f,bound,step,run,← route? f.handlers step⟩

def rowReport (before : Step) (exit : Exit arms before) : Json :=
  let result := exit.finalStep
  let rows := result.state.buffer
  let output := match result.problem with
    | some code => [("sqlstate",toJson code)]
    | none => [("rows",toJson rows.cells),("orderKnown",toJson rows.ordered)]
  Json.mkObj ([("protectedState",toJson (before.problem.getD "00000")),
    ("buffered",toJson before.state.buffer.cells.length),("rowCount",toJson before.state.rowCount),
    ("found",toJson before.state.found),("handler",toJson exit.index)] ++ output)

def Certificate.report (c : Certificate r schema) : Json :=
  rowReport c.protectedStep c.exit

def Certificate.issue (c : Certificate r schema) : Option Diagnostic :=
  c.exit.finalStep.problem.map fun code =>
    ⟨"postgresql." ++ code,"An exception escaped the set-returning PL/pgSQL body"⟩

def conditions := DynamicInto.conditions ++ [
  "Each SQL result contains a single integer column unless its descriptor fails. When orderKnown is false the rows denote a bag with multiplicity."]

/-! The discard receiver in an installed SQLSTATE observer. An error at
the first dynamic command bypasses the whole ordinary continuation. The
selected handler can observe SQLSTATE without executing later commands
such as a catalog cleanup. A successful command needs a separate proof. -/
namespace Discard

structure Invocation where
  env : CommandArguments.Env
  source : E
  args : List E
  handlers : PLHandlers
  binding : String

def bind? (r : Routine) (schema : String) : Option Invocation := do
  guard (RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.result == .scalar ⟨.text,[]⟩ && !r.arguments.isEmpty &&
    r.arguments.all (fun a => a.type == ⟨.int,[]⟩ || a.type == ⟨.text,[]⟩))
  let .plpgsql (.handled ds (.executeSQL (.runtime q) args .discard _) handlers .done) := r.body | none
  guard (knownHandlers handlers && ds.all fun
    | .scalar d => d.type == ⟨.int,[]⟩ || d.type == ⟨.text,[]⟩
    | _ => false)
  let doc ← (Json.parse schema).toOption
  let (binding,inputs) ← match (doc.getObjVal? "plpgsqlCommandText").toOption with
    | none => pure ("invocation",schema)
    | some (.str text) => do
      let fields ← doc.getObj?.toOption
      guard (fields.toList.all fun (k,_) =>
        ["tables","plpgsqlCommandText","routineInvocationNulls"].contains k)
      let env := (fields.erase "plpgsqlCommandText").insert "routineInvocationArguments" (toJson [text])
      pure ("argument",(Json.obj env).compress)
    | _ => none
  let arguments ← CommandArguments.arguments r.arguments inputs
  let env ← ds.foldlM CommandArguments.localDecl arguments
  return ⟨env,q,args,handlers,binding⟩

/-- Discarding rows has no result-type restriction or STRICT row count.
In particular, an empty SQL string is not a receiver error here. -/
def error? (inv : Invocation) : Option String := do
  if let some (.error problem) := CommandArguments.formatted inv.env inv.source then
    return (problem.issue.code.drop "postgresql.".length).toString
  let some command ← CommandArguments.evaluate inv.env inv.source | return "22004"
  guard (!emptyDynamicText command)
  let params ← inv.args.mapM (DynamicInto.argument? inv.env)
  let .failed issue ← DynamicInto.execute? params command | none
  return issue.state

def result? (code : String) : PLProgram → Option (Except String String)
  | .returnValue (.column none "sqlstate" none) _ => some (.ok code)
  | .returnValue (.literal (.text s)) _ => some (.ok s)
  | .rethrow _ => some (.error code)
  | .raiseMessage .exception text [] _ => do
    guard (!text.contains '%')
    return .error "P0001"
  | .skip next => result? code next
  | _ => none

structure Certificate (r : Routine) (schema : String) where
  invocation : Invocation
  bound : bind? r schema = some invocation
  code : String
  failed : error? invocation = some code
  index : Nat
  action : PLProgram
  position : DynamicInto.select code invocation.handlers = some (index,action)
  chosen : Selects code invocation.handlers action
  outcome : Except String String
  reached : result? code action = some outcome

theorem Certificate.sqlstate (c : Certificate r schema)
    (action : c.action = .returnValue (.column none "sqlstate" none) next) :
    c.outcome = .ok c.code := by
  have h := c.reached
  rw [action] at h
  exact (Option.some.inj h).symm

theorem Certificate.unique (a b : Certificate r schema) :
    a.code = b.code ∧ a.index = b.index ∧ a.outcome = b.outcome := by
  have same := Option.some.inj (a.bound.symm.trans b.bound)
  have e := a.failed
  rw [same] at e
  have code := Option.some.inj (e.symm.trans b.failed)
  have p := a.position
  rw [same,code,b.position] at p
  obtain ⟨index,act⟩ := Prod.mk.inj (Option.some.inj p)
  have result := a.reached
  rw [code,← act,b.reached] at result
  exact ⟨code,index.symm,(Option.some.inj result).symm⟩

def certify? (r : Routine) (schema : String) : Option (Certificate r schema) := do
  let ⟨inv,bound⟩ ← (bind? r schema).attach
  let ⟨code,failed⟩ ← (error? inv).attach
  let ⟨(i,act),pos⟩ ← (DynamicInto.select code inv.handlers).attach
  let ⟨out,done⟩ ← (result? code act).attach
  return ⟨inv,bound,code,failed,i,act,pos,DynamicInto.select_sound pos,out,done⟩

def Certificate.issue (c : Certificate r schema) : Option Diagnostic :=
  match c.outcome with
  | .ok _ => none
  | .error code => some ⟨"postgresql." ++ code,"The selected exception arm raises an uncaught error"⟩

def Certificate.report (c : Certificate r schema) : Json :=
  let output := match c.outcome with
    | .ok result => ("returnedText",toJson result)
    | .error code => ("sqlstate",toJson code)
  Json.mkObj [("commandState",toJson c.code),("handler",toJson c.index),output]

end Discard

end SQLean.PLpgSQL.DynamicRows
