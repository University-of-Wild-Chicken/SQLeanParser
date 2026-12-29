import SQLean.PLpgSQL.DynamicRows

/-! First-error analysis for protected dynamic statements. Unknown literals
go through input conversion during parse analysis, even when a WHERE clause
would suppress the row. A cursor checks the entire batch before opening it.
Ordinary EXECUTE instead plans and runs each analyzed statement in turn. -/
namespace SQLean.PLpgSQL.DynamicAnalysis

open Advanced SelectContract
open Lean (Json toJson)

inductive Timing where
  | ready
  | analysis (state : String)
  | execution (state : String)
  deriving Repr, DecidableEq

/-- A failed input conversion or binding in a later target precedes any
pending arithmetic error. Do not guess between competing arithmetic errors. -/
def combine : Timing → Timing → Option Timing
  | .analysis state, _ | _, .analysis state => some (.analysis state)
  | .ready, t | t, .ready => some t
  | .execution _, .execution _ => none

theorem before_planning (a b : String) :
    combine (.execution a) (.analysis b) = some (.analysis b) := rfl

theorem first_analysis (a : String) (t : Timing) :
    combine (.analysis a) t = some (.analysis a) := by cases t <;> rfl

private def input? (raw : String) (ty : DataType) : Option Timing := do
  guard ty.modifiers.isEmpty
  let t ← concreteType ty
  guard ([.int32,.int64,.smallInt,.bool,.uuid,.json,.jsonb,.text].contains t)
  match LiteralInput.classify t raw with
  | .accepted => return .ready
  | .refused code => return .analysis code
  | .outside => none

def item? : Advanced.Expr → Option Timing
  | .cast (.literal (.text s)) t => input? s t
  | .literal (.bool _) | .literal (.text _) | .null => some .ready
  | .column none n none => do
    guard (RuntimeSQL.simpleIdentifier n && !InitialCatalog.quoteKeywords.contains n)
    return .analysis "42703"
  | e => do
    let q : Advanced.Query := {body := .select {items := [.expression e none]}}
    match ← DynamicInto.selection? [] q with
    | .error ⟨.parameter,state⟩ => return .analysis state
    | .error ⟨.planning,state⟩ | .error ⟨.evaluation,state⟩ => return .execution state
    | .ok _ => return .ready
    | _ => none

private def predicate? : Option Advanced.Expr → Option Timing
  | none | some (.literal (.bool _)) => some .ready
  | some (.cast (.literal (.text s)) ty) => do
    guard (concreteType ty == some .bool)
    input? s ty
  | _ => none

def targets? (predicate : Option Advanced.Expr) : List Advanced.SelectItem → Option Timing
  | [] => predicate? predicate
  | .expression e _ :: rest => do
    match ← item? e with
    | .analysis code => return .analysis code
    | timing => combine timing (← targets? predicate rest)
  | _ => none

theorem rejected_target (bad : item? e = some (.analysis code)) :
    targets? p (.expression e a :: xs) = some (.analysis code) := by
  simp [targets?,bad]

theorem later_rejection (pending : item? e = some (.execution state))
    (bad : targets? p xs = some (.analysis code)) :
    targets? p (.expression e a :: xs) = some (.analysis code) := by
  simp [targets?,pending,bad,combine]

def member? : WithBody → Option Timing
  | .query q => do
    match q.body with
    | .select s =>
      guard (q == {body := .select {items := s.items,whereClause := s.whereClause}})
      targets? s.whereClause s.items
    | .values _ =>
      match ← DynamicInto.selection? [] q with
      | .error ⟨.parameter,code⟩ => return .analysis code
      | .ok _ => return .ready
      | _ => none
    | _ => none
  | _ => none

/-- True for multi-statement cursor opens only. No member of such a
batch is planned. A single cursor query can still fail when planned. -/
def fault (multipleCursor : Bool) : Timing → Option String
  | .analysis code => some code
  | .execution code => if multipleCursor then none else some code
  | .ready => none

inductive Fails (multipleCursor : Bool) : List WithBody → String → Prop where
  | singleRequired (multi : multipleCursor = true) : Fails multipleCursor [] "42P11"
  | failed (known : member? q = some t) (err : fault multipleCursor t = some state) :
      Fails multipleCursor (q :: qs) state
  | next (known : member? q = some t) (ok : fault multipleCursor t = none)
      (tail : Fails multipleCursor qs state) : Fails multipleCursor (q :: qs) state

def failure? (multipleCursor : Bool) : List WithBody → Option String
  | [] => if multipleCursor then some "42P11" else none
  | q :: qs => do
    if let some code := fault multipleCursor (← member? q) then return code
    failure? multipleCursor qs

theorem failure_exact : failure? mode qs = some state ↔ Fails mode qs state := by
  constructor
  · induction qs with
    | nil =>
      cases mode <;> simp [failure?]
      rintro rfl
      exact .singleRequired rfl
    | cons q qs ih =>
      cases k : member? q with
      | none => simp [failure?,k]
      | some t =>
        cases f : fault mode t with
        | some code =>
          intro h
          simp [failure?,k,f] at h
          subst state
          exact .failed k f
        | none =>
          intro h
          simp [failure?,k,f] at h
          exact .next k f (ih h)
  · intro h
    induction h with
    | singleRequired multi => simp [failure?,multi]
    | failed k f => simp [failure?,k,f]
    | next k f _ ih => simp [failure?,k,f,ih]

theorem Fails.unique (a : Fails mode qs first) (b : Fails mode qs second) : first = second :=
  Option.some.inj ((failure_exact.mpr a).symm.trans (failure_exact.mpr b))

theorem cursor_order (pending : member? q = some (.execution state)) :
    failure? true (q :: qs) = failure? true qs ∧
    failure? false (q :: qs) = some state := by
  simp [failure?,pending,fault]

inductive Source where
  | discard (handlers : PLHandlers) (json : Bool)
  | capture

def source? (r : Routine) : Option Source := do
  guard (RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    !r.replace && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  if (CommandBinding.captureFrame r).isSome then return .capture
  let .plpgsql (.handled ds (.executeSQL (.runtime e) [] .discard _) handlers .done) := r.body | none
  guard (CommandBinding.parameter r e && knownHandlers handlers)
  guard (r.arguments.all fun a => a.name.all fun n => !["sqlstate","sqlerrm"].contains n)
  -- Uninitialized stock scalars do not evaluate SQL before entry. No
  -- declaration can shadow the command argument or exception variables.
  let locals ← ds.mapM fun d => do
    let .scalar ⟨n,t,false,false,none⟩ := d | none
    guard ([⟨.int,[]⟩,⟨.text,[]⟩,⟨.jsonb,[]⟩].contains t && RuntimeSQL.simpleIdentifier n &&
      !["found","sqlstate","sqlerrm"].contains n && r.arguments.all (·.name != some n))
    return n
  guard (locals.eraseDups.length == locals.length)
  match r.result with
  | .scalar ⟨.text,[]⟩ => return .discard handlers false
  | .scalar ⟨.jsonb,[]⟩ => return .discard handlers true
  | _ => none

structure Binding where
  tag : String
  text : Option String

/-- Only an explicit SQL NULL supplies a null command.
Keep conflicting contexts and unsupported session facts outside. -/
def binding? (schema : String) : Option Binding := do
  let doc ← (Json.parse schema).toOption
  let fields ← doc.getObj?.toOption
  guard (fields.get? "tables" == some (.arr #[]))
  let (tag,text) ← match fields.get? "routineInvocationArguments", fields.get? "plpgsqlCommandText" with
    | some (.arr vs),none => do
      let [v] := vs.toList | none
      match v with
      | .null => pure ("invocation",none)
      | .str s => pure ("invocation",some s)
      | _ => none
    | none,some (.str s) => pure ("argument",some s)
    | _,_ => none
  guard (fields.toList.all fun (k,_) =>
    ["tables","routineInvocationNulls","routineInvocationArguments","plpgsqlCommandText"].contains k)
  guard ((fields.get? "routineInvocationNulls").all (· == toJson [text.isNone]))
  guard (text.all fun s => s.utf8ByteSize ≤ 4096 && !s.contains (Char.ofNat 0))
  return ⟨tag,text⟩

def command? (src : Source) (input : Binding) : Option String := do
  let some text := input.text | return "22004"
  if let some state := PostgresGrammar.routineBodyError? text then return state
  let cursor := src matches .capture
  if emptyDynamicText text then
    guard cursor
    return "42P11"
  match ← CommandBinding.template text with
  | .template q => failure? false [q]
  | .batch q rest last => failure? cursor (q :: (rest ++ [last]))
  | _ => none

structure Exit where
  handler : Option Nat
  result : Except String Json

def action? (json : Bool) (code : String) (act : PLProgram) : Option (Except String Json) := do
  if json then
    let .returnValue (.call path [.column none "sqlstate" none]) .done := act | none
    guard (path == ["jsonb_build_array"] || path == ["pg_catalog","jsonb_build_array"])
    return .ok (toJson [code])
  return (← DynamicRows.Discard.result? code act).map toJson

def route? (code : String) : Source → Option Exit
  | .capture => do
    guard (conditionMatches code .others)
    return ⟨some 0,.ok (Json.mkObj [("sqlstate",toJson code),("rows",.null)])⟩
  | .discard hs json => do
    let some (index,act) := DynamicInto.select code hs | return ⟨none,.error code⟩
    return ⟨some index,← action? json code act⟩

theorem selected_handler (ok : route? state (.discard hs json) = some result)
    (index : result.handler = some i) :
    ∃ action, DynamicInto.select state hs = some (i,action) ∧
      Selects state hs action ∧ action? json state action = some result.result := by
  cases picked : DynamicInto.select state hs with
  | none => simp [route?,picked] at ok; subst result; contradiction
  | some pair =>
    obtain ⟨j,act⟩ := pair
    cases value : action? json state act with
    | none => simp [route?,picked,value] at ok
    | some v =>
      simp [route?,picked,value] at ok
      subst result
      obtain rfl := Option.some.inj index
      exact ⟨act,rfl,DynamicInto.select_sound picked,value⟩

theorem no_handler (miss : DynamicInto.select state hs = none) :
    route? state (.discard hs json) = some ⟨none,.error state⟩ := by
  simp [route?,miss]

structure Certificate (r : Routine) (schema : String) where
  src : Source
  bound : source? r = some src
  input : Binding
  supplied : binding? schema = some input
  code : String
  failed : command? src input = some code
  exit : Exit
  routed : route? code src = some exit

def certify? (r : Routine) (schema : String) : Option (Certificate r schema) := do
  let ⟨src,bound⟩ ← (source? r).attach
  let ⟨input,supplied⟩ ← (binding? schema).attach
  let ⟨code,failed⟩ ← (command? src input).attach
  let ⟨exit,routed⟩ ← (route? code src).attach
  return ⟨src,bound,input,supplied,code,failed,exit,routed⟩

theorem Certificate.unique (a b : Certificate r schema) : a.code = b.code ∧ a.exit = b.exit := by
  have ha := Option.some.inj (a.bound.symm.trans b.bound)
  have hi := Option.some.inj (a.supplied.symm.trans b.supplied)
  have e := a.failed
  rw [ha,hi,b.failed] at e
  have code := (Option.some.inj e).symm
  have x := a.routed
  rw [ha,code,b.routed] at x
  exact ⟨code,(Option.some.inj x).symm⟩

def Certificate.issue (c : Certificate r schema) : Option Diagnostic :=
  match c.exit.result with
  | .ok _ => none
  | .error code => some ⟨"postgresql." ++ code,"The dynamic statement's error escapes its exception block"⟩

def Certificate.report (c : Certificate r schema) : Json :=
  let final := match c.exit.result with
    | .ok value => ("returned",value)
    | .error code => ("sqlstate",toJson code)
  Json.mkObj [("commandState",toJson c.code),("handler",toJson c.exit.handler),final]

def conditions := [
  "The supplied argument is the only input to this installed PL/pgSQL function. No shadowing of stock types, functions, or operators.",
  "PostgreSQL 16.15 with UTF8, standard_conforming_strings on, default search path and name resolution, no hooks or concurrent changes. Registration and resource failures remain external."]

end SQLean.PLpgSQL.DynamicAnalysis
