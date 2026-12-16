import SQLean.RoutineContract.LocalSettings
import SQLean.PLpgSQL.InvocationFlow

/-! Function proconfig saves a setting at entry. A local write alone
preserves that save. A session write replaces it and can itself be
masked by a later local value until the surrounding transaction ends. -/
namespace SQLean.RoutineContract.SettingStack
open Advanced SelectContract
open Lean (Json toJson)

inductive Split : RoutineBody → List GucCommand → Bool → RoutineBody → Prop where
  | query : Split (.quotedCommands [.ordinary (.query q)]) [] false (.quoted [.query q])
  | sql (tail : Split (.quotedCommands rest) cs false r) :
      Split (.quotedCommands (.guc c :: rest)) (c :: cs) false r
  | ret : Split (.plpgsql (.returnValue e .done)) [] false (.plpgsql (.returnValue e .done))
  | divide : Split (.plpgsql (.perform (.binary .div (.literal (.int 1)) (.parameter (.numbered 1)))
      (.returnValue e .done))) [] true (.plpgsql (.returnValue e .done))
  | pl (tail : Split (.plpgsql rest) cs divide r) :
      Split (.plpgsql (.sqlStatement (.setting c) rest)) (c :: cs) divide r

structure Plan (original : RoutineBody) where
  steps : List GucCommand
  divide : Bool
  residual : RoutineBody
  extracted : Split original steps divide residual

private def sql? : (cs : List RoutineCommand) → Option (Plan (.quotedCommands cs))
  | [.ordinary (.query _)] => some ⟨[],false,_,.query⟩
  | .guc c :: rest => do
    let t ← sql? rest
    if h : t.divide = false then
      return ⟨c :: t.steps,false,_,.sql (h ▸ t.extracted)⟩
    none
  | _ => none

private def pl? : (b : PLProgram) → Option (Plan (.plpgsql b))
  | .returnValue _ .done => some ⟨[],false,_,.ret⟩
  | .perform (.binary .div (.literal (.int 1)) (.parameter (.numbered 1))) (.returnValue _ .done) =>
    some ⟨[],true,_,.divide⟩
  | .sqlStatement (.setting c) rest => do
    let t ← pl? rest
    return ⟨c :: t.steps,t.divide,_,.pl t.extracted⟩
  | _ => none

/-- The optional persistent value is the last nonlocal SET. It is
independent of the final value returned by current_setting. -/
structure Frame where
  current : String
  persistent : Option String
  deriving Repr, DecidableEq

def write (f : Frame) (scope : GucScope) (display : String) : Frame :=
  ⟨display, if scope == .localScope then f.persistent else some display⟩

structure CallerValues where
  current : String
  onCommit : String
  onRollback : String
  deriving Repr, DecidableEq

def release (f : Frame) (s : CallerValues) : CallerValues :=
  match f.persistent with
  | none => s
  | some v => ⟨f.current,v,s.onRollback⟩

theorem rollback_preserved (f : Frame) (s : CallerValues) :
    (release f s).onRollback = s.onRollback := by
  unfold release
  split <;> rfl

theorem local_restores (s : CallerValues) (initial value : String) :
    release (write ⟨initial,none⟩ .localScope value) s = s := rfl

theorem session_then_local (s : CallerValues) (f : Frame) (value mask : String) :
    release (write (write f .session value) .localScope mask) s = ⟨mask,value,s.onRollback⟩ := rfl

/-- Each write uses the same stock input and display check as proconfig.
The common setting can be assigned repeatedly, with literal values only. -/
inductive Run (key : String) : Frame → List GucCommand → Frame → Prop where
  | done : Run key state [] state
  | step (same : n.toLower = key)
      (valid : LocalSettings.Replay none [.config (.set n (some raw))] [] [⟨key,raw,some value⟩])
      (tail : Run key (write state scope value) rest result) :
      Run key state (.assign scope [n] (.values [.text raw]) :: rest) result

def run (key : String) (state : Frame) :
    (cs : List GucCommand) → Option {result // Run key state cs result}
  | [] => some ⟨state,.done⟩
  | .assign scope [n] (.values [.text raw]) :: rest => do
    if same : n.toLower = key then
      let proof ← LocalSettings.replay? none [.config (.set n (some raw))] []
      match h : proof.val with
      | [⟨name,text,some value⟩] =>
        if ok : name = key ∧ text = raw then
          have valid : LocalSettings.Replay none [.config (.set n (some raw))] [] [⟨key,raw,some value⟩] := by
            have a := proof.property
            rw [h,ok.1,ok.2] at a
            exact a
          let t ← run key (write state scope value) rest
          return ⟨_,.step same valid t.property⟩
        none
      | _ => none
    else none
  | _ => none

theorem Run.local_only (h : Run key before cs after)
    (localOnly : ∀ c ∈ cs, ∃ n raw, c = .assign .localScope [n] (.values [.text raw])) :
    after.persistent = before.persistent := by
  induction h with
  | done => rfl
  | step _ _ _ ih =>
    obtain ⟨_,_,eq⟩ := localOnly _ (List.mem_cons_self ..)
    cases eq
    exact ih (fun c hc => localOnly c (List.mem_cons_of_mem _ hc))

inductive Parameters (r : Routine) : Bool → Prop where
  | plain : Parameters r false
  | quotient (signature : r.arguments = [⟨none,⟨.int,[]⟩,.input⟩]) : Parameters r true

structure Certificate (r : Routine) (tables : Catalog) (caller : PLpgSQL.Caller) where
  plan : Plan r.body
  nonempty : plan.steps ≠ []
  params : Parameters r plan.divide
  header : LocalSettings.Checked {r with body := plan.residual} tables caller none
  key : String
  value : String
  single : header.effective.map LocalSettings.Entry.name = [key]
  reads : header.reading = some (key,value)
  after : Frame
  effects : Run key ⟨value,none⟩ plan.steps after

private def split? : (body : RoutineBody) → Option (Plan body)
  | .quotedCommands cs => sql? cs
  | .plpgsql b => pl? b
  | _ => none

def check? (r : Routine) (tables : Catalog) (caller : PLpgSQL.Caller) :
    Option (Certificate r tables caller) := do
  guard (r.result == .scalar ⟨.text,[]⟩)
  let plan ← split? r.body
  if nonempty : plan.steps ≠ [] then
    let params ← (show Option (PLift (Parameters r plan.divide)) from do
      match hd : plan.divide with
      | false => return ⟨hd.symm ▸ Parameters.plain⟩
      | true =>
        match ha : r.arguments with
        | [⟨none,⟨.int,[]⟩,.input⟩] => return ⟨hd.symm ▸ Parameters.quotient ha⟩
        | _ => none)
    let cert ← LocalSettings.check? {r with body := plan.residual} tables caller none
    match read : cert.reading with
    | some (key,value) =>
      if single : cert.effective.map LocalSettings.Entry.name = [key] then
        let out ← run key ⟨value,none⟩ plan.steps
        return ⟨plan,nonempty,params.down,cert,key,value,single,read,out.val,out.property⟩
      none
    | none => none
  else none

/-- No argument snapshot is distinct from a supplied SQL NULL. The only
arithmetic step is 1 / $1 for int4. There is no overflow case. -/
inductive Argument where
  | symbolic
  | evaluated (value : Option Int)
  deriving Repr, DecidableEq

def argument? (r : Routine) (source : String) : Option Argument := do
  let doc ← (Json.parse source).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all fun p => ["tables","routineInvocationArguments","routineInvocationNulls"].contains p.1)
  if (doc.getObjVal? "routineInvocationArguments").isOk then
    let args ← PLpgSQL.InvocationFlow.decode? source r.arguments
    match args.params with
    | [(_,.int v)] => return .evaluated v
    | [] => return .evaluated none
    | _ => none
  else
    guard (!(doc.getObjVal? "routineInvocationNulls").isOk)
    return .symbolic

def zero (divide : Bool) (arg : Argument) : Bool :=
  match divide,arg with
  | true,.evaluated (some 0) => true
  | _,_ => false

theorem zero_iff :
    zero divide arg = true ↔ divide = true ∧ arg = .evaluated (some 0) := by
  cases divide <;> cases arg <;> simp [zero]
  split <;> simp_all

def conditions := [
  "The routine is installed with this proconfig. Settings and current_setting resolve to the stock built-ins. No intervening hooks, overrides or concurrent changes.",
  "The call runs in a transaction. Caller values refer to the effective, commit and rollback values just before function entry. On a propagated error the call rolls back with the enclosing transaction or savepoint.",
  "Evaluated arguments are supplied in declaration order. Without values, the result and setting effects describe normal return. Integer division also requires a nonzero or null divisor."]

def Certificate.fields (cert : Certificate r tables caller) (arg : Argument) : List (String × Json) :=
  let stage := if r.body matches .plpgsql _ then "plpgsql-body" else "sql-body"
  let failed := zero cert.plan.divide arg
  let extra := if failed then [("sqlstate",toJson "22012")] else [
    ("result",toJson cert.after.current),
    ("restoredOnReturn",toJson cert.after.persistent.isNone),
    ("afterReturn",match cert.after.persistent with
      | none => Json.mkObj [("caller",toJson "current")]
      | some _ => Json.mkObj [("value",toJson cert.after.current)]),
    ("onCommit",match cert.after.persistent with
      | none => Json.mkObj [("caller",toJson "onCommit")]
      | some v => Json.mkObj [("value",toJson v)]),
    ("onRollback",Json.mkObj [("caller",toJson "onRollback")])]
  [("stage",toJson stage),
   ("routineSettings",Json.mkObj ([
     ("scope",toJson "function-body"),("name",toJson cert.key),
     ("proconfig",toJson (cert.header.effective.map LocalSettings.Entry.stored)),
     ("entry",toJson cert.value),("assignments",toJson cert.plan.steps.length),
     ("division",toJson cert.plan.divide),
     ("argumentSupplied",toJson (arg matches .evaluated _))] ++ extra))]

end SQLean.RoutineContract.SettingStack
