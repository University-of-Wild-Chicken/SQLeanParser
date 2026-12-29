import SQLean.PLpgSQL.DynamicObligation
import SQLean.InitialCatalog.Settings
import SQLean.PostgresGrammar.RoutineBody

/-! Early failure in a dynamically constructed PREPARE or CREATE TEMP VIEW.
The frame determines which command runs first and what its OTHERS arm
returns. Neither object exists if the command fails during analysis. -/
namespace SQLean.PLpgSQL.SessionFailures
open Advanced SelectContract
open Lean (Json toJson)

inductive Result where
  | known (t : ScalarType)
  | unknown (text : Option String)
  | failed (state : String)
  deriving DecidableEq, Repr

def convert? (ty : ScalarType) : Option String → Option Result
  | none => some (.known ty)
  | some s => match LiteralInput.classify ty s with
    | .accepted => some (.known ty)
    | .refused state => some (.failed state)
    | .outside => none

private def integer (t : ScalarType) : Bool :=
  [ScalarType.smallInt,.int32,.int64].contains t

private def supported (t : ScalarType) : Bool :=
  integer t || [ScalarType.text,.bool,.uuid,.json,.jsonb,.bytea].contains t

def requireBoolean : Result → Option Result
  | .unknown s => convert? .bool s
  | .known .bool => some (.known .bool)
  | .known _ => some (.failed "42804")
  | .failed code => some (.failed code)

private def numericOp (op : BinOp) (l r : Result) : Option Result := do
  let .known a := l | none
  let .known b := r | none
  guard (integer a && integer b)
  match op with
  | .add | .sub | .mul | .div | .mod =>
    let wider := if a == .int64 || b == .int64 then ScalarType.int64
      else if a == .int32 || b == .int32 then .int32 else .smallInt
    return .known wider
  | .lt | .le | .gt | .ge | .eq | .ne => return .known .bool
  | .and | .or => none

/-- Only type the operation. Folding (including division by zero) can
start after every analyzed site has succeeded. Boolean operators coerce
each operand before processing the next one. -/
def expression? : Nat → Advanced.Expr → Option Result
  | 0,_ => none
  | fuel+1,e => do
    match e with
    | .column none name none =>
      guard (RuntimeSQL.simpleIdentifier name && !InitialCatalog.quoteKeywords.contains name)
      return .failed "42703"
    | .literal (.int n) =>
      guard (n < 9223372036854775808)
      return .known (if n ≤ 2147483647 then .int32 else .int64)
    | .literal (.text s) => return .unknown (some s)
    | .literal (.bool _) => return .known .bool
    | .null => return .unknown none
    | .cast arg ty =>
      guard ty.modifiers.isEmpty
      let t ← concreteType ty
      guard (supported t)
      match ← expression? fuel arg with
      | .unknown text => convert? t text
      | .failed state => return .failed state
      | .known src =>
        guard (t == src || (integer t && integer src))
        return .known t
    | .unary op arg =>
      let x ← expression? fuel arg
      if op == .not then requireBoolean x
      else
        match x with
        | .known t => guard (integer t); return x
        | .failed _ => return x
        | _ => none
    | .binary op a b =>
      let boolean := op == .and || op == .or
      let check := fun x => if boolean then requireBoolean x else some x
      let left ← check (← expression? fuel a)
      if let .failed _ := left then return left
      let right ← check (← expression? fuel b)
      if let .failed _ := right then return right
      if boolean then return .known .bool
      numericOp op left right
    | .isNull e _ =>
      if let .failed state ← expression? fuel e then return .failed state
      return .known .bool
    | _ => none

inductive Site where
  | target (e : Advanced.Expr)
  | predicate (e : Advanced.Expr)
  deriving Repr

def Site.outcome : Site → Option Result
  | .target e => expression? 128 e
  | .predicate e => expression? 128 e >>= requireBoolean

def sites? (q : Advanced.Query) : Option (List Site) := do
  match q.body with
  | .select s =>
    guard (q == {body := .select {items := s.items,whereClause := s.whereClause}})
    let items ← s.items.mapM fun
      | .expression e _ => some (Site.target e)
      | _ => none
    return items ++ s.whereClause.toList.map Site.predicate
  | .values rows =>
    guard (q == {body := .values rows})
    let first :: rest := rows | none
    guard (rest.all fun xs => xs.length == first.length)
    return rows.flatten.map Site.target
  | _ => none

/-- A prefix with an unknown derivation cannot justify reaching later
sites. An unknown *SQL literal* is an analyzed expression of unknown type. -/
inductive Raises : List Site → String → Prop where
  | here (failed : x.outcome = some (.failed state)) : Raises (x :: xs) state
  | known (valid : x.outcome = some (.known t)) (later : Raises xs state) : Raises (x :: xs) state
  | literal (valid : x.outcome = some (.unknown raw)) (later : Raises xs state) : Raises (x :: xs) state

def first? : List Site → Option String
  | [] => none
  | x :: xs => do
    if let .failed code ← x.outcome then return code
    first? xs

theorem first_exact : first? xs = some state ↔ Raises xs state := by
  constructor
  · induction xs with
    | nil => simp [first?]
    | cons x xs ih =>
      cases h : x.outcome with
      | none => simp [first?,h]
      | some result =>
        cases result with
        | failed code =>
          intro e
          simp [first?,h] at e
          subst state
          exact .here h
        | known t => intro e; exact .known h (ih (by simpa [first?,h] using e))
        | unknown raw => intro e; exact .literal h (ih (by simpa [first?,h] using e))
  · intro evidence
    induction evidence with
    | here h => simp [first?,h]
    | known h _ ih | literal h _ ih => simp [first?,h,ih]

theorem Raises.unique (a : Raises xs left) (b : Raises xs right) : left = right :=
  Option.some.inj ((first_exact.mpr a).symm.trans (first_exact.mpr b))

theorem Raises.append (h : Raises xs state) (ys : List Site) : Raises (xs ++ ys) state := by
  induction h with
  | here h => exact .here h
  | known h _ ih => exact .known h ih
  | literal h _ ih => exact .literal h ih

def Site.analyzed (x : Site) : Prop :=
  (∃ t, x.outcome = some (.known t)) ∨ (∃ raw, x.outcome = some (.unknown raw))

/-- Derive the first failing expression and the successfully analyzed
prefix, leaving the suffix entirely unrestricted. -/
theorem Raises.location (h : Raises xs state) :
    ∃ before x after, xs = before ++ x :: after ∧
      (∀ site ∈ before, Site.analyzed site) ∧ x.outcome = some (.failed state) := by
  induction h with
  | here failed => exact ⟨[],_,_,rfl,by simp,failed⟩
  | known valid _ ih =>
    obtain ⟨ys,bad,zs,rfl,h,e⟩ := ih
    exact ⟨_ :: ys,bad,zs,rfl,List.forall_mem_cons.mpr ⟨.inl ⟨_,valid⟩,h⟩,e⟩
  | literal valid _ ih =>
    obtain ⟨ys,bad,zs,rfl,h,e⟩ := ih
    exact ⟨_ :: ys,bad,zs,rfl,List.forall_mem_cons.mpr ⟨.inr ⟨_,valid⟩,h⟩,e⟩

theorem predicate_type_error (bound : expression? 128 e = some (.known t))
    (different : t ≠ .bool) : Raises [.predicate e] "42804" := by
  apply Raises.here
  cases t <;> simp_all [Site.outcome,requireBoolean]

theorem planning_delayed (h : Raises rest state) :
    Raises (.target (.binary .div (.literal (.int 1)) (.literal (.int 0))) :: rest) state :=
  .known (t := .int32) (by decide) h


inductive Handler where
  | state
  | phases
  | arrayText
  deriving DecidableEq

def Handler.returned (handler : Handler) (code : String) : Json :=
  match handler with
  | .state => .str code
  | .phases => Json.mkObj [("prepare",.str code),("plan",.null),("execute",.null)]
  | .arrayText => .str (toJson [code]).compress

inductive Command where
  | prepare
  | view (aliases : List Name)
  deriving DecidableEq

structure Entry where
  binding : String
  command : Command
  name : Name
  extra : DynamicObligation.Extra
  handler : Handler

/-- Inspection of a prepared read has two commands. Failure of its
first command prevents the view from ever being attempted. -/
def entry? : DynamicObligation.Frame r → Option Entry
  | .prepare plan _ =>
    some ⟨"prepared-statement", .prepare, plan.name, plan.extra,
      if plan.explains then .phases else .state⟩
  | .view _ (.prepared n) _ => some ⟨"temporary-view", .prepare, n, .none, .arrayText⟩
  | .view head site _ =>
    some ⟨"temporary-view", .view head.aliases, head.name, .none,
      if site matches .typeName then .state else .arrayText⟩
  | _ => none

/-- Named fields are non-null. An invocation vector may specify a SQL NULL
but any supplied null flags must agree. The snapshot must provide the
stock catalog premise and cannot also specify a prepared registry. -/
def arguments? (source : String) : Option (List Json) := do
  let doc ← (Json.parse source).toOption
  let fields ← doc.getObj?.toOption
  guard (fields.get? "tables" == some (.arr #[]) && fields.get? "plpgsqlInitialCatalog" == some (.bool true))
  let actual ← match fields.get? "routineInvocationArguments" with
    | some (.arr args) => do
      guard (fields.toList.all fun (k,_) =>
        ["tables","plpgsqlInitialCatalog","routineInvocationNulls","routineInvocationArguments"].contains k)
      pure args.toList
    | none => do
      guard (fields.toList.all fun (k,_) =>
        ["tables","plpgsqlInitialCatalog","routineInvocationNulls","plpgsqlCommandText","plpgsqlCommandSecondArgument"].contains k)
      let .str s ← fields.get? "plpgsqlCommandText" | none
      let rest := (fields.get? "plpgsqlCommandSecondArgument").toList
      guard (!rest.contains .null)
      pure (.str s :: rest)
    | _ => none
  guard ((fields.get? "routineInvocationNulls").all (· == toJson (actual.map (· == .null))))
  guard (actual.all fun
    | .str s => s.utf8ByteSize ≤ 4096 && !s.contains (Char.ofNat 0)
    | _ => true)
  return actual

def Entry.expand? (f : Entry) (args : List Json) : Option (Option String) := do
  let text :: rest := args | none
  let q ← match text with
    | .str s => pure (some s)
    | .null => pure none
    | _ => none
  let types ← match f.extra,rest with
    | .none,[] | .flag _,[.bool _] | .flag _,[.null] => pure (some "")
    | .declarations _,[.str s] => do
      guard (s.isEmpty || (s.startsWith "(" && s.endsWith ")"))
      pure (some s)
    | .declarations _,[.null] => pure none
    | _,_ => none
  let some sql := q | return none
  let some extra := types | return none
  let head := match f.command with
    | .prepare => "PREPARE " ++ f.name ++ extra
    | .view names => "CREATE TEMP VIEW " ++ f.name ++
      (if names.isEmpty then "" else "(" ++ String.intercalate "," names ++ ")")
  let command := head ++ " AS " ++ sql
  guard (command.utf8ByteSize ≤ 4096)
  return some command

/-- Check the complete dynamic utility, not the query argument in
isolation. Declared types must resolve before the query can be analyzed. -/
def Entry.query? (f : Entry) (cmd : String) : Option Advanced.Query := do
  let raw ← (PostgresGrammar.parse cmd).toOption
  guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
  match f.command, ← (Advanced.parse cmd).toOption with
  | .prepare,.prepared (.prepare d) =>
    guard (d.name == f.name && d.writtenTypes.isEmpty && d.types.all fun t =>
      t.modifiers.isEmpty && (concreteType t).any supported)
    let .query q := d.body | none
    return q
  | .view names,.view (.define d) =>
    guard (d == ⟨none,f.name,names,d.query,false,false,.temporary,[],none,none⟩)
    return d.query
  | _,_ => none

inductive Stage where
  | argument | parse | analysis
  deriving DecidableEq

def Stage.label : Stage → String
  | .argument => "argument"
  | .parse => "parse"
  | .analysis => "analysis"

/-- The SQLSTATE is the one caught by OTHERS. All three steps precede
publication of the plan or temporary view. -/
inductive Stops (f : Entry) : Option String → Stage → String → Prop where
  | nullText : Stops f none .argument "22004"
  | syntaxError (err : PostgresGrammar.routineBodyError? cmd = some "42601") :
      Stops f (some cmd) .parse "42601"
  | analysis (parsed : PostgresGrammar.routineBodyError? cmd = none)
      (checked : f.query? cmd = some q) (steps : sites? q = some xs)
      (failure : Raises xs state) : Stops f (some cmd) .analysis state

def stop? (f : Entry) : Option String → Option (Stage × String)
  | none => some (.argument,"22004")
  | some cmd => do
    if let some code := PostgresGrammar.routineBodyError? cmd then
      if code == "42601" then return (.parse,code)
      none
    let q ← f.query? cmd
    return (.analysis,← first? (← sites? q))

theorem stop_exact : stop? entry cmd = some (stage,state) ↔ Stops entry cmd stage state := by
  constructor
  · cases cmd with
    | none =>
      simp only [stop?,Option.some.injEq,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact .nullText
    | some sql =>
      cases p : PostgresGrammar.routineBodyError? sql with
      | some code =>
        by_cases h : code = "42601"
        · subst code
          simp [stop?,p]
          rintro rfl rfl
          exact .syntaxError p
        · simp [stop?,p,h]
      | none =>
        simp [stop?,p,Option.bind_eq_some_iff]
        intro q c xs s f eq
        subst stage
        exact .analysis p c s (first_exact.mp f)
  · intro evidence
    cases evidence with
    | nullText => rfl
    | syntaxError p => simp [stop?,p]
    | analysis p c s h => simp [stop?,p,c,s,first_exact.mpr h]

structure Certificate (r : Routine) (source : String) where
  frame : DynamicObligation.Frame r
  recognized : DynamicObligation.frame? r = some frame
  entry : Entry
  first : entry? frame = some entry
  args : List Json
  supplied : arguments? source = some args
  cmd : Option String
  expansion : entry.expand? args = some cmd
  stage : Stage
  state : String
  reason : Stops entry cmd stage state
  caught : conditionMatches state .others = true

def certify? (r : Routine) (source : String) : Option (Certificate r source) := do
  let ⟨args,supplied⟩ ← (arguments? source).attach
  let ⟨frame,recognized⟩ ← (DynamicObligation.frame? r).attach
  let ⟨entry,first⟩ ← (entry? frame).attach
  let ⟨cmd,expansion⟩ ← (entry.expand? args).attach
  let ⟨(stage,state),stopped⟩ ← (stop? entry cmd).attach
  if caught : conditionMatches state .others then
    return ⟨frame,recognized,entry,first,args,supplied,cmd,expansion,stage,state,
      stop_exact.mp stopped,caught⟩
  none

theorem Certificate.unique (a b : Certificate r source) :
    a.entry = b.entry ∧ a.stage = b.stage ∧ a.state = b.state := by
  have frame := Option.some.inj (a.recognized.symm.trans b.recognized)
  have f := a.first
  rw [frame,b.first] at f
  have entry := (Option.some.inj f).symm
  have args := Option.some.inj (a.supplied.symm.trans b.supplied)
  have h := a.expansion
  rw [entry,args,b.expansion] at h
  have step := stop_exact.mpr a.reason
  rw [entry,(Option.some.inj h).symm,stop_exact.mpr b.reason] at step
  exact ⟨entry, Prod.mk.inj (Option.some.inj step).symm⟩

theorem Stops.analysis_error (h : Stops f input .analysis state) :
    ∃ cmd q xs, input = some cmd ∧ f.query? cmd = some q ∧
      sites? q = some xs ∧ Raises xs state := by
  cases h with
  | analysis _ valid shape failure => exact ⟨_,_,_,rfl,valid,shape,failure⟩

def Certificate.report (c : Certificate r source) : Json :=
  Json.mkObj [("command",toJson (if c.entry.command == .prepare then "PREPARE" else "CREATE TEMP VIEW")),
    ("name",toJson c.entry.name),("stage",toJson c.stage.label),("commandState",toJson c.state),
    ("returned",c.entry.handler.returned c.state)]

def conditions := [
  "This installed PL/pgSQL function receives exactly the supplied arguments. PostgreSQL 16.15 with UTF8, standard_conforming_strings on, default search path, no shadowing, hooks or event triggers.",
  "The prepared registry, temporary namespace for relations and public schema are initially empty. Temporary object privileges and stock session views are available. A caught failure precedes object installation. Registration, concurrency and resource failures remain external."]

end SQLean.PLpgSQL.SessionFailures
