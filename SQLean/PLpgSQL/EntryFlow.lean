import Lean.Data.Json
import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.PLpgSQL.Initial
import SQLean.PostgresScript.PLDefinition
import SQLean.InitialCatalog.Creation
import SQLean.SelectContract.LiteralInput

/-!
A compiler result, an unconditional control-flow property, and the outcome
at a particular invocation have different hypotheses. Keep them separate.
The scalar model below assumes successfully supplied int4 values, ordinary
non-STRICT PL/pgSQL functions, and a stock, unmodified invocation environment.
-/
namespace SQLean.PLpgSQL.EntryFlow
open Advanced

/-- A zero-input program, comparison, range, or flattened integer array
has its own argument domain. NULL array and array with first element NULL
are different inputs. -/
inductive Route where
  | anonymous
  | escape
  | test (loop : Bool) (name : Name) (bound result : Nat)
  | range (name : Name) (first : Nat)
  | each
  deriving Repr

def Route.Input : Route → Type
  | .test .. | .range .. => Option Int
  | .each => Option (List (Option Int))
  | .anonymous | .escape => Unit

inductive Value where
  | returned (i : Option Int)
  | noReturn
  | nullBound
  | nullArray
  deriving BEq, Repr

/-- Only the first iteration matters. Every admitted loop body either
returns immediately or exits the enclosing loop without a return. -/
def Route.run : (r : Route) → r.Input → Value
  | .test _ _ bound k, n =>
    if n.any (fun x => x > Int.ofNat bound) then .returned (some (Int.ofNat k)) else .noReturn
  | .range _ first, n =>
    match n with
    | none => .nullBound
    | some last => if Int.ofNat first ≤ last then .returned (some (Int.ofNat first)) else .noReturn
  | .each, xs =>
    match xs with
    | none => .nullArray
    | some [] => .noReturn
    | some (x :: _) => .returned x
  | .anonymous, _ | .escape, _ => .noReturn

def Route.witness : (r : Route) → r.Input
  | .test .. => some 0
  | .range _ first => some (Int.ofNat first - 1)
  | .each => some []
  | .anonymous | .escape => ()

theorem Route.witness_result (r : Route) : r.run r.witness = .noReturn := by
  cases r <;> simp [Route.witness, Route.run] <;> omega

theorem Route.first_element (x : Option Int) (xs : List (Option Int)) :
    Route.each.run (some (x :: xs)) = .returned x := rfl

theorem Route.first_index (n : Name) (a : Nat) (b : Int) (fits : Int.ofNat a ≤ b) :
    (Route.range n a).run (some b) = .returned (some (Int.ofNat a)) := by
  simp [Route.run]; exact fits

theorem Route.positive (loop : Bool) (n : Name) (a k : Nat) (b : Int) (fits : Int.ofNat a < b) :
    (Route.test loop n a k).run (some b) = .returned (some (Int.ofNat k)) := by
  simp [Route.run]; exact fits

private def whenTest (n : Name) (bound : Nat) : Advanced.Expr :=
  .binary .gt (.column none n none) (.literal (.int bound))

private def intReturn (k : Nat) := PLProgram.returnValue (.literal (.int k)) .done

/-- The route must describe the exact statement sequence. In particular
an EXIT to the inner label, a return after the loop, or a side effect in
the body breaks the derivation. -/
inductive Reads : PLProgram → Route → Prop where
  | anonymous : Reads (.anonymous (.returnVoid .done) .done) .anonymous
  | escape : Reads (.loopStmt (some n) none
      (.loopStmt none none (.transfer false (some n) none .done) (intReturn k)) .done) .escape
  | branch : Reads (.branch (whenTest n bound) (intReturn k) .done .done) (.test false n bound k)
  | whileLoop : Reads (.loopStmt none (some (whenTest n bound)) (intReturn k) .done) (.test true n bound k)
  | range : Reads (.forRange none i false (.literal (.int first)) (.column none n none) none
      (.returnValue (.column none i none) .done) .done) (.range n first)
  | each : Reads (.declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩]
      (.forEach none n 0 (.parameter (.numbered 1)) (.returnValue (.column none n none) .done) .done []) .done) .each

/-- The immediate-return path is accounted for in the independent PL
control-flow relation. It does not exist for either closed program. -/
theorem Reads.return_path {p r} (route : Reads p r) {x : r.Input} (h : r.run x = .returned value) :
    Reaches p .returned := by
  cases route with
  | branch => exact .branchYes .returnValue (.abrupt (by decide))
  | whileLoop => exact .leave .returnValue rfl (.abrupt (by decide))
  | range => exact .rangeLeave .returnValue rfl (.abrupt (by decide))
  | each => exact .declared (.eachLeave .returnValue rfl (.abrupt (by decide))) (.abrupt (by decide))
  | anonymous | escape => cases h

theorem Reads.falls {p r} (route : Reads p r) : FallsThrough p := by
  cases route with
  | anonymous => exact .anonymous .returnVoid (.normal .done)
  | @escape n _ =>
    exact .leave (.leave (after := .jump false (some n)) .jump (by simp [leaveLoop?]) (.abrupt (by simp)))
      (by simp [leaveLoop?]) (.normal .done)
  | branch => exact .branchNo .done (.normal .done)
  | whileLoop => exact .whileDone .done
  | range => exact .rangeDone .done
  | each => exact .declared (.eachDone .done) (.normal .done)

theorem Reads.witness_falls {p r} (route : Reads p r) :
    r.run r.witness = .noReturn ∧ alwaysReturns p = false :=
  ⟨r.witness_result,route.falls.noReturn⟩

/-- EXIT to the implicit routine label skips even the synthetic final
RETURN added by the compiler for a void function. -/
theorem outer_exit (n : Name) :
    FallsThrough (.namedBlock n [] (.transfer false (some n) none (.returnVoid .done)) .done) := by
  exact .namedBlock .jump (by simp [leaveBlock]; exact .normal .done)

/-- A keyword can have a special parse (e.g. COALESCE), even though a
quoted identifier with that spelling could be a routine. The typed
fragment here only needs ordinary, non-keyword names. -/
private def ordinary (n : Name) :=
  TableNamespace.idOK n && !["found","new","old","tableoid","ctid","xmin","xmax","cmin","cmax"].contains n &&
    n.toList.head?.any Char.isAlpha && n.toList.all (fun c => c.isAlphanum || c == '_') &&
    (PostgresGrammar.Generated.keyword n.toLower).isNone

def read? : (p : PLProgram) → Option {r // Reads p r}
  | .anonymous (.returnVoid .done) .done => some ⟨_,.anonymous⟩
  | .loopStmt (some n) none (.loopStmt none none (.transfer false (some target) none .done)
      (.returnValue (.literal (.int k)) .done)) .done => by
    if h : n = target then
      subst target
      exact if ordinary n && k ≤ 2147483647 then some ⟨_,.escape⟩ else none
    else exact none
  | .branch (.binary .gt (.column none n none) (.literal (.int i)))
      (.returnValue (.literal (.int k)) .done) .done .done =>
    if ordinary n && i < 2147483647 && k ≤ 2147483647 then some ⟨_,.branch⟩ else none
  | .loopStmt none (some (.binary .gt (.column none n none) (.literal (.int i))))
      (.returnValue (.literal (.int k)) .done) .done =>
    if ordinary n && i < 2147483647 && k ≤ 2147483647 then some ⟨_,.whileLoop⟩ else none
  | .forRange none i false (.literal (.int first)) (.column none n none) none
      (.returnValue (.column none j none) .done) .done => by
    if h : i = j then
      subst j
      exact if ordinary i && ordinary n && i != n && first ≤ 2147483647 then some ⟨_,.range⟩ else none
    else exact none
  | .declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩] (.forEach none t 0 (.parameter (.numbered 1))
      (.returnValue (.column none v none) .done) .done []) .done => by
    if h : n = t ∧ n = v then
      obtain ⟨rfl,rfl⟩ := h
      exact if ordinary n then some ⟨_,.each⟩ else none
    else exact none
  | _ => none

private def header (r : Routine) :=
  r.schema.all (· == "public") && r.defaults.isEmpty && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty && r.properties.isEmpty && TableNamespace.idOK r.name

private def Route.signature (route : Route) (r : Routine) :=
  r.result == .scalar ⟨.int,[]⟩ && match route with
  | .each => r.arguments == [⟨none,⟨.array .int,[]⟩,.input⟩]
  | .range n _ | .test _ n _ _ => r.arguments == [⟨some n,⟨.int,[]⟩,.input⟩]
  | .anonymous | .escape => r.arguments.isEmpty

structure Fallthrough (r : Routine) where
  block : PLProgram
  body : r.body = .plpgsql block
  route : Route
  shape : Reads block route
  declared : route.signature r = true
  context : Context
  bound : RoutineContract.plContext? r = some context
  compiled : Compiled .basicV37 context context.entryLocals block
  counterexample : route.run route.witness = .noReturn ∧ alwaysReturns block = false

private def fallthrough? (r : Routine) : Option (Fallthrough r) := do
  match body : r.body with
  | .plpgsql p =>
    let ⟨route,shape⟩ ← read? p
    if declared : route.signature r then
      match bound : RoutineContract.plContext? r with
      | some ctx =>
        let ⟨compiled⟩ ← (checkCompiled .basicV37 ctx 512 ctx.entryLocals p).toOption
        return ⟨p,body,route,shape,declared,ctx,bound,compiled,shape.witness_falls⟩
      | none => none
    else none
  | _ => none

private def table (name : Name) (fields : List Name) : CatalogTable :=
  {schema := some "public", name, exposeUnqualified := true,
    columns := fields.map fun n => {name := n,type := ⟨.int,[]⟩,nullable := some true}}

private def site : RoutineContract.TriggerSite :=
  {schema := "public",table := "probe",operation := "insert",timing := "before",rowLevel := true}

private def target := table "probe" ["idx","result"]

/-- The SELECT is total and cannot refer to either table. The missing
INSERT target is looked up before evaluating the arithmetic. Conversely
the positive descriptor includes the actual NEW destination and the
RETURNING column. No table is assumed to exist merely because it is named. -/
private def fieldUse? (p : PLProgram) : Option (Name × Nat) := do
  let .declared [.scalar ⟨n,⟨.int,[]⟩,false,false,none⟩]
    (.fieldInto (.query q) false [(v,none),("new",some "result")]
      (.fieldInto (.insert ins) false [("new",some "result")]
        (.returnValue (.column none "new" none) .done))) .done := p | none
  let .select s := q.body | none
  let [.expression (.literal (.int x)) none,.expression (.literal (.int y)) none] := s.items | none
  guard (n == v && ordinary n && !["new","old","value","result","idx"].contains n &&
    !n.startsWith "tg_" && x + y ≤ 2147483647 && q == {body := .select {items := s.items}})
  let log := ins.table
  guard (ordinary log && log.toList.all Char.isAlpha && log != site.table &&
    !InitialCatalog.relationNames.contains log)
  guard (ins == { table := log,source := .values [[.binary .add (.column none n none)
    (.column (some "new") "result" none)]],returning := [.expression (.column none "value" none) none]})
  return (log,x+y)

structure FieldUse (r : Routine) where
  block : PLProgram
  body : r.body = .plpgsql block
  log : Name
  sum : Nat
  targetMissing : fieldUse? block = some (log,sum)
  withLog : RoutineContract.TriggerCertificate .basicV37 [target,table log ["value"]] r site

private def field? (r : Routine) : Option (FieldUse r) := do
  guard (r.arguments.isEmpty && RoutineContract.triggerKind? r == some .data)
  match body : r.body with
  | .plpgsql p =>
    match h : fieldUse? p with
    | some (log,sum) =>
      let checked ← (RoutineContract.checkTrigger .basicV37 [target,table log ["value"]] r site).toOption
      return ⟨p,body,log,sum,h,checked⟩
    | none => none
  | _ => none

private def colour : NominalContract.EnumType := ⟨⟨"public","colour"⟩,["red","blue"]⟩
private def enumCaller : Caller :=
  {enumInvocation := some ({searchPath := ["pg_catalog","public"],enums := [colour],relations := []},
    ⟨.named (some "public") "colour",[]⟩)}

/-- A separate nominal environment is necessary even though the result
of the enum output conversion is text. -/
structure EnumUse (r : Routine) : Type where
  exact : (r.body == .plpgsql (.returnValue (.cast (.parameter (.numbered 1)) ⟨.text,[]⟩) .done)) = true
  binding : (r.arguments == [⟨none,⟨.named none "anyenum",[]⟩,.input⟩]) = true
  certificate : RoutineContract.Certificate .basicV37 [] r enumCaller

private def enum? (r : Routine) : Option (EnumUse r) := do
  guard (r.result == .scalar ⟨.text,[]⟩ && r.name != "colour")
  if exact : r.body == .plpgsql (.returnValue (.cast (.parameter (.numbered 1)) ⟨.text,[]⟩) .done) then
    if binding : r.arguments == [⟨none,⟨.named none "anyenum",[]⟩,.input⟩] then
      let ⟨typed⟩ ← (RoutineContract.check .basicV37 [] r 512 enumCaller).toOption
      return ⟨exact,binding,typed⟩
  none

private def boolOut (v : Bool) := if v then "t" else "f"

/-- pg_cast's bool-to-int4 conversion is explicit-only. The PL assignment
path therefore feeds boolout's spelling to int4in. -/
theorem no_boolean_assignment (v : Bool) :
    AssignmentContract.assignable (.literal (.bool v)) (some ⟨.bool,false⟩) .int32 = false := by
  cases v <;> rfl

private def intResult (r : Routine) := r.result == .scalar ⟨.int,[]⟩

private def missingInner? (r : Routine) : Option Name := do
  guard (intResult r)
  let [⟨some n,⟨.int,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql (.returnValue (.call [outer] [.call [inner] [.column none x none]]) .done) := r.body | none
  guard (ordinary n && n == x && outer == inner && ordinary inner)
  let some (.lookup (.noRoutine name)) := Initial.missingCall {self := some r.name,scalars := [n]}
    [inner] [.column none x none] | none
  return name

private def exitForm (r : Routine) :=
  r.arguments.isEmpty && r.result == .voidFunction &&
    r.body == .plpgsql (.transfer false (some r.name) none .done)

private def boolForm (r : Routine) (v : Bool) :=
  intResult r && r.arguments.isEmpty && r.body == .plpgsql (.returnValue (.literal (.bool v)) .done)

/-- No result is available without an exact operator, input or firing
environment. A compiler or registration rejection is handled separately. -/
inductive Witness (r : Routine) where
  | fall (path : Fallthrough r)
  | exit (shape : exitForm r = true)
      (falls : FallsThrough (.namedBlock r.name [] (.transfer false (some r.name) none (.returnVoid .done)) .done))
  | boolean (v : Bool) (shape : boolForm r v = true)
      (noCast : AssignmentContract.assignable (.literal (.bool v)) (some ⟨.bool,false⟩) .int32 = false)
      (rejected : SelectContract.LiteralInput.classify .int32 (boolOut v) = .refused "22P02")
  | nested (name : Name) (missing : missingInner? r = some name)
  | field (use : FieldUse r)
  | enumeration (use : EnumUse r)

structure Judgment (r : Routine) where
  plain : header r = true
  witness : Witness r

def derive? (r : Routine) (reason : String) : Option (Judgment r) := do
  if h : header r then
    match reason with
    | "routine_plpgsql_fallthrough" => return ⟨h,.fall (← fallthrough? r)⟩
    | "plpgsql_block_exit" =>
      if e : exitForm r then return ⟨h,.exit e (outer_exit r.name)⟩
    | "plpgsql_assignment_cast" =>
      for v in [true,false] do
        if shape : boolForm r v then
          if rejected : SelectContract.LiteralInput.classify .int32 (boolOut v) = .refused "22P02" then
            return ⟨h,.boolean v shape (no_boolean_assignment v) rejected⟩
    | "function_signature" =>
      match present : missingInner? r with
      | some name => return ⟨h,.nested name present⟩
      | none => none
    | "plpgsql_into_field" => return ⟨h,.field (← field? r)⟩
    | "routine_polymorphic_invocation" => return ⟨h,.enumeration (← enum? r)⟩
    | _ => none
  none

open PostgresScript.PLDefinition

/-- These cases cannot be invoked in the stock database. Duplicate aliases
are an independent PL compiler error, even if validation is postponed.
Missing void[] instead blocks the signature before PL compilation. -/
inductive Blocked (r : Routine) (d : RoutineDeclaration)
    (s : LanguageRoutineContract.State) where
  | aliases (ctx : CompileContext)
      (bound : compileContext (some s) d = some ctx)
      (clash : ¬ (argumentAliases d).Nodup)
      (arg : r.arguments = [⟨some "$1",⟨.int,[]⟩,.input⟩])
      (result : r.result = .scalar ⟨.int,[]⟩)
      (n : Nat) (bounded : n ≤ 2147483647)
      (body : r.body = .plpgsql (intReturn n))
  | absentArray
      (rejected : LanguageRoutineContract.typeOid s ⟨.array (.named none "void"),[]⟩ = .error (.sql "42704"))
      (args : r.arguments = [])
      (result : r.result = .scalar ⟨.array (.named none "void"),[]⟩)
      (body : r.body = .plpgsql (.returnValue .null .done))
      (assignment : ∀ t, AssignmentContract.assignable .null none (.array t) = true)
      (returns : Reaches (.returnValue .null .done) .returned)

/-- Changing the validator setting cannot produce a compiled definition
whose aliases are not distinct. This is independent of any invocation. -/
theorem collision_precludes_compilation {source r d state stored}
    (collision : ¬ (argumentAliases d).Nodup) :
    ¬ Nonempty (StoredPLDefinition source r d state stored) :=
  fun ⟨cert⟩ => collision cert.distinct

structure Obstacle (source : String) (r : Routine) where
  d : RoutineDeclaration
  read : Advanced.quotedRoutineHeader? source = some d
  same : (d.arguments == r.arguments && d.result == r.result && d.languages == ["plpgsql"]) = true
  fresh : LanguageRoutineContract.State
  state : InitialCatalog.creation? d = some fresh
  proof : Blocked r d fresh

def blocked? (source : String) (r : Routine) (reason rejected : Option String) :
    Option (Obstacle source r) := do
  guard (header r)
  match read : Advanced.quotedRoutineHeader? source with
  | some d =>
    if same : (d.arguments == r.arguments && d.result == r.result && d.languages == ["plpgsql"]) = true then
      match state : InitialCatalog.creation? d with
      | some s =>
        if reason == some "routine_plpgsql_arguments" && rejected == some "postgresql.42P13" then
          match arg : r.arguments, result : r.result, bound : compileContext (some s) d, body : r.body with
          | [⟨some "$1",⟨.int,[]⟩,.input⟩], .scalar ⟨.int,[]⟩, some ctx,
              .plpgsql (.returnValue (.literal (.int n)) .done) =>
            if clash : ¬ (argumentAliases d).Nodup then
              if small : n ≤ 2147483647 then
                return ⟨d,read,same,s,state,.aliases ctx bound clash arg result n small body⟩
          | _, _, _, _ => none
        if reason == some "routine_signature" && rejected == some "postgresql.42704" then
          match args : r.arguments, result : r.result, body : r.body,
              bad : LanguageRoutineContract.typeOid s ⟨.array (.named none "void"),[]⟩ with
          | [], .scalar ⟨.array (.named none "void"),[]⟩, .plpgsql (.returnValue .null .done),
              .error (.sql "42704") =>
            return ⟨d,read,same,s,state,.absentArray bad args result body (by intro; rfl) .returnValue⟩
          | _, _, _, _ => none
      | none => none
  | none => none
  none

open Lean (Json toJson)

structure Outcome where
  stage : String
  rule : String
  condition : String
  diagnostic : Option SelectContract.Diagnostic
  facts : List (String × Json) := []

def Outcome.describe (o : Outcome) (old : Json) : Json :=
  Json.mkObj ([("stage", toJson o.stage),("rule",toJson o.rule),("condition",toJson o.condition),
    ("unboundDiagnostic",old)] ++ o.facts)

private def valueJson : Value → Json
  | .returned n => Json.mkObj [("returned",toJson n)]
  | .noReturn => "2F005"
  | .nullBound | .nullArray => "22004"

private def Route.condition : Route → String
  | .test .. => "Call with the single integer argument 0."
  | .range _ first => s!"Call with the integer upper bound {Int.ofNat first - 1}."
  | .each => "Call with an empty non-NULL integer array."
  | .anonymous | .escape => "Call the zero-argument function."

private def Route.ref : Route → String
  | .test true .. => "while-guard"
  | .test false .. => "if-guard"
  | .range .. => "integer-range"
  | .each => "foreach"
  | .anonymous => "anonymous-return"
  | .escape => "exit-loop"

private def Route.controls (route : Route) : List (String × Json) :=
  ("witnessResult",valueJson (route.run route.witness)) :: match route with
  | .test loop name i k =>
    let r := Route.test loop name i k
    [("largerArgument",toJson (i+1)), ("largerResult",valueJson (r.run (some (Int.ofNat (i+1))))),
      ("nullResult",valueJson (r.run none))]
  | .range n start =>
    let r := Route.range n start
    [("firstIndex", toJson start), ("nonemptyResult",valueJson (r.run (some (Int.ofNat start)))),
      ("nullResult",valueJson (r.run none))]
  | .each => [("firstNullResult",valueJson (Route.each.run (some [none,some 6]))),
      ("nullResult",valueJson (Route.each.run none))]
  | _ => []

private def missingReturn : SelectContract.Diagnostic :=
  ⟨"postgresql.2F005","Control reached the end of the function without RETURN at the specified invocation."⟩

def Judgment.outcome {r} (j : Judgment r) : Outcome :=
  match j.witness with
  | .fall f => ⟨"first-use",f.route.ref,f.route.condition,some missingReturn,f.route.controls⟩
  | .exit _ _ =>
    ⟨"first-use","implicit-exit","Call the zero-argument function. EXIT skips its implicit RETURN.",
      some missingReturn,[("target",toJson r.name)]⟩
  | .boolean v _ _ _ =>
    ⟨"first-use","assignment-input","Call the zero-argument function with the stock assignment cast table and type I/O.",
      some ⟨"postgresql.22P02","The boolean output spelling is invalid input to int4."⟩,[("boolOut",toJson (boolOut v))]⟩
  | .nested name _ =>
    ⟨"first-use","nested-lookup","Call with the single integer argument 3. The inner call is resolved first.",
      some (Initial.Failure.lookup (.noRoutine name)).diagnostic,[("inner",toJson name)]⟩
  | .field f =>
    ⟨"first-use","field-into","Create only public.probe(idx integer, result integer), nullable ordinary columns without constraints or rules. Install this function as its sole BEFORE INSERT row trigger without arguments. Insert (1,2).",
      some (Initial.Failure.lookup (.noRelation f.log)).diagnostic,
      [("missingRelation",toJson f.log),("alternateLogColumn",toJson "value integer"),
       ("alternateSum",toJson f.sum)]⟩
  | .enumeration _ =>
    ⟨"first-use","enum-output","After registration add only public.colour AS ENUM ('red','blue'). Call with 'blue'::public.colour or NULL::public.colour.",
      none,[("inputType","public.colour"),("outputType","text")]⟩

/-- No first-use claim is made for either rejected definition. -/
def Obstacle.report {src r} (b : Obstacle src r) : Json ⊕ Outcome :=
  match b.proof with
  | .aliases .. =>
    .inr ⟨"compilation","alias-shadow","PL compilation adds the positional $1 and the declared parameter name to the same namespace. Validation cannot succeed, even if postponed to entry.",
      some ⟨"postgresql.42P13","PL/pgSQL parameter name duplicates a positional alias"⟩,
      [("aliases",toJson (argumentAliases b.d))]⟩
  | .absentArray .. =>
    .inl <| Json.mkObj [("stage","signature"),("rule","missing-array"),("sqlstate","42704"),
    ("scope","If given a concrete nullable array result type, RETURN NULL reaches a return and accepts untyped NULL. Stock PostgreSQL has no void[] result type. No compilation or invocation is certified.")]

end SQLean.PLpgSQL.EntryFlow
