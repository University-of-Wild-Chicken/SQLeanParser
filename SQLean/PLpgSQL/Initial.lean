import SQLean.PLpgSQL.InitialPolymorphic
import SQLean.InitialCatalog.Settings
import SQLean.CollationDefinitionContract.Checker
import SQLean.SessionGucContract.Checker
import SQLean.AdvancedParser
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.InitialCatalog.Query

/-!
First observable PL/pgSQL use on a stock cluster. These are *invocation*
decisions. The caller checks successful registration before using the result
for a named function, and excludes supplied snapshots. We stop at the first
operation whose normal completion has not been established. In particular,
a protected error requires a selected handler before it can yield a verdict.
No failure is inferred from a branch or an arbitrary later statement.
-/
namespace SQLean.PLpgSQL.Initial
open Advanced InitialCatalog

inductive Failure where
  | lookup (error : QueryLookup.Error)
  | wrapper (name : Name)
  | server (name : Name)
  | role (name : Name)
  deriving BEq, Repr

def Failure.diagnostic : Failure → SelectContract.Diagnostic
  | .lookup e => ⟨"postgresql." ++ e.code, e.detail⟩
  | .wrapper n => ⟨"postgresql.42704", s!"Foreign-data wrapper '{n}' does not exist"⟩
  | .role n => ⟨"postgresql.42704", s!"Role '{n}' does not exist"⟩
  | .server n => ⟨"postgresql.42704", s!"Server '{n}' does not exist"⟩

/-- Only scalar references in an expression without SQL range variables
can be discharged from the lexical environment alone. A record can be
assigned, but reading its value can itself fail. -/
structure Scope where
  self : Option Name := none
  scalars : List Name := []
  records : List Name := []
  textBounds : List (Name × Nat) := []

private def Scope.writable (s : Scope) (n : Name) :=
  s.scalars.contains n || s.records.contains n

private def enter (s : Scope) (ds : List PLDeclaration) : Option Scope := do
  let mut scope := s
  let mut seen : List Name := []
  for d in ds do
    let n ← match d with
      | .scalar v => some v.name
      | .recordVar n => some n
      | _ => none
    guard (TableNamespace.idOK n && !n.startsWith "$" && !seen.contains n)
    seen := n :: seen
    let base := {scope with
      scalars := scope.scalars.erase n, records := scope.records.erase n
      textBounds := scope.textBounds.filter (·.1 != n)}
    match d with
    | .recordVar _ => scope := {base with records := n :: base.records}
    | .scalar v =>
      guard (!v.constant && !v.notNull && v.type.modifiers.isEmpty && (localScalarType v.type).isSome)
      let mut bounds := base.textBounds
      match v.type.name, v.initializer with
      | _, none => pure ()
      | .text, some (.literal (.text x)) => bounds := (n,x.utf8ByteSize) :: bounds
      | .jsonb, some (.cast (.literal (.text "[]")) ⟨.jsonb,[]⟩) => pure ()
      | .named none "timestamptz", some (.call ["clock_timestamp"] []) => pure ()
      | _, _ => none
      scope := {base with scalars := n :: base.scalars, textBounds := bounds}
    | _ => none
  return scope

private def argument (s : Scope) : Advanced.Expr → Bool
  | .column none n none => s.scalars.contains n
  | .parameter (.numbered i) => s.scalars.contains ("$" ++ toString i)
  | .literal (.int n) => n ≤ 2147483647
  | .literal (.text _) | .literal (.bool _) | .null => true
  | _ => false

/-- A one-argument call may be a type coercion. A newly registered
function itself is also present even though it is absent from pg_proc in
the initial cluster. Arguments must transform before function lookup. -/
def missingCall (s : Scope) (path : List Name) (args : List Advanced.Expr) :
    Option Failure := do
  let [n] := path | none
  guard (TableNamespace.idOK n && s.self != some n && args.length ≤ 100 &&
    args.all (argument s) && !routineNames.contains n && !catalogNames.contains n)
  return .lookup (.noRoutine n)

theorem missingCall_self (s : Scope) (n : Name) (args : List Advanced.Expr) (h : s.self = some n) :
    missingCall s [n] args = none := by
  simp [missingCall, h, guard]

theorem missingCall_bound {s : Scope} {n : Name} {args : List Advanced.Expr} {failure : Failure}
    (h : missingCall s [n] args = some failure) :
    s.self ≠ some n ∧ n ∉ routineNames ∧ n ∉ catalogNames ∧ failure = .lookup (.noRoutine n) := by
  simp [missingCall, guard] at h
  split at h
  · simp at h
    grind
  · contradiction

private def regclassOperand : Nat → Advanced.Expr → Option Failure
  | 0, _ => none
  | fuel + 1, e => do
    match e with
    | .cast (.literal (.text _)) ⟨.named none "regclass",[]⟩ =>
      let some (.noRelation n) := QueryLookup.expression 64 e | none
      return .lookup (.noRelation n)
    | .cast a ⟨.named none "oid",[]⟩ | .binary _ a _ | .call [_] (a :: _) =>
      regclassOperand fuel a
    | _ => none

private def expression (s : Scope) (e : Advanced.Expr) : Option Failure := do
  match e with
  | .call path args => missingCall s path args
  | .namedCall [n] _ =>
    guard (s.self != some n)
    let some (.noRoutine name) := QueryLookup.expression 64 e | none
    guard (n == name)
    return .lookup (.noRoutine n)
  | .cast _ t =>
    let .named ns n := t.name | none
    if ns.isNone && (n == "oid" || n == "regclass") then return ← regclassOperand 64 e
    guard (TableNamespace.idOK n && t.modifiers.isEmpty && ns.all (· == "pg_catalog") &&
      hasType? ns n == some false)
    return .lookup (.noType n)
  | .binary .. => regclassOperand 64 e
  | _ => none

/-- Bound the output size of a single left-to-right text expression.
Both operands must be text or untyped string literals. -/
private def textSize (name : Name) (size : Nat) : Nat → Advanced.Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e => do
    match e with
    | .literal (.text x) => return x.utf8ByteSize
    | .column none n none => guard (n == name); return size
    | .concat a b => return (← textSize name size fuel a) + (← textSize name size fuel b)
    | _ => none

/-- A bounded range doing only total text concatenation has a normal exit.
No other operation (including CONTINUE, EXIT or a nested handler) qualifies. -/
private def textLoop (s : Scope) (idx : Name) (count : Nat) (body : PLProgram) : Option Scope := do
  guard (count ≤ 32)
  let .assign n value .done := body | none
  guard (idx != n)
  let some (_,initial) := s.textBounds.find? (·.1 == n) | none
  let mut bytes := initial
  for _ in [:count] do
    bytes ← textSize n bytes 32 value
    guard (bytes ≤ 1048576)
  return {s with textBounds := (n,bytes) :: s.textBounds.filter (·.1 != n)}

private def commandText : Nat → Advanced.Expr → Option String
  | 0, _ => none
  | fuel + 1, e => do
    match e with
    | .literal (.text x) => return x
    | .call ["current_database"] [] => return "postgres"
    | .call ["format"] [.literal (.text format), .contextValue .currentCatalog] =>
      let [before,after] := format.splitOn "%I" | none
      guard (!before.contains '%' && !after.contains '%')
      return before ++ "postgres" ++ after
    | .call ["current_setting"] [.literal (.text "port")] => return "5432"
    | .concat a b => return (← commandText fuel a) ++ (← commandText fuel b)
    | _ => none

/-- Reparse a single bounded SQL string in its own SQL namespace. SPI does
not interpolate PL variables into EXECUTE. No server connection is made
when the wrapper or server itself cannot be found. -/
private def dynamicFailure (value : Advanced.Expr) : Option Failure := do
  let sql ← commandText 32 value
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains ';' && !sql.contains '\u0000')
  let parsed ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  match ← (Advanced.parse sql).toOption with
  | .explainCommand [.setting "analyze" .omitted] (.selectInto target q) =>
    guard (target.relation.database.isNone && target.relation.schema.isNone)
    let some (.noRelation n) := QueryLookup.refute? q | none
    return .lookup (.noRelation n)
  | .foreignDDL (.serverCreate n false none none wrapper _) =>
    guard (TableNamespace.idOK n && TableNamespace.idOK wrapper)
    return .wrapper wrapper
  | .databaseDDL ⟨"postgres",.owner (.named n)⟩ =>
    guard (TableNamespace.idOK n && !roleNames.contains n)
    return .role n
  | .foreignDDL (.serverAlter n none _) =>
    guard (TableNamespace.idOK n)
    return .server n
  | _ => none

def firstUse : Nat → Scope → PLProgram → Option Failure
  | 0, _, _ => none
  | fuel + 1, s, body => do
    match body with
    | .declared ds b _ => firstUse fuel (← enter s ds) b
    | .raiseMessage .notice message [] next =>
      guard (!message.contains '%')
      firstUse fuel s next
    | .assign n e _ | .selectInto [e] _ [n] none _ =>
      guard (s.writable n)
      expression s e
    | .perform e _ | .returnValue e _ => expression s e
    | .forQuery none [n] q _ _ =>
      guard (s.writable n && q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
      let .select sel := q.body | none
      let some (.rangeFunction (.call _ [.call path args]) _ [] false false) := sel.source | none
      missingCall s path args
    | .forRange none idx false (.literal (.int 1)) (.literal (.int hi)) none b next =>
      guard (0 < hi && hi ≤ 2147483647 && TableNamespace.idOK idx)
      let inside := {s with
        scalars := idx :: s.scalars, records := s.records.erase idx
        textBounds := s.textBounds.filter (·.1 != idx)}
      if let some failure := firstUse fuel inside b then return failure
      firstUse fuel (← textLoop s idx hi b) next
    | .executeSQL (.runtime value) [] .discard _ => dynamicFailure value
    | _ => none

/-- An unsupported invocation can be revisited only in a fresh cluster,
for an ordinary function with a fixed scalar input signature or a DO block. -/
def refute? (statement : Advanced.Statement) (reason : String) : Option SelectContract.Diagnostic := do
  guard (["function_signature", "named_function_signature", "cast_type", "plpgsql_row_type",
          "plpgsql_dynamic_sql"].contains reason)
  match statement with
  | .doBlock b => return (← firstUse 64 {} b).diagnostic
  | .routine r =>
    let .plpgsql b := r.body | none
    guard (r.schema.isNone && r.properties.isEmpty && r.defaults.isEmpty &&
      r.arguments.all (fun a => a.mode == .input) && (RoutineContract.triggerKind? r).isNone &&
      (r.result matches .scalar _ | .voidFunction))
    let ctx ← RoutineContract.plContext? r
    guard (ctx.rowResult.isNone && ctx.arguments.length == r.arguments.length +
      (r.arguments.filter (·.name.isSome)).length)
    return (← firstUse 64 {self := some r.name, scalars := ctx.entryLocals.map (·.name)} b).diagnostic
  | _ => none

/-- Syntactically closed scalar subqueries used for NOT NULL assignment.
Do not assume the value of a query with any FROM, predicate or offset. -/
private def intQuery (value : Advanced.Expr) : Advanced.Expr :=
  .scalarQuery {body := .select {items := [.expression (.cast value ⟨.int,[]⟩) none]}}

private def queryCall (s : Scope) (q : Advanced.Query) : Option Failure := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  let .select sel := q.body | none
  let some (.rangeFunction (.call path args) _ [] false false) := sel.source | none
  missingCall s path args

private def protectedError (s : Scope) (fixed : Option Name) (b : PLProgram) : Option String := do
  match b with
  | .perform (.binary .div (.literal (.int n)) (.literal (.int 0))) _ =>
    guard (n ≤ 2147483647)
    return "22012"
  | .assign n (.fieldSelect (.call path args) _) _ =>
    guard (s.writable n && (missingCall s path args).isSome)
    return "42883"
  | .assign n e _ =>
    guard (fixed == some n && e == intQuery .null)
    return "22004"
  | .intoRows q _ targets _ =>
    guard (targets.all s.writable && (queryCall s q).isSome)
    return "42883"
  | .perform (.call path args) _ =>
    guard (missingCall s path args).isSome
    return "42883"
  | _ => none

/-- A successful recovery must type-check the actual selected action.
The only normal exit here is a completely handled void function. -/
structure Recovery (ctx : Context) (locals : Locals) (state : String)
    (hs : PLHandlers) (next : PLProgram) where
  choice : Choice state hs
  typed : ValidProgram .basicV37 ctx.forHandler [] (handlerLocals locals) choice.action
  complete : alwaysReturns choice.action = true ∨ (ctx.needsReturn = false ∧ (next == .done) = true)

def recovery (ctx : Context) (locals : Locals) (state : String)
    (hs : PLHandlers) (next : PLProgram) : Option (Recovery ctx locals state hs next) := do
  let arm ← choose state hs
  match arm.action with
  | .returnValue (.literal (.int n)) .done =>
    guard (n ≤ 2147483647 && ctx.result == some .int32)
  | .returnValue (.column none n none) .done =>
    guard (["sqlerrm","sqlstate"].contains n && ctx.result == some .text)
  | .diagnostics true entries (.raiseMessage .notice _ args .done) =>
    guard (entries.all fun pair => (locals.find? (·.name == pair.1)).any
      (fun v => !v.constant && v.type.base == .text))
    guard (args.all fun
      | .column none n none => entries.any (·.1 == n)
      | .call ["replace"] [.column none n none,.literal (.text _),.literal (.text _)] =>
        entries.any (·.1 == n)
      | _ => false)
  | _ => none
  let valid ← (checkProgram .basicV37 ctx.forHandler 256 [] (handlerLocals locals) arm.action).toOption
  if h : alwaysReturns arm.action then return ⟨arm,valid.down,.inl h⟩
  if h : ctx.needsReturn = false ∧ (next == .done) = true then return ⟨arm,valid.down,.inr h⟩
  none

namespace MissingCallHandler

/-- A declarative match determines the first action returned by choose.
Consequently failure to select any arm excludes every matching action. -/
theorem selected {state : String} {hs : PLHandlers} {a : PLProgram}
    (hit : Selects state hs a) : (choose state hs).map (·.action) = some a := by
  induction hit with
  | last hit => simp [choose,hit]
  | first hit => simp [choose,hit]
  | later miss _ ih =>
    simp [choose,miss]
    cases h : choose _ _ <;> simp [h] at ih ⊢
    exact ih

/-- For a protected undefined-function error, pl_exec.c selects the first
matching arm after aborting the subtransaction. A fault in that arm exits
the block directly, without a second pass over its sibling alternatives. -/
inductive Escapes (hs : PLHandlers) : String → Prop where
  | unmatched (absent : ∀ a, ¬ Selects "42883" hs a) : Escapes hs "42883"
  | rethrow (arm : Selects "42883" hs (.rethrow .done)) : Escapes hs "42883"
  | divide (arm : Selects "42883" hs
        (.returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) .done))
      (fits : n ≤ 2147483647) : Escapes hs "22012"
  | perform (arm : Selects "42883" hs
        (.perform (.binary .div (.literal (.int n)) (.literal (.int 0))) next))
      (fits : n ≤ 2147483647) : Escapes hs "22012"

def certify? (hs : PLHandlers) : Option {code // Escapes hs code} :=
  match found : choose "42883" hs with
  | none => some ⟨"42883",.unmatched (by
      intro a hit
      have first := selected hit
      simp [found] at first)⟩
  | some arm =>
    match shape : arm.action with
    | .rethrow .done => some ⟨"42883",.rethrow (by rw [← shape]; exact arm.selected)⟩
    | .returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) .done =>
      if fits : n ≤ 2147483647 then
        some ⟨"22012",.divide (n := n) (by rw [← shape]; exact arm.selected) fits⟩
      else none
    | .perform (.binary .div (.literal (.int n)) (.literal (.int 0))) next =>
      if fits : n ≤ 2147483647 then
        some ⟨"22012",.perform (n := n) (next := next) (by rw [← shape]; exact arm.selected) fits⟩
      else none
    | _ => none

end MissingCallHandler

namespace ProtectedPrefix

inductive Outcome where
  | earlyReturn | zeroDivisor | quotient | absent | exception | rethrow
  | wideDivision | stateDivision | innerReturn | outerReturn | lookup

def Outcome.report : Outcome → Except SelectContract.Diagnostic String
  | .earlyReturn => .ok "An integer RETURN exits the protected block before the later call."
  | .zeroDivisor => .error ⟨"postgresql.22012",
      "The first protected operation divides by zero with no matching exception handler."⟩
  | .quotient => .ok "The selected exception handler returns an integer quotient with a nonzero divisor."
  | .absent => .error ⟨"postgresql.42883","The selected exception handler calls an absent function."⟩
  | .exception => .error ⟨"postgresql.P0001","The selected exception handler raises a plain exception."⟩
  | .rethrow => .error ⟨"postgresql.42883",
      "The selected exception handler emits a notice and rethrows the protected error."⟩
  | .wideDivision => .error ⟨"postgresql.22012",
      "The selected exception handler divides an int8 by int4 zero."⟩
  | .stateDivision => .error ⟨"postgresql.22012",
      "The selected exception handler divides by zero using the length of SQLSTATE."⟩
  | .innerReturn => .ok "The nested handler returns an integer after catching division by zero."
  | .outerReturn => .ok "The enclosing handler returns an integer after the inner handler rethrows."
  | .lookup => .error ⟨"postgresql.42883",
      "The protected call fails during lookup before its argument can run. The handler rethrows that error."⟩

/-- Literal typing and operator selection happen before integer division.
For int8/int4, division by zero also precedes the cast to the function's
int4 result. Neither derivation admits numeric operands. -/
theorem int4Division {n : Nat} (fits : n ≤ 2147483647) :
    SelectContract.ExprValid [] .empty (.binary .div (.literal (.int n)) (.literal (.int 0)))
      (some ⟨.int32,false⟩) [] :=
  .binary (ua := []) (ub := []) (.int fits) (.int (by decide)) rfl rfl

theorem int84Division {n : Nat} (fits : 2147483647 < n ∧ n ≤ 9223372036854775807) :
    SelectContract.ExprValid [] .empty (.binary .div (.literal (.int n)) (.literal (.int 0)))
      (some ⟨.int64,false⟩) [] :=
  .binary (ua := []) (ub := []) (.bigInt fits.1 fits.2) (.int (by decide)) rfl rfl

/-- Only a first matching handler with a checked terminal literal return
can complete one of the nested blocks below. -/
structure LiteralRecovery (ctx : Context) (locals : Locals) (state : String) (hs : PLHandlers) where
  value : Nat
  arm : Selects state hs (.returnValue (.literal (.int value)) .done)
  fits : value ≤ 2147483647
  typed : ValidProgram .basicV37 ctx.forHandler [] (handlerLocals locals)
    (.returnValue (.literal (.int value)) .done)

private def literalRecovery? (ctx : Context) (locals : Locals) (state : String) (hs : PLHandlers) :
    Option (LiteralRecovery ctx locals state hs) := do
  let arm ← choose state hs
  match shape : arm.action with
  | .returnValue (.literal (.int n)) .done =>
    if fits : n ≤ 2147483647 then
      let typed ← (checkProgram .basicV37 ctx.forHandler 256 [] (handlerLocals locals) arm.action).toOption
      return ⟨n,by rw [← shape]; exact arm.selected,fits,shape ▸ typed.down⟩
    none
  | _ => none

private def rethrow? (hs : PLHandlers) : Option (PLift (Selects "42883" hs (.rethrow .done))) := do
  let arm ← choose "42883" hs
  match shape : arm.action with
  | .rethrow .done => return ⟨by rw [← shape]; exact arm.selected⟩
  | _ => none

/-- The installed zero-argument function is visible alongside the initial
catalog. Exclude its name before reusing the initial lookup judgment. -/
def bindingError (s : Scope) (path : List Name) (arg : Advanced.Expr) : Option QueryLookup.Error :=
  if s.self = path.getLast? then none else QueryLookup.callFailure path [arg] false

structure RejectedCall (s : Scope) (path : List Name) (arg : Advanced.Expr) : Prop where
  typed : SelectContract.ExprValid [] .empty arg (some ⟨.int32,false⟩) []
  absent : ∃ n, bindingError s path arg = some (.noRoutine n)

/-- Parse analysis transforms the argument, then resolves the enclosing
call. The error is independent of any subsequent argument evaluation,
even when that evaluation would itself report 22012. -/
theorem RejectedCall.beforeEvaluation {s : Scope} {path : List Name} {arg : Advanced.Expr}
    (rejected : RejectedCall s path arg) {α : Type} (evaluate : Advanced.Expr → Except String α) :
    (match bindingError s path arg with
     | some error => Except.error error.code
     | none => evaluate arg) = Except.error "42883" := by
  obtain ⟨_,h⟩ := rejected.absent
  simp [h,QueryLookup.Error.code]

private def rejected? (s : Scope) (path : List Name) (arg : Advanced.Expr)
    (typed : SelectContract.ExprValid [] .empty arg (some ⟨.int32,false⟩) []) :
    Option (PLift (RejectedCall s path arg)) :=
  match h : bindingError s path arg with
  | some (.noRoutine n) => some ⟨⟨typed,n,h⟩⟩
  | _ => none

/-- The selected arm runs outside the failed subtransaction. A plain
exception uses P0001. A NOTICE followed by bare RAISE propagates the
original SQLSTATE. Neither fault can be handled by a sibling arm. -/
inductive Selected (s : Scope) (ctx : Context) (locals : Locals) (hs : PLHandlers) : Outcome → Prop where
  | quotient (arm : Selects "42883" hs
        (.returnValue (.binary .div (.literal (.int a)) (.literal (.int b))) .done))
      (bounds : a ≤ 2147483647 ∧ 0 < b ∧ b ≤ 2147483647)
      (checked : ValidProgram .basicV37 ctx.forHandler [] (handlerLocals locals)
        (.returnValue (.binary .div (.literal (.int a)) (.literal (.int b))) .done)) :
      Selected s ctx locals hs .quotient
  | absent (arm : Selects "42883" hs (.returnValue (.call [n] [.literal (.int i)]) .done))
      (missing : (missingCall s [n] [.literal (.int i)]).isSome = true) :
      Selected s ctx locals hs .absent
  | exception (arm : Selects "42883" hs (.raiseMessage .exception msg [] .done))
      (plain : msg.contains '%' = false) : Selected s ctx locals hs .exception
  | rethrow (arm : Selects "42883" hs (.raiseMessage .notice msg [] (.rethrow .done)))
      (plain : msg.contains '%' = false) : Selected s ctx locals hs .rethrow
  | wideDivision (arm : Selects "42883" hs
        (.returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) .done))
      (bounds : 2147483647 < n ∧ n ≤ 9223372036854775807)
      (typed : SelectContract.ExprValid [] .empty (.binary .div (.literal (.int n)) (.literal (.int 0)))
        (some ⟨.int64,false⟩) []) : Selected s ctx locals hs .wideDivision
  | stateDivision (arm : Selects "42883" hs
        (.returnValue (.binary .div (.literal (.int n))
          (.binary .sub (.call ["length"] [.column none "sqlstate" none]) (.literal (.int k)))) .done))
      (bounds : n ≤ 2147483647 ∧ k ≤ 2147483647)
      (zero : Int.ofNat "42883".length - Int.ofNat k = 0)
      (typed : ValidProgram .basicV37 ctx.forHandler [] (handlerLocals locals)
        (.returnValue (.binary .div (.literal (.int n))
          (.binary .sub (.call ["length"] [.column none "sqlstate" none]) (.literal (.int k)))) .done)) :
      Selected s ctx locals hs .stateDivision
  | innerReturn (arm : Selects "42883" hs
        (.handled [] (.returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) .done) inner .done))
      (known : knownHandlers inner = true)
      (typed : SelectContract.ExprValid [] .empty (.binary .div (.literal (.int n)) (.literal (.int 0)))
        (some ⟨.int32,false⟩) [])
      (caught : LiteralRecovery ctx.forHandler (handlerLocals locals) "22012" inner) :
      Selected s ctx locals hs .innerReturn

private def selected? (s : Scope) (ctx : Context) (locals : Locals) (hs : PLHandlers) :
    Option {out // Selected s ctx locals hs out} := do
  let arm ← choose "42883" hs
  match shape : arm.action with
  | .returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) .done =>
    if fits : 2147483647 < n ∧ n ≤ 9223372036854775807 then
      return ⟨.wideDivision,.wideDivision (n := n)
        (by rw [← shape]; exact arm.selected) fits (int84Division fits)⟩
    none
  | .returnValue (.binary .div (.literal (.int n))
      (.binary .sub (.call ["length"] [.column none "sqlstate" none]) (.literal (.int k)))) .done =>
    -- The read-only text local is the SQLSTATE of this selected arm.
    -- Its decimal digits are all single characters. Use signed subtraction.
    if fits : n ≤ 2147483647 ∧ k ≤ 2147483647 then
      if zero : Int.ofNat "42883".length - Int.ofNat k = 0 then
        let typed ← (checkProgram .basicV37 ctx.forHandler 256 [] (handlerLocals locals) arm.action).toOption
        return ⟨.stateDivision,.stateDivision (n := n) (k := k)
          (by rw [← shape]; exact arm.selected) fits zero (shape ▸ typed.down)⟩
    none
  | .handled [] (.returnValue (.binary .div (.literal (.int n)) (.literal (.int 0))) .done) inner .done =>
    if known : knownHandlers inner then
      if fits : n ≤ 2147483647 then
        let caught ← literalRecovery? ctx.forHandler (handlerLocals locals) "22012" inner
        return ⟨.innerReturn,.innerReturn (n := n) (inner := inner)
          (by rw [← shape]; exact arm.selected) known (int4Division fits) caught⟩
    none
  | .returnValue (.binary .div (.literal (.int a)) (.literal (.int b))) .done =>
    if fits : a ≤ 2147483647 ∧ 0 < b ∧ b ≤ 2147483647 then
      let checked ← (checkProgram .basicV37 ctx.forHandler 256 [] (handlerLocals locals) arm.action).toOption
      return ⟨.quotient,.quotient (a := a) (b := b)
        (by rw [← shape]; exact arm.selected) fits (shape ▸ checked.down)⟩
    none
  | .returnValue (.call [n] [.literal (.int i)]) .done =>
    if bad : (missingCall s [n] [.literal (.int i)]).isSome then
      return ⟨.absent,.absent (n := n) (i := i) (by rw [← shape]; exact arm.selected) bad⟩
    none
  | .raiseMessage .exception msg [] .done =>
    if plain : msg.contains '%' = false then
      return ⟨.exception,.exception (msg := msg) (by rw [← shape]; exact arm.selected) plain⟩
    none
  | .raiseMessage .notice msg [] (.rethrow .done) =>
    if plain : msg.contains '%' = false then
      return ⟨.rethrow,.rethrow (msg := msg) (by rw [← shape]; exact arm.selected) plain⟩
    none
  | _ => none

/-- The first definite exit prevents any later statement from running.
For a division fault, exclude every handler for that SQLSTATE rather
than consulting handlers for an unreachable call. -/
inductive First (s : Scope) (ctx : Context) (locals : Locals) (hs : PLHandlers) :
    PLProgram → Outcome → Prop where
  | early (fits : n ≤ 2147483647)
      (typed : ValidProgram .basicV37 ctx [] locals (.returnValue (.literal (.int n)) .done)) :
      First s ctx locals hs (.returnValue (.literal (.int n)) tail) .earlyReturn
  | divide (fits : n ≤ 2147483647) (escapes : ∀ a, ¬ Selects "22012" hs a) :
      First s ctx locals hs (.perform (.binary .div (.literal (.int n)) (.literal (.int 0))) tail) .zeroDivisor
  | caught (missing : (missingCall s [n] [.literal (.int i)]).isSome = true)
      (arm : Selected s ctx locals hs out) :
      First s ctx locals hs (.perform (.call [n] [.literal (.int i)]) tail) out
  | outerReturn (missing : (missingCall s [n] [.literal (.int i)]).isSome = true)
      (known : knownHandlers inner = true) (propagates : Selects "42883" inner (.rethrow .done))
      (caught : LiteralRecovery ctx locals "42883" hs) :
      First s ctx locals hs (.handled [] (.perform (.call [n] [.literal (.int i)]) tail) inner .done) .outerReturn
  | lookup (rejected : RejectedCall s path arg) (propagates : Selects "42883" hs (.rethrow .done)) :
      First s ctx locals hs (.perform (.call path [arg]) tail) .lookup

def certify? (s : Scope) (ctx : Context) (locals : Locals) (hs : PLHandlers) :
    (action : PLProgram) → Option {out // First s ctx locals hs action out}
  | .returnValue (.literal (.int n)) (.perform (.call [name] [.literal (.int i)]) .done) => do
    guard (missingCall s [name] [.literal (.int i)]).isSome
    if fits : n ≤ 2147483647 then
      let typed ← (checkProgram .basicV37 ctx 256 [] locals (.returnValue (.literal (.int n)) .done)).toOption
      return ⟨.earlyReturn,.early fits typed.down⟩
    none
  | .perform (.binary .div (.literal (.int n)) (.literal (.int 0)))
      (.perform (.call [name] [.literal (.int i)]) (.returnValue (.literal (.int _)) .done)) => do
    guard (missingCall s [name] [.literal (.int i)]).isSome
    if fits : n ≤ 2147483647 then
      match found : choose "22012" hs with
      | none => return ⟨.zeroDivisor,.divide fits (by
          intro a hit
          have h := MissingCallHandler.selected hit
          simp [found] at h)⟩
      | some _ => none
    else none
  | .perform (.call [n] [.literal (.int i)]) (.returnValue (.literal (.int _)) .done) => do
    if bad : (missingCall s [n] [.literal (.int i)]).isSome then
      let arm ← selected? s ctx locals hs
      return ⟨arm.val,.caught bad arm.property⟩
    none
  | .handled [] (.perform (.call [n] [.literal (.int i)])
      (.returnValue (.literal (.int _)) .done)) inner .done => do
    if bad : (missingCall s [n] [.literal (.int i)]).isSome then
      if known : knownHandlers inner then
        let propagates ← rethrow? inner
        let caught ← literalRecovery? ctx locals "42883" hs
        return ⟨.outerReturn,.outerReturn bad known propagates.down caught⟩
    none
  | .perform (.call [n] [.binary .div (.literal (.int i)) (.literal (.int 0))])
      (.returnValue (.literal (.int _)) .done) => do
    if fits : i ≤ 2147483647 then
      let rejected ← rejected? s [n] _ (int4Division fits)
      return ⟨.lookup,.lookup rejected.down (← rethrow? hs).down⟩
    none
  | .perform (.call ["public",n] [.literal (.int i)]) (.returnValue (.literal (.int _)) .done) => do
    if fits : i ≤ 2147483647 then
      let rejected ← rejected? s ["public",n] (.literal (.int i)) (.int fits)
      return ⟨.lookup,.lookup rejected.down (← rethrow? hs).down⟩
    none
  | _ => none

end ProtectedPrefix

private def handled (r : Routine) (b : PLProgram) : Option (Except SelectContract.Diagnostic String) := do
  guard ((RoutineContract.triggerKind? r).isNone && r.defaults.isEmpty && r.schema.isNone && r.properties.all
    (fun p => p matches .volatility "immutable" | .volatility "volatile" | .volatility "stable"))
  let ctx ← RoutineContract.plContext? r
  let (ds,action,hs,next) ← match b with
    | .handled ds a hs n => some (ds,a,hs,n)
    | .declared ds (.handled [] a hs n) .done => some (ds,a,hs,n)
    | _ => none
  guard (knownHandlers hs)
  let mut locals := ctx.entryLocals
  let mut fixed := none
  let mut names : List Name := []
  for d in ds do
    let .scalar decl := d | none
    guard (TableNamespace.idOK decl.name && !decl.name.startsWith "$" &&
      !names.contains decl.name && !decl.constant && decl.type.modifiers.isEmpty)
    let ty ← localScalarType decl.type
    if decl.notNull then
      guard (ty == .int32 && fixed.isNone && !["sqlerrm","sqlstate"].contains decl.name)
      let some (.literal (.int n)) := decl.initializer | none
      guard (n ≤ 2147483647)
      fixed := some decl.name
    else guard decl.initializer.isNone
    names := decl.name :: names
    locals := bindLocal locals decl ty
  let s : Scope := {self := some r.name, scalars := locals.map (·.name)}
  if (b matches .handled [] _ _ .done) && r.arguments.isEmpty && r.properties.isEmpty &&
      r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.result == .scalar ⟨.int,[]⟩ &&
      ctx.result == some .int32 then
    if let some proof := ProtectedPrefix.certify? s ctx locals hs action then
      return proof.val.report
  let state ← protectedError s fixed action
  -- Only a top-level protected block with a proved first missing call
  -- supplies this 42883. No enclosing exception handler can intercept it.
  if state == "42883" && (action matches .perform (.call ..) _) && ds.isEmpty &&
      r.arguments.isEmpty && r.properties.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
      (r.result matches .scalar _) && ctx.result == some .int32 then
    if let some failure := MissingCallHandler.certify? hs then
      return .error ⟨"postgresql." ++ failure.val, if failure.val == "22012" then
        "The first matching exception handler divides by zero."
        else "The protected undefined-function error leaves the exception block."⟩
  let arm ← choose state hs
  if let .assign n (.column none "sqlerrm" none) (.intoRows q _ targets _) := arm.action then
    -- A retry from the handler is outside the protected subtransaction.
    let bound := handlerLocals locals
    guard ((bound.find? (·.name == n)).any (fun v => !v.constant && v.type.base == .text))
    guard (targets.all s.writable)
    return .error (← queryCall s q).diagnostic
  if let .assign n e .done := arm.action then
    -- The declaration must outlive the protected block. Reduce only the
    -- exact one-row query above to its non-null integer before checking
    -- both the assignment and the continuation in their respective scopes.
    let .declared .. := b | none
    guard (state == "22004" && fixed == some n && ctx.result == some .int32 &&
      next == .returnValue (.column none n none) .done)
    let .scalarQuery q := e | none
    let .select sel := q.body | none
    let [.expression (.cast (.literal (.int i)) _) _] := sel.items | none
    guard (i ≤ 2147483647 && e == intQuery (.literal (.int i)))
    let _ ← (checkProgram .basicV37 ctx.forHandler 256 [] (handlerLocals locals)
      (.assign n (.literal (.int i)) .done)).toOption
    let _ ← (checkProgram .basicV37 ctx 256 [] locals next).toOption
    return .ok "The handler assigns a nonnull integer before returning the local."
  let _ ← recovery ctx locals state hs next
  return .ok s!"The first protected operation raises {state}. Its selected handler determines the result."

private def materializedNames : PLProgram → Option (List Name)
  | .done => some []
  | .sqlStatement (.materialization (.create true false none n [] q _)) next => do
    guard (!catalogNames.contains n && !relationNames.contains n && TableNamespace.idOK n)
    let .select sel := q.body | none
    let [.expression (.literal (.int i)) (some col)] := sel.items | none
    guard (i ≤ 2147483647 && q == ({body := .select {items := [.expression (.literal (.int i)) (some col)]}} : Advanced.Query))
    return n :: (← materializedNames next)
  | _ => none

private def materialization (r : Routine) (b : PLProgram) : Option String := do
  let names ← materializedNames b
  guard (!names.isEmpty && r.result == .voidFunction && r.arguments.isEmpty && r.properties.isEmpty)
  let state : MaterializationContract.State :=
    {actor := "sqlean_test", superuser := true, ownedRoles := [], schemas := ["public","pg_catalog"]
     usableSchemas := ["public","pg_catalog"], createSchemas := ["public"], creationSchema := some "public"
     searchPath := ["pg_catalog","public"], closedNames := names, otherRelations := [], types := [], stores := []}
  let _ ← (RoutineContract.check .basicV37 [] r 1024 {materialization := some state}).toOption
  return "The bootstrap owner can create the checked materialized views in the empty public schema."

private def ioControl (b : PLProgram) : Option String := do
  let cmd ← match b with
    | .handled [] (.sqlStatement (.setting cmd) .done) (.last [.named "invalid_parameter_value"] .done) .done
    | .sqlStatement (.setting cmd) .done => some cmd
    | _ => none
  guard (ioSetting cmd)
  let s ← InitialCatalog.settings cmd
  let _ ← (PLpgSQL.check .basicV37 1024 b [] {settings := some {s with phase := "active"}}).toOption
  return "The SET runs inside the active command transaction with stock prefetch support."

/-- Reparse dynamic text without substituting PL variables. A single trailing
terminator is harmless. Never accept multiple commands or ignored suffixes. -/
private def singleCommand (sql : String) : Option Advanced.Statement := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains '\u0000')
  let parsed ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  (Advanced.parse sql).toOption

private def singletonSelect (e : Advanced.Expr) : Advanced.Query :=
  {body := .select {items := [.expression e none]}}

/-- pg_database has a unique row for current_database(). On a fresh libc
C/C cluster both strings are C, including the ELSE arm for a non-ICU database. -/
private def databaseLocale (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  let [.expression item none] := s.items | return false
  let column := fun n => Advanced.Expr.column none n none
  let choice := Advanced.Expr.caseExpr none
    [(.binary .eq (column "datlocprovider") (.literal (.text "i")),column "daticulocale")]
    (some (column "datcollate"))
  let expected : Advanced.Query := {body := .select {
    items := [.expression item none], source := some (.table "pg_database" none [] none)
    whereClause := some (.binary .eq (column "datname") (.call ["current_database"] [])) }}
  return q == expected && [choice,column "datcollate",column "datctype"].contains item

private def localeText : Nat → Advanced.Expr → Option String
  | 0,_ => none
  | fuel+1,e => do
    match e with
    | .literal (.text x) => return x
    | .concat a b => return (← localeText fuel a) ++ (← localeText fuel b)
    | .call ["quote_literal"] [.scalarQuery q] =>
      guard (databaseLocale q)
      return "'C'"
    | _ => none

/-- Fresh collation identity and ICU's version are existential here. Neither
is read by the block. The observer checks the allocated row and verifies the
library version against pg_collation_actual_version on the running server. -/
private def createLocale (b : PLProgram) : Option String := do
  let .executeSQL (.runtime e) [] .discard .done := b | none
  let sql ← localeText 32 e
  let .createCollation cmd ← singleCommand sql | none
  let [name] := cmd.name | none
  let .options opts := cmd.source | none
  guard (opts.all fun o => ["provider","locale","lc_collate","lc_ctype"].contains o.name)
  let catalog : CollationDefinitionContract.State :=
    {names := ⟨"postgres","sqlean_test",true,["pg_catalog","public"],["pg_catalog","public"],
               ["public"],["pg_catalog","public"],some "public"⟩
     encoding := "UTF8", closedNames := [name], rows := [], fresh := [16384]
     providers := [⟨"i",none,none,some "C",none,some "C",none,true,none⟩]}
  let cert ← (CollationDefinitionContract.check (some catalog) cmd 256).toOption
  let [row] := cert.after.rows | none
  guard (row.schema == "public" && row.name == name && row.locale.deterministic)
  return "The UTF8 database uses libc C/C. The stock server loads the selected C locale and allocates a fresh public collation."

/-- A one-dimensional explicit integer array literal has inclusive bounds.
Reject an extension only after validating all written values and proving
that the required number of slots exceeds the signed 32-bit limit. -/
private def arrayOverflow (b : PLProgram) : Option SelectContract.Diagnostic := do
  let .declared [.scalar decl] (.assign dest (.cast (.literal (.text input)) ty)
      (.assignSubscript target none [.index (.literal (.int idx))] (.literal (.int value)) .done)) .done := b | none
  guard (decl == ({name := dest, type := ⟨.array .int,[]⟩} : PLLocalDecl) && ty == decl.type &&
    target == dest && idx ≤ 2147483647 && value ≤ 2147483647)
  let [dims,items] := input.splitOn "]={" | none
  let [first,last] := (dims.drop 1).toString.splitOn ":" | none
  let lo ← first.toInt?
  let hi ← last.toInt?
  let values := (items.dropEnd 1).toString.splitOn ","
  guard (input.startsWith "[" && items.endsWith "}" && first == toString lo && last == toString hi &&
    -2147483648 ≤ lo && lo ≤ hi && hi < 2147483647 && hi - lo + 1 == Int.ofNat values.length &&
    values.length ≤ 1024 && values.all (fun n => n.toNat?.any (fun i => i ≤ 2147483647 && n == toString i)))
  guard (Int.ofNat idx - lo + 1 > 2147483647)
  return ⟨"postgresql.54000","Extending the one-dimensional array exceeds PostgreSQL's size limit."⟩

private def innerDivision (b : PLProgram) : Option String := do
  let .forRange none idx false (.literal (.int first)) (.literal (.int last)) none
      (.handled [] (.executeSQL (.runtime (.literal (.text sql))) [] .discard .done) hs .done) .done := b | none
  guard (TableNamespace.idOK idx && first ≤ last && last ≤ 2147483647 && last - first < 64)
  let .doBlock inner ← singleCommand sql | none
  let .declared [.scalar d] (.assign dest (.binary .div (.literal (.int dividend))
      (.column none divisor none)) .done) .done := inner | none
  guard (d == ({name := dest,type := ⟨.int,[]⟩,initializer := some (.literal (.int 0))} : PLLocalDecl) &&
    dest == divisor && dividend ≤ 2147483647 && knownHandlers hs)
  let chosen ← choose "22012" hs
  let .raiseMessage .notice msg [] .done := chosen.action | none
  guard (!msg.contains '%')
  let _ ← (PLpgSQL.check .basicV37 256 chosen.action).toOption
  return "Each loop iteration creates a new zero-valued local. Division raises 22012 and the selected handler emits a notice."

/-- The function's SET starts a GUC nesting level. A body SET LOCAL is
restored on return, whereas a plain SET persists in the calling transaction.
The transition for each write supplies its own type and range checks. -/
private def memorySetting (r : Routine) (b : PLProgram) : Option String := do
  let [.config (.set "work_mem" (some initial))] := r.properties | none
  guard (r.arguments == [⟨none,⟨.int,[]⟩,.input⟩] && r.result == .scalar ⟨.text,[]⟩)
  let .sqlStatement (.setting cmd) tail := b | none
  let .assign scope ["work_mem"] (.values [_]) := cmd | none
  let header := GucCommand.assign .localScope ["work_mem"] (.values [.text initial])
  let start ← InitialCatalog.settings header
  let enter ← (SessionGucContract.check {start with phase := "active"} header).toOption
  let update ← (SessionGucContract.check enter.output.state cmd).toOption
  let getter ← (SessionGucContract.check update.output.state (.show "work_mem")).toOption
  let [[some display]] := getter.output.rows | none
  let expected := PLProgram.returnValue (.call ["current_setting"] [.literal (.text "work_mem")]) .done
  let ctx ← RoutineContract.plContext? {r with properties := []}
  if tail != expected then
    let .perform (.binary .div (.literal (.int 1)) (.parameter (.numbered 1))) next := tail | none
    guard (next == expected)
    let _ ← (checkProgram .basicV37 ctx 256 [] ctx.entryLocals
      (.perform (.binary .div (.literal (.int 1)) (.parameter (.numbered 1))) .done)).toOption
  let _ ← (checkProgram .basicV37 ctx 256 [] ctx.entryLocals
    (.returnValue (.literal (.text display)) .done)).toOption
  let effect := if scope == .localScope then "restored to the caller's value" else "retained in the calling transaction"
  return s!"On normal return work_mem reads {display} and is {effect}. Arithmetic remains subject to run-time input errors."

def lexicalRoutine (r : Routine) (b : PLProgram) : Option String := do
  guard (r.properties.isEmpty)
  match b with
  | .declared [.scalar d] (.diagnostics false [(dest,.routineOid)]
        (.returnValue (.column none n none) .done)) .done =>
    let oid : DataType := ⟨.named none "regprocedure",[]⟩
    guard (r.arguments == [⟨none,⟨.text,[]⟩,.input⟩] && r.result == .scalar oid &&
      d == ({name := dest,type := oid} : PLLocalDecl) && n == dest && !dest.startsWith "$")
    return "PG_ROUTINE_OID identifies the freshly registered routine and assigns its OID to a regprocedure local."
  | .declared [.scalar d] (.assign dest (.binary .mul (.column none n none) (.literal (.int m)))
        (.routineComment c (.returnValue (.column none value none) .done))) .done =>
    let some (.literal (.int i)) := d.initializer | none
    guard (r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩ && dest == n && value == n &&
      d == ({name := n,type := ⟨.int,[]⟩,initializer := some (.literal (.int i))} : PLLocalDecl) &&
      i ≤ 2147483647 && m ≤ 2147483647 && i*m ≤ 2147483647 && !n.startsWith "$" &&
      c.kind == .function && c.path == [r.name] && c.arguments == some [] && c.ordered.isNone)
    let ctx ← RoutineContract.plContext? r
    let _ ← (checkProgram .basicV37 ctx 256 [] ctx.entryLocals (.declared [.scalar d]
      (.assign n (.binary .mul (.column none n none) (.literal (.int m)))
        (.returnValue (.column none n none) .done)) .done)).toOption
    return "The bootstrap owner comments on the newly created zero-argument function. The local remains an integer."
  | _ => none

private def constantCommand (r : Routine) (b : PLProgram) : Option String := do
  guard (r.arguments.isEmpty &&
    (r.result == .scalar ⟨.bool,[]⟩ || r.result == .scalar ⟨.named none "bool",[]⟩))
  let .executeSQL command [] .discard (.returnValue (.literal (.bool _)) .done) := b | none
  match command with
  | .template (.query q) =>
    guard (q == singletonSelect (.call ["txid_current"] []) &&
      r.properties.all (fun p => p matches .volatility "immutable" | .volatility "stable" | .volatility "volatile"))
    return "SPI plans a read-only SELECT of the stock txid_current() in a writable primary transaction."
  | .runtime (.literal (.text sql)) =>
    guard (r.properties.isEmpty)
    let .objectRemoval ⟨.relations .index false [[n]],true,false⟩ ← singleCommand sql | none
    guard (TableNamespace.idOK n && !relationNames.contains n)
    return "The index lookup is empty and IF EXISTS skips the drop."
  | _ => none

private def temporaryInsert (r : Routine) (b : PLProgram) : Option SelectContract.Diagnostic := do
  guard (r.properties.isEmpty && r.arguments.isEmpty)
  let .sqlStatement (.table (.create t)) (.mutation (.insert insert) none _) := b | none
  let [col] := t.columns | none
  guard (t == ({name := t.name,columns := [col],options := {persistence := .temporary}} : CreateTable) &&
    col == ({name := col.name,type := ⟨.named none "float8",[]⟩} : Advanced.Column) &&
    TableNamespace.idOK t.name && TableNamespace.idOK col.name &&
    !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains col.name)
  let .query q := insert.source | none
  let .select s := q.body | none
  let [.expression (.call [f] [.decimal value]) none] := s.items | none
  guard (value == "0.0" && q == singletonSelect (.call [f] [.decimal value]) &&
    insert == ({table := t.name,source := .query q} : Insert) && f != t.name && f != r.name &&
    TableNamespace.idOK f && !routineNames.contains f && !catalogNames.contains f)
  return (Failure.lookup (.noRoutine f)).diagnostic

private def extendedRoutine (r : Routine) (b : PLProgram) (reason : String) :
    Option (Except SelectContract.Diagnostic String) := do
  guard (r.schema.isNone && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  match reason with
  | "routine_property" => return .ok (← memorySetting r b)
  | "routine_plpgsql_arguments" | "object_address.catalog" => return .ok (← lexicalRoutine r b)
  | "nonvolatile_function_body" | "plpgsql_dynamic_sql" => return .ok (← constantCommand r b)
  | "ddl_shape" => return .error (← temporaryInsert r b)
  | _ => none

/-- A sufficient row descriptor for a field-only trigger. This is a witness,
not an assertion about any existing table. The final checker verifies the whole
program against these exact columns, including both arms, types and returns. -/
private def fieldRefs : Nat → Advanced.Expr → Option (List Name)
  | 0, _ => none
  | fuel + 1, e => do
    match e with
    | .column (some image) n none =>
      guard (["old","new"].contains image)
      return [n]
    | .literal _ | .column none _ none => return []
    | .binary _ x y | .concat x y => return (← fieldRefs fuel x) ++ (← fieldRefs fuel y)
    | .cast x ⟨.text,[]⟩ | .isNull x _ => fieldRefs fuel x
    | .inList x xs =>
      guard (xs.all fun a => a matches .literal (.text _))
      fieldRefs fuel x
    | _ => none

private def fieldUses : Nat → PLProgram → Option (List (Name × TypeName))
  | 0, _ => none
  | fuel + 1, b => do
    match b with
    | .done | .returnValue .null .done => return []
    | .returnValue (.column none image none) .done =>
      guard (["old","new"].contains image)
      return []
    | .declared [.recordVar n] body .done =>
      guard (!["old","new"].contains n)
      fieldUses fuel body
    | .assignField "new" n e next =>
      let ty ← match e with
        | .literal (.text _) | .concat .. | .cast _ ⟨.text,[]⟩ => some TypeName.text
        | .literal (.int _) | .binary .add .. | .binary .mul .. => some TypeName.int
        | _ => none
      return ((n :: (← fieldRefs 32 e)).map (·,ty)) ++ (← fieldUses fuel next)
    | .raiseMessage .notice _ args next =>
      let refs ← args.mapM (fieldRefs 32)
      return (refs.flatten.map (·,TypeName.int)) ++ (← fieldUses fuel next)
    | .branch cond yes no next =>
      let refs ← fieldRefs 32 cond
      let arms := (← fieldUses fuel yes) ++ (← fieldUses fuel no) ++ (← fieldUses fuel next)
      -- Let the assignments determine types before choosing a witness for
      -- fields that occur only in a predicate.
      return arms ++ ((refs.filter fun n => (arms.lookup n).isNone).map (·,TypeName.int))
    | _ => none

private def probeSite : RoutineContract.TriggerSite :=
  {schema := "public", table := "probe", timing := "before", operation := "insert", rowLevel := true}

private def probeTable (columns : List Advanced.Column) : CatalogTable :=
  {schema := some probeSite.schema, name := probeSite.table, columns}

/-- The firing-site contract is parameterized by the actual list of nullable
columns. Any supplied catalog takes the explicit invocation path instead. -/
structure FieldFiring (r : Routine) where
  columns : List Advanced.Column
  checked : RoutineContract.TriggerCertificate .basicV37 [probeTable columns] r probeSite

private def fieldFiring (r : Routine) (b : PLProgram) : Option (FieldFiring r) := do
  let uses ← fieldUses 64 b
  let names := (uses.map Prod.fst).eraseDups
  guard (!names.isEmpty && names.length ≤ 32)
  let cols ← names.mapM fun n => do
    guard (TableNamespace.idOK n && !n.contains '"' &&
      !["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n)
    let ty ← uses.lookup n
    guard (uses.all fun pair => pair.1 != n || pair.2 == ty)
    return ({name := n, type := ⟨ty,[]⟩} : Advanced.Column)
  let certificate ← (RoutineContract.checkTrigger .basicV37 [probeTable cols] r probeSite).toOption
  return ⟨cols,certificate⟩

private def FieldFiring.condition {r : Routine} (proof : FieldFiring r) : String := Id.run do
  let description := proof.columns.map fun c =>
    "\"" ++ c.name ++ "\" " ++ (if c.type.name == .int then "integer" else "text")
  return "BEFORE INSERT FOR EACH ROW on public.probe with exactly these nullable columns (" ++
    String.intercalate ", " description ++ "). Value-dependent arithmetic and size limits apply at execution."

/-- A fresh, unrelated firing table cannot satisfy a missing lookup. Explicit
sites, transition tables and caller-supplied relations bypass this rule. -/
private def absentTarget (name : Name) : Option SelectContract.Diagnostic := do
  guard (TableNamespace.idOK name && !name.contains '.' && name != probeSite.table && !relationNames.contains name)
  return (Failure.lookup (.noRelation name)).diagnostic

private def triggerDDL (b : PLProgram) : Option SelectContract.Diagnostic := do
  match b with
  | .sqlStatement (.key k) _ =>
    guard (k.table.schema.isNone)
    absentTarget k.table.name
  | .sqlStatement (.index idx) _ =>
    guard (idx.schema.isNone && !idx.concurrently)
    absentTarget idx.table
  | .executeSQL (.runtime (.literal (.text sql))) [] .discard next =>
    let .createTable t ← singleCommand sql | none
    guard (TableNamespace.idOK t.name && t.schema.isNone && t.name != probeSite.table &&
      !relationNames.contains t.name && !catalogNames.contains t.name)
    if let .partition ⟨none,parent⟩ (.list [.literal (.int i)]) := t.options.origin then
      guard (i ≤ 2147483647 && parent != t.name &&
        t == ({name := t.name,columns := [],options := {origin := t.options.origin}} : CreateTable))
      return ← absentTarget parent
    let [col] := t.columns | none
    guard (t == ({name := t.name,columns := [col]} : CreateTable) &&
      col == ({name := col.name,type := ⟨.int,[]⟩} : Advanced.Column) &&
      TableNamespace.idOK col.name && !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains col.name)
    let .executeSQL (.runtime (.literal (.text second))) [] .discard _ := next | none
    let .relationAlteration ⟨.table,.relation false .descendants ⟨[parent],[]⟩
      [.attach ⟨[part],[]⟩ (some (.ordinary (.list [.literal (.int i)])))]⟩ ← singleCommand second | none
    guard (i ≤ 2147483647 && part == t.name && parent != part)
    absentTarget parent
  | .declared ds (.assign n (.literal (.text _))
      (.forExecute none [dest] (.runtime (.literal (.text sql))) [] _ _)) .done =>
    let scope ← enter {} ds
    guard (scope.scalars.contains n && scope.scalars.contains dest &&
      ds.all (fun d => d matches .scalar {type := ⟨.text,[]⟩, initializer := none, ..}))
    let .explain options q ← singleCommand sql | none
    guard (options == [.setting "timing" (.text "off"), .setting "costs" (.text "off"),
      .setting "verbose" (.text "on")])
    let some (.noRelation name) := QueryLookup.refute? q | none
    absentTarget name
  | _ => none

/-- Project only the referenced, representable OUT fields of the built-in
event SRFs. No whole-record read can use this projection, in particular
the internal pg_ddl_command value is not coerced to text. -/
private def eventNotice (r : Routine) (b : PLProgram) : Option String := do
  guard (r.arguments.isEmpty && r.properties.isEmpty)
  let .declared [.recordVar n] (.forQuery none [target] q body .done) .done := b | none
  let .select s := q.body | none
  let some (.rangeFunction (.call [f] []) none [] false false) := s.source | none
  guard (n == target && n != "found" && TableNamespace.idOK n &&
    q == ({body := .select {items := [.all none none], source := s.source}} : Advanced.Query))
  let drop := f == "pg_event_trigger_dropped_objects"
  guard (drop || f == "pg_event_trigger_ddl_commands")
  let col := fun (name : Name) (ty : SelectContract.ScalarType) =>
    ({name, type := ⟨ty,true⟩} : SelectContract.OutputColumn)
  let fields := if drop then
      ["original","normal","is_temporary"].map (col · .bool) ++
      ["object_type","schema_name","object_name","object_identity"].map (col · .text) ++
      ["address_names","address_args"].map (col · (.array .text))
    else ["command_tag","object_type","schema_name","object_identity"].map (col · .text) ++
      [col "in_extension" .bool]
  let message ← match body with
    | .branch cond (.transfer true none none .done) .done tail => do
      guard (drop && cond == .binary .and (.unary .not (.column (some n) "normal" none))
        (.unary .not (.column (some n) "original" none)))
      pure tail
    | _ => some body
  let .raiseMessage .notice _ args .done := message | none
  guard (args.all fun
    | .column (some recName) field none => recName == n && fields.any (·.name == field)
    | _ => false)
  let ctx ← RoutineContract.plContext? r
  let _ ← (checkProgram .basicV37 (ctx.withRecord n fields) 256 [none] ctx.entryLocals body).toOption
  let evt := if drop then "sql_drop" else "ddl_command_end"
  return s!"A {evt} event trigger firing supplies the {f}() result fields used by the record loop."

/-- An invocation is judged only at a concrete call or row supplied by the
caller. The condition is part of both positive and negative reports. -/
private structure Entry where
  condition : String
  result : Except SelectContract.Diagnostic String

private def simpleNames (ns : List Name) :=
  ns.Nodup && ns.all (fun n => TableNamespace.idOK n && !n.contains '"' && !n.startsWith "$" &&
    !["tableoid","ctid","xmin","xmax","cmin","cmax","old","new","found","tg_op"].contains n)

/-- The initial-catalog integer INSERT witness includes the concrete
value of each incoming field. An arbitrary supplied firing uses its
own trigger images instead. -/
private def probeInteger : Nat := 2

private def rowEntry (op : String) (ns : List Name) (ty : String)
    (outcome : Except SelectContract.Diagnostic String) : Option Entry := do
  guard (simpleNames ns && !ns.isEmpty)
  let fields := String.intercalate ", " (ns.map fun n => "\"" ++ n ++ "\" " ++ ty)
  let values := if op == "UPDATE" then "Each OLD field is 1 and each NEW field is 2."
    else if op == "DELETE" then "Each OLD field is 1."
    else if ty == "text" then "Each NEW field is 'bb'."
    else if ty == "date" then "Each NEW field is DATE '2006-02-10'."
    else "Each NEW field is " ++ toString probeInteger ++ "."
  return ⟨"Trigger t BEFORE " ++ op ++ " FOR EACH ROW on a fresh public.probe(" ++ fields ++
    "), without trigger arguments, other triggers or transition tables. " ++ values, outcome⟩

private def changedField : Advanced.Expr → Option Name
  | .binary .ne (.column (some a) x none) (.column (some b) y none) =>
    if x == y && ((a == "old" && b == "new") || (a == "new" && b == "old")) then some x else none
  | _ => none

/-- No expression on the unreachable tail of the selected arm is evaluated.
UPDATE and DELETE open the target before transforming other expressions. -/
private def branchTarget : PLProgram → Option SelectContract.Diagnostic
  | .mutation (.update u) none _ => do guard u.schema.isNone; absentTarget u.table
  | .mutation (.delete d) none _ => do guard d.schema.isNone; absentTarget d.table
  | .mutation (.insert i) none _ => do guard i.schema.isNone; absentTarget i.table
  | _ => none

private def changedRow (cond : Advanced.Expr) (yes : PLProgram) : Option Entry := do
  let ns ← match cond with
    | .binary .or x y => do pure [← changedField x, ← changedField y]
    | _ => do pure [← changedField cond]
  if let .assignField "new" dest (.column (some "new") src none) next := yes then
    guard (ns.contains src)
    return ← rowEntry "UPDATE" (ns ++ [dest]) "integer" (.error (← branchTarget next))
  rowEntry "UPDATE" ns "integer" (.error (← branchTarget yes))

private def insertCall (r : Routine) (ds : List PLDeclaration) (arm : PLProgram) : Option Entry := do
  let _ ← enter {} ds
  guard (ds.all fun d => d matches .scalar {type := ⟨.int,[]⟩, initializer := none, ..} |
    .scalar {type := ⟨.text,[]⟩, initializer := none, ..})
  let (ns,ty,localVar,fn) ← match arm with
    | .assign dest (.call [f] [.column (some "new") x none, .literal (.int 0), .column (some "new") y none]) _ =>
        some ([x,y],"integer",dest,f)
    | .branch (.binary .ne (.column (some "new") key none) (.literal (.text "")))
        (.assign dest (.call [f] [.column (some "new") x none, .column (some "new") y none]) _) .. => do
        guard (key == x)
        pure ([x,y],"text",dest,f)
    | _ => none
  guard (ds.all fun d => match d with
    | .scalar v => simpleNames [v.name] && (v.name != localVar || v.type.name == .int)
    | _ => false)
  guard (ds.contains (.scalar {name := localVar,type := ⟨.int,[]⟩}))
  -- Every argument is a bound integer or text field or the int4 constant 0.
  guard (TableNamespace.idOK fn && fn != r.name && !routineNames.contains fn)
  rowEntry "INSERT" ns ty (.error (Failure.lookup (.noRoutine fn)).diagnostic)

private def lookupRow (r : Routine) (b : PLProgram) : Option Entry := do
  match b with
  | .branch (.isNull (.column (some image) x none) true) yes .. =>
    guard (image == "old" || image == "new")
    rowEntry (if image == "old" then "DELETE" else "INSERT") [x] "integer" (.error (← branchTarget yes))
  | .branch (.binary .and
        (.binary .ge (.column (some "new") x none) (.cast (.literal (.text "2006-02-01")) ⟨.date,[]⟩))
        (.binary .lt (.column (some "new") y none) (.cast (.literal (.text "2006-03-01")) ⟨.date,[]⟩))) yes .. =>
    guard (x == y)
    rowEntry "INSERT" [x] "date" (.error (← branchTarget yes))
  | .branch cond yes .. => changedRow cond yes
  | .declared ds (.branch (.binary .eq (.column none "tg_op" none) (.literal (.text "INSERT"))) yes ..) .done =>
    insertCall r ds yes
  | .declared [.scalar d] (.branch cond (.fieldInto (.query q) false
        [(localVar,none),("new",some dest)] _) ..) .done =>
    guard (d == ({name := localVar, type := ⟨.int,[]⟩} : PLLocalDecl) && simpleNames [localVar] && q.ctes.isEmpty)
    let .select s := q.body | none
    let some (.table t none [] none) := s.source | none
    let (op,n) ← match cond with
      | .isNull (.column (some "new") n none) true => some ("INSERT",n)
      | .distinctFrom (.column (some "new") n none) (.column (some "old") m none) false =>
        if n == m then some ("UPDATE",n) else none
      | _ => none
    rowEntry op [n,dest] "integer" (.error (← absentTarget t))
  | _ => none

private def recordNotice : PLProgram → Option Name
  | .raiseMessage .notice _ [.column (some "new") n none] .done => some n
  | _ => none

private def rowResult (b : PLProgram) : Option Entry := do
  let .branch cond yes no (.returnValue result .done) := b | none
  let returned := Advanced.Expr.column none "new" none
  let expanded := fun n => Advanced.Expr.row [.pgScalar (.recordStar [n]) []]
  if cond == .binary .eq (expanded "old") (expanded "new") ||
      cond == .distinctFrom (expanded "old") (expanded "new") false then
    let n ← recordNotice yes
    guard (recordNotice no == some n && result == returned)
    return ← rowEntry "UPDATE" [n] "integer" (.ok "The two single-field integer rows differ. The selected notice reads NEW and the update proceeds.")
  if cond == .binary .eq (.column none "tg_op" none) (.literal (.text "UPDATE")) then
    let .raiseMessage .warning _ [.cast (.pgScalar (.recordStar ["old"]) []) ⟨.text,[]⟩]
      (.raiseMessage .warning _ [.cast (.pgScalar (.recordStar ["new"]) []) ⟨.text,[]⟩] .done) := yes | none
    guard (result == returned || result == .null)
    return ← rowEntry "UPDATE" ["i"] "integer" (.ok (if result == .null then
      "The two warnings format OLD and NEW. RETURN NULL suppresses the update." else
      "The two warnings format OLD and NEW. RETURN NEW permits the update."))
  let .binary .ne (.call ["substr"] [.column (some "new") n none,.literal (.int 1),.literal (.int 2)])
    (.subscript (.column none "tg_argv" none) [.index (.literal (.int 0))]) := cond | none
  guard (no == .done && result == returned)
  rowEntry "INSERT" [n] "text" (.ok "TG_ARGV[0] is null. The strict text comparison is unknown and IF skips its THEN arm.")

private def triggerArguments (b : PLProgram) : Option Entry := do
  let .declared [.scalar a,.scalar b] (.raiseMessage .notice _ args (.returnValue .null .done)) .done := b | none
  let arg := fun i => Advanced.Expr.subscript (.column none "tg_argv" none) [.index (.literal (.int i))]
  let builtinNames := ["tg_name","tg_table_name","tg_when","tg_op","tg_level"]
  guard (simpleNames [a.name,b.name] && ![a.name,b.name].any builtinNames.contains &&
    a == ({name := a.name,type := ⟨.text,[]⟩,initializer := some (arg 0)} : PLLocalDecl) &&
    b == ({name := b.name,type := ⟨.int,[]⟩,initializer := some (arg 1)} : PLLocalDecl) &&
    args == (builtinNames ++ [a.name,b.name]).map (fun n => .column none n none))
  rowEntry "INSERT" ["i"] "integer" (.ok "Both trigger arguments are absent. Their nulls assign to the nullable text and integer locals before the notice and RETURN NULL.")

private def rewriteEvent (b : PLProgram) : Option Entry := do
  let .raiseMessage .notice _ [.cast (.call ["pg_event_trigger_table_rewrite_oid"] [])
    ⟨.named none "regclass",[]⟩,.call ["pg_event_trigger_table_rewrite_reason"] []] .done := b | none
  return ⟨"A table_rewrite event trigger t fires on ALTER TABLE public.probe ALTER COLUMN i TYPE bigint for an ordinary integer column.",
    .ok "The event supplies the table OID and the column type change reason mask. Both values are available to the notice."⟩

private def depthNotice : PLProgram → Option PLProgram
  | .raiseMessage .notice _ [.column none "tg_name" none,.call ["pg_trigger_depth"] []] next => some next
  | _ => none

private def depthFiring (b : PLProgram) : Option Entry := do
  let body ← depthNotice b
  if let .handled [] (.executeSQL (.runtime (.concat (.concat (.literal (.text before))
      (.cast (.column (some "new") n none) ⟨.text,[]⟩)) (.literal (.text after)))) [] .discard .done)
      (.last [.sqlstate code] _) _ := body then
    guard (code != "42P01" && !code.endsWith "000")
    let .insert ins ← singleCommand (before ++ "2" ++ after) | none
    guard (ins.schema.isNone && ins == ({table := ins.table,source := .values [[.literal (.int 2)]]} : Insert))
    return ← rowEntry "INSERT" [n] "integer" (.error (← absentTarget ins.table))
  let .branch (.binary .eq (.column (some "new") n none) (.literal (.int i))) _ .done next := body | none
  guard (i ≤ 2147483647 && i != 2)
  let .returnValue (.column none "new" none) .done ← depthNotice next | none
  rowEntry "INSERT" [n] "integer" (.ok "Both notices see trigger depth one. The unequal integer constant excludes the exception arm.")

private def inputInt : RoutineArgument := ⟨none,⟨.int,[]⟩,.input⟩

private def simpleParameter (r : Routine) (b : PLProgram) : Option Entry := do
  guard (r.properties.isEmpty)
  match b with
  | .returnValue (.parameter (.numbered 1)) .done =>
    guard (r.arguments == [inputInt] && r.result == .scalar ⟨.date,[]⟩)
    return ⟨"The integer argument is 20200101 under the initial DateStyle.",
      .ok "PL/pgSQL assignment falls back to textual input. The eight digits denote 2020-01-01."⟩
  | .declared [.scalar d] (.branch (.binary .le (.parameter (.numbered 1)) (.literal (.int 0)))
      (.assign n (.cast (.parameter (.numbered 2)) ⟨.text,[]⟩) .done) _
      (.returnValue (.column none x none) .done)) .done =>
    guard (r.arguments == [inputInt,inputInt] && r.result == .scalar ⟨.text,[]⟩ && n == x && simpleNames [n] &&
      d == ({name := n,type := ⟨.text,[]⟩} : PLLocalDecl))
    return ⟨"The two integer arguments are 0 and 3.",.ok "The base case casts the second argument to text and returns it."⟩
  | .branch (.binary .gt (.parameter (.numbered 1)) (.literal (.int 0)))
      (.returnValue (.call [fn] [.binary .sub (.parameter (.numbered 1)) (.literal (.int 1))]) .done) .. =>
    guard (r.arguments == [⟨none,⟨.named none "float8",[]⟩,.input⟩] && r.result == .scalar ⟨.named none "float8",[]⟩)
    let absent ← missingCall {self := some r.name} [fn] [.literal (.int 0)]
    return ⟨"The double precision argument is 1. The positive arm calls its helper with a double precision difference.",
      .error absent.diagnostic⟩
  | _ => none

private def intConstant : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def integerRow : Advanced.Expr → Bool
  | .row fields => !fields.isEmpty && fields.length ≤ 32 && fields.all intConstant
  | _ => false

private def recordReturn (r : Routine) (b : PLProgram) : Option Entry := do
  let recordType : DataType := ⟨.named none "record",[]⟩
  if let .returnValue (.caseExpr (some (.column none n none)) arms (some otherwise)) .done := b then
    guard (r.arguments == [{inputInt with name := some n}] && simpleNames [n] &&
      r.result == .scalar recordType && r.properties == [.parallelSafety "safe"] && integerRow otherwise &&
      !arms.isEmpty && arms.all fun p => intConstant p.1 && integerRow p.2)
    return ⟨"The scalar RECORD function is called with integer 3 in an expression, without an expected tuple descriptor.",
      .ok "All CASE results are anonymous records of integer constants. The selected row retains its own tuple descriptor."⟩
  guard (r.arguments == [inputInt] && r.properties.isEmpty)
  let .declared [.recordVar localVar] (.branch (.binary .gt (.parameter (.numbered 1)) (.literal (.int bound)))
    (.selectInto xs false [dest] none thenTail) _ tail) .done := b | none
  guard (bound < 12 && simpleNames [localVar] && localVar == dest && xs.length == 3 && xs.all intConstant)
  let value := Advanced.Expr.column none localVar none
  if r.result == .scalar recordType then
    guard (thenTail == .returnValue value .done && tail == .done)
    return ⟨"The scalar RECORD function is called with integer 12 in an expression.",
      .ok "SELECT INTO gives the record three integer fields before RETURN."⟩
  guard (r.result == .setOf recordType && thenTail == .returnNext value (.returnNext value .done) &&
    tail == .returnVoid .done)
  return ⟨"The set-returning function is called with integer 12 and a three-integer column definition list.",
    .ok "SELECT INTO supplies three integer fields matching both RETURN NEXT descriptors."⟩

/-- A fresh composite binding uses symbolic OIDs for the new row, array,
and backing relation. Only the identities and attribute numbers matter. -/
private def pairArray : ArrayInvocation :=
  ⟨16387,16386,16386,16387,"c","public","probe_pair",16385,
    [⟨16385,1,"a",23,-1,0⟩,⟨16385,2,"b",23,-1,0⟩]⟩

private def eachArray (r : Routine) (b : PLProgram) : Option Entry := do
  guard (r.properties.isEmpty && r.result == .voidFunction &&
    r.arguments == [⟨none,⟨.named none "anyarray",[]⟩,.input⟩])
  let .declared ds (.forEach none dest slice (.parameter (.numbered 1))
      (.raiseMessage .notice _ args .done) .done others) .done := b | none
  guard (simpleNames (dest :: others) && args == (dest :: others).map (fun n => .column none n none))
  if let [.scalar var] := ds then
    guard (others.isEmpty && var == ({name := dest,type := var.type} : PLLocalDecl) && slice ≤ 2 &&
      (var.type == ⟨.int,[]⟩ || var.type == ⟨.array .int,[]⟩))
    let cond := "The anyarray input is the two-dimensional integer array ARRAY[[1,2],[3,4]]."
    if slice > 0 && var.type.name == .int then
      return ⟨cond,.error ⟨"postgresql.42804","A nonzero FOREACH SLICE requires an array variable."⟩⟩
    guard ((slice == 0) == (var.type.name == .int))
    return ⟨cond,.ok "FOREACH visits elements or subarrays compatible with the target and formats each value in a notice."⟩
  guard (slice == 0 && ((ds == [.recordVar dest] && others.isEmpty) ||
    (others.length == 1 && ds == (dest :: others).map (fun n => .scalar {name := n,type := ⟨.int,[]⟩}))))
  if others.isEmpty then
    -- The record receives the complete composite before the first notice.
    let fields ← pairArray.descriptor?
    guard (fields.length == 2 && ds == [.recordVar dest])
  else
    let _ ← (RoutineContract.check .basicV37 [] r 1024 {arrayInvocation := some pairArray}).toOption
  return ⟨"A fresh public.probe_pair(a integer,b integer) composite supplies the array elements (1,2) and (3,4).",
    .ok "The concrete array invocation verifies each FOREACH target against both composite attributes."⟩

private def sumInserts (n : Name) : Nat → Nat → PLProgram → Option (Nat × PLProgram)
  | 0, _, _ => none
  | fuel+1, total, p => do
    let .mutation (.insert i) none next := p | return (total,p)
    let .values [[e]] := i.source | none
    guard (i == ({table := n,source := .values [[e]]} : Insert))
    let value ← match e with
      | .parameter (.numbered 1) => some 4
      | .literal (.int k) => some k
      | _ => none
    guard (value + total ≤ 2147483647)
    sumInserts n fuel (value + total) next

private def tempSum (r : Routine) (b : PLProgram) : Option Entry := do
  guard (r.properties.isEmpty && r.arguments == [inputInt] && r.result == .scalar ⟨.int,[]⟩)
  let .declared [.scalar d] (.sqlStatement (.table (.create t)) rest) .done := b | none
  let [c] := t.columns | none
  guard (simpleNames [d.name,c.name,t.name] && !relationNames.contains t.name &&
    d == ({name := d.name,type := ⟨.int,[]⟩} : PLLocalDecl) &&
    t == ({name := t.name, columns := [c], options := {persistence := .temporary}} : CreateTable) &&
    c == ({name := c.name,type := ⟨.int,[]⟩} : Advanced.Column) && (rest matches .mutation ..))
  let (total,tail) ← sumInserts t.name 33 0 rest
  let .intoRows q false [dest] (.sqlStatement (.table (.drop table false false))
    (.returnValue (.column none v none) .done)) := tail | none
  let sum := Advanced.Expr.aggregate .sum (.column none c.name none) false
  let expected : Advanced.Query := {body := .select {items := [.expression sum none], source := some (.table t.name none [] none)}}
  guard (dest == d.name && dest == v && table == t.name && q == expected)
  return ⟨"The integer argument is 4, temporary table creation is permitted, and the session has no temporary relations.",
    .ok s!"The inserted integer values sum to {total}. The sum fits the local integer and DROP removes the temporary table before RETURN."⟩

/-- First-use witnesses for a one-column SPI cursor and for EXPLAIN of
SELECT 1. In particular, a supplied query that fails is never used as
evidence that the PL/pgSQL definition itself has a failing first use. -/
private def textArgument (arg : RoutineArgument) (e : Advanced.Expr) : Bool :=
  e == .parameter (.numbered 1) || arg.name.any (fun n => e == .column none n none)

private def cursorPrefix (arg : RoutineArgument) : Advanced.Expr → Option String
  | .concat (.literal (.text lead)) ref => do
    guard (textArgument arg ref)
    return lead.toLower
  | .call ["format"] [.literal (.text fmt),ref] => do
    guard (textArgument arg ref)
    let [lead,""] := fmt.splitOn "%s" | none
    guard (!lead.contains '%')
    return lead.toLower
  | ref => do guard (textArgument arg ref); return ""

private def filterAssignment (src : Name) : Advanced.Expr → Bool
  | .call ["regexp_replace"] [.column none n none, .literal (.text _), .literal (.text _)]
  | .call ["regexp_replace"] [.column none n none, .literal (.text _), .literal (.text _), .literal (.text "g")] =>
      n == src
  | _ => false

private def filterAssignments (src : Name) : Nat → PLProgram → Bool
  | _ , .done => true
  | fuel+1, .assign n e next => src == n && filterAssignment src e && filterAssignments src fuel next
  | _, _ => false

/-- A text cursor loop that filters or replaces lines before RETURN NEXT.
The caller checks the local declarations and the cursor expression. -/
def filterLoop (src : Name) (flag : Option Name) : Nat → PLProgram → Bool
  | 0, _ => false
  | _+1, .returnNext (.column none n none) .done => src == n
  | fuel+1, .assign n e next => src == n && filterAssignment src e && filterLoop src flag fuel next
  | fuel+1, .transfer true none (some (.regex (.column none n none) (.literal (.text _)) false false)) next
  | fuel+1, .transfer true none (some (.binary .eq (.column none n none) (.literal (.text _)))) next =>
      src == n && filterLoop src flag fuel next
  | fuel+1, .branch (.binary .eq (.column none f none) (.literal (.bool _))) yes no next =>
      flag == some f && filterAssignments src fuel yes && filterAssignments src fuel no &&
      filterLoop src flag fuel next
  | _, _ => false

private def scalarSelect := "The text argument is SELECT '[]'::text."
private def explainSelect := "The text argument is SELECT 1."

private def dynamicRows (r : Routine) (b : PLProgram) : Option Entry := do
  let arg :: rest := r.arguments | none
  guard (arg.mode == .input && arg.type == ⟨.text,[]⟩ && simpleNames arg.name.toList)
  let flag ← match rest with
    | [] => some (none : Option Name)
    | [⟨some n,⟨.named none "bool",[]⟩,.input⟩] => some (some n)
    | _ => none
  let inputs := arg.name.toList ++ flag.toList
  if let .executeSQL (.runtime ref) [] .discard .done := b then
    guard (r.properties == [.volatility "volatile"] && flag.isNone &&
      r.result == .voidFunction && textArgument arg ref)
    return ⟨scalarSelect,.ok "EXECUTE discards the single SELECT row and reaches the implicit void return."⟩
  guard (r.properties.isEmpty)
  if let .sqlStatement (.setting (.set .implicit "enable_seqscan" (some seq)))
      (.sqlStatement (.setting (.assign .implicit ["enable_bitmapscan"] (.values [.text bitmap])))
        (.executeSQL (.runtime cmd) [] .returnRows .done)) := b then
    guard (flag.isNone && ["on","off"].contains seq && ["on","off"].contains bitmap)
    let lead ← cursorPrefix arg cmd
    let cond ← if lead.isEmpty && r.result == .setOf ⟨.text,[]⟩ then some scalarSelect else do
      let .table [(n,⟨.json,[]⟩)] := r.result | none
      guard (simpleNames (n :: inputs) && lead == "explain (analyze, format json) ")
      pure explainSelect
    return ⟨cond,.ok s!"The SET statements leave enable_seqscan={seq} and enable_bitmapscan={bitmap}. RETURN QUERY EXECUTE emits a column of the declared type."⟩
  let .declared ds (.forExecute none [line] (.runtime cmd) [] body tail) .done := b | none
  let lead ← cursorPrefix arg cmd
  let jsonDecl := fun n => PLDeclaration.scalar {name := n,type := ⟨.json,[]⟩}
  let lineDecl := PLDeclaration.scalar {name := line,type := ⟨.text,[]⟩}
  if lead == "explain (analyze, format 'json') " then
    let .assign target (.call [f] [.call ["json_extract_path"]
      [.column none src none,.literal (.text "0"),.literal (.text "Plan")]]) _ := body | none
    guard (src == line && flag.isNone && ds == [jsonDecl line,jsonDecl target] &&
      simpleNames (line :: target :: inputs) && TableNamespace.idOK f && f != r.name &&
      !routineNames.contains f && !catalogNames.contains f)
    return ⟨explainSelect,.error (Failure.lookup (.noRoutine f)).diagnostic⟩
  if r.result == .scalar ⟨.jsonb,[]⟩ then
    let .returnValue (.cast (.column none data none) ⟨.jsonb,[]⟩) .done := tail | none
    guard (flag.isNone && lead.isEmpty && simpleNames (data :: line :: inputs) &&
      ds == [.scalar {name := data,type := ⟨.text,[]⟩,initializer := some (.literal (.text ""))},lineDecl])
    let .assign dest (.call ["regexp_replace"] [.column none src none, .literal (.text "\\m\\d+\\M"),
        .literal (.text _), .literal (.text "g")])
      (.assign acc (.concat (.column none base none) (.column none suffix none)) .done) := body | none
    guard (dest == line && src == line && acc == data && base == data && suffix == line)
    return ⟨scalarSelect,.ok "The sole row contains no digits. Appending it to empty text gives a valid empty JSON array."⟩
  guard (ds == [lineDecl] && simpleNames (line :: inputs) && tail == .done &&
    ["","explain (analyze, costs off, summary off, timing off) ",
     "explain (analyze, timing off, summary off, costs off) "].contains lead)
  if let .table [(out,⟨.text,[]⟩)] := r.result then
    let .assign n e (.returnNextOutputs .done) := body | none
    guard (simpleNames (out :: line :: inputs) && n == out && filterAssignment line e)
  else
    guard (r.result == .setOf ⟨.text,[]⟩ && filterLoop line flag 32 body)
  let argCondition := if lead.isEmpty then scalarSelect else explainSelect
  let flagCondition := if flag.isSome then " The Boolean argument is true." else ""
  return ⟨argCondition ++ flagCondition ++ " Literal regular expressions are valid and replacement results fit in text.",
    .ok "The dynamic cursor supplies one text column. Replacements preserve text and CONTINUE and RETURN NEXT stay inside the loop."⟩

private def scalarArg (n : Name) (ty : TypeName) : RoutineArgument := ⟨some n,⟨ty,[]⟩,.input⟩

private def selectAllFrom (f : Advanced.From) : Advanced.Query :=
  {body := .select {items := [.all none none], source := some f}}

private def scalarLocal (n : Name) (ty : TypeName) : PLDeclaration :=
  .scalar {name := n,type := ⟨ty,[]⟩}

/-- A rewrite check can observe a single pg_class tuple on both sides of a
metadata-only ADD COLUMN. The relation is supplied by the caller. -/
def observesRewrite (r : Routine) (b : PLProgram) : Option Entry := do
  let .declared [.scalar d] (.assignQuery dest none q
      (.executeSQL (.runtime (.column none ddl none)) [] .discard
        (.returnValue (.binary .ne (.column none src none) (.scalarQuery second)) .done))) .done := b | none
  let [⟨some tab,_,_⟩,_] := r.arguments | none
  guard (r.properties.isEmpty && simpleNames [tab,ddl,dest] &&
    r.arguments == [scalarArg tab (.named none "regclass"),scalarArg ddl .text] &&
    r.result == .scalar ⟨.bool,[]⟩ && d == ({name := dest,type := ⟨.named none "oid",[]⟩} : PLLocalDecl))
  let expected : Advanced.Query := {body := .select {
    items := [.expression (.column none "relfilenode" none) none], source := some (.table "pg_class" none [] none),
    whereClause := some (.binary .eq (.column none "oid" none) (.column none tab none))}}
  guard (dest == src && q == expected && second == q)
  -- Exclude collisions with *any* pg_class attribute in a PL variable.
  guard ([dest,ddl,tab].all fun n => n.startsWith "p_" || n.startsWith "v_")
  return ⟨"The arguments are public.probe::regclass for a new heap probe(i integer) and ALTER TABLE public.probe ADD COLUMN j integer.",
    .ok "The relation OID selects one pg_class row. Adding the nullable column needs no heap rewrite."⟩

private def callPrefix (r : Routine) (b : PLProgram) : Option Entry := do
  guard (r.properties.isEmpty)
  match b with
  | .loopStmt none (some (.binary .gt (.scalarQuery q) (.literal (.int 0)))) _ .done =>
    let expected : Advanced.Query := {body := .select {
      items := [.expression .countAll none],
      source := some (.table "pg_stat_activity" none [] none),
      whereClause := some (.binary .eq (.column none "pid" none) (.parameter (.numbered 1)))}}
    guard (r.arguments == [inputInt] && r.result == .voidFunction && q == expected)
    return ⟨"The integer argument is -1. PostgreSQL backend process identifiers are positive.",
      .ok "The count is zero, the WHILE body is skipped, and the function returns void."⟩
  | .declared ds (.branch (.binary .eq (.jsonAccess .fieldText (.column none n none)
        (.literal (.text "Node Type"))) (.literal (.text "Hash")))
        (.returnValue (.column none src none) .done) ..) .done =>
    let scope ← enter {} ds
    guard (r.arguments == [scalarArg n .json] && r.result == .scalar ⟨.json,[]⟩ && n == src &&
      simpleNames (n :: scope.scalars) && ds.all (fun d => d matches .scalar {type := ⟨.json,[]⟩,initializer := none, ..}))
    return ⟨"The input is a JSON object whose Node Type field contains the string Hash.",
      .ok "The first branch returns the input JSON without entering recursion."⟩
  | .declared ds (.assign dest (.call ["rpad"] [.concat (.concat (.concat (.column none first none)
      (.literal (.text _))) (.column none second none)) (.literal (.text _)),.literal (.int width)])
      (.branch (.call [fn] [.column none source none]) ..)) .done =>
    let [_,_,⟨some data,_,_⟩] := r.arguments | none
    let ns ← ds.mapM fun decl => do
      let .scalar v := decl | none
      guard (v == ({name := v.name,type := v.type} : PLLocalDecl) &&
        [TypeName.text,.int,.array .int,.bytea].contains v.type.name && v.type.modifiers.isEmpty)
      pure v.name
    guard (r.arguments == [scalarArg first .text,scalarArg second .text,scalarArg data .bytea] &&
      simpleNames ([first,second,data] ++ ns) && width ≤ 4096 && ds.contains (scalarLocal dest .text) &&
      source == first && r.result == .voidFunction)
    let absent ← missingCall {self := some r.name,scalars := [first]} [fn] [.column none first none]
    return ⟨"The encoding, description and bytea inputs are UTF8, test and the three bytes abc.",
      .error absent.diagnostic⟩
  | .raiseMessage .notice _ [.parameter (.numbered 1),.parameter (.numbered 2)]
      (.returnValue (.binary .lt (.parameter (.numbered 1)) (.parameter (.numbered 2))) .done) =>
    let recArg : RoutineArgument := ⟨none,⟨.named none "record",[]⟩,.input⟩
    guard (r.arguments == [recArg,recArg] && r.result == .scalar ⟨.named none "bool",[]⟩)
    return ⟨"The two record arguments are ROW(1,2) and ROW(3,4).",
      .ok "The records have matching integer descriptors. Their first unequal fields determine the ordering."⟩
  | _ => none

private def logicalSlot (r : Routine) (b : PLProgram) : Option Entry := do
  let .returnRows q .done := b | none
  let [⟨some slot,_,_⟩] := r.arguments | none
  guard (r.arguments == [scalarArg slot .name] && r.properties.isEmpty && r.result == .setOf ⟨.text,[]⟩ &&
    !["data","lsn","xid","pg_logical_slot_peek_changes","found"].contains slot)
  let call := Advanced.Expr.call ["pg_logical_slot_peek_changes"] [.column none slot none,.null,.null,
    .literal (.text "include-xids"),.literal (.text "0"),.literal (.text "skip-empty-xacts"),.literal (.text "1")]
  let expected : Advanced.Query := {body := .select {
    items := [.expression (.column none "data" none) none],
    source := some (.rangeFunction call none [] false false)}}
  guard (q == expected)
  return ⟨"The slot_name argument is probe on a primary with wal_level=replica.",
    .error ⟨"postgresql.55000","Logical decoding requires wal_level=logical before the slot can be read."⟩⟩

private def eventLookup (r : Routine) (b : PLProgram) : Option Entry := do
  let .declared ds (.forQuery none [n] q body _) .done := b | none
  let scope ← enter {} ds
  guard (scope.records.contains n && !scope.scalars.contains n && ds.all (fun d => d matches
    .recordVar _ | .scalar {type := ⟨.text,[]⟩,initializer := none, ..}))
  let src := fun f => selectAllFrom (.rangeFunction (.call [f] []) none [] false false)
  if q == src "pg_event_trigger_ddl_commands" then
    let .assign target (.call ["public",fn] [.column (some v) "command" none]) _ := body | none
    guard (v == n && scope.scalars.contains target && fn != r.name && TableNamespace.idOK fn)
    return ⟨"Event trigger t fires on ddl_command_end for CREATE TABLE public.probe(i integer).",
      .error (Failure.lookup (.noRoutine fn)).diagnostic⟩
  guard (q == src "pg_event_trigger_dropped_objects")
  let .branch (.binary .eq (.column (some v) "object_type" none) (.literal (.text "table")))
    (.executeSQL (.runtime (.call ["format"] [.literal (.text fmt),.call ["format"] [.literal (.text "%s_%s"),
      .column (some a) "schema_name" none,.column (some x) "object_name" none]])) [] .discard .done)
    .done rest := body | none
  guard (n == v && n == a && n == x && fmt == "DROP TABLE IF EXISTS audit_tbls.%I")
  return ⟨"Event trigger t fires on sql_drop for DROP TABLE public.probe with no audit_tbls schema.",
    .error (← branchTarget rest)⟩

private def truncation (b : PLProgram) : Option Entry := do
  let .declared ds (.executeSQL (.runtime (.concat (.literal (.text lead))
    (.call ["quote_ident"] [.column none "tg_table_name" none]))) [] (.into false [dest]) rest) .done := b | none
  guard (lead.toLower == "select count(*) from " && ds == [scalarLocal dest .bigInt] &&
    simpleNames [dest] && !dest.startsWith "tg_")
  return ⟨"Trigger t fires BEFORE TRUNCATE FOR EACH STATEMENT on public.probe(i integer) without other triggers.",
    .error (← branchTarget rest)⟩

def estimateProjection? (r : Routine) (b : PLProgram) : Option Unit := do
  let .declared ds (.forExecute none [line] (.runtime (.call ["format"]
      [.literal (.text fmt),.parameter (.numbered 1)])) []
      (.branch (.column none first none) (.assign dest (.literal (.bool false))
        (.assign tmp (.call ["regexp_match"] [.column none src none,.literal (.text re)])
          (.returnRows q .done))) .done .done) .done) .done := b | none
  guard (r.arguments == [⟨none,⟨.text,[]⟩,.input⟩] && r.properties.isEmpty &&
    fmt.toLower == "explain analyze %s" && re == "rows=(\\d*) .* rows=(\\d*)" && dest == first && src == line &&
    ds == [scalarLocal line .text,scalarLocal tmp (.array .text),
      .scalar {name := first,type := ⟨.named none "bool",[]⟩,initializer := some (.literal (.bool true))}])
  let .table [(a,⟨.int,[]⟩),(c,⟨.int,[]⟩)] := r.result | none
  let item := fun i => Advanced.SelectItem.expression
    (.cast (.subscript (.column none tmp none) [.index (.literal (.int i))]) ⟨.int,[]⟩) none
  guard (simpleNames [line,tmp,first,a,c] &&
    q == ({body := .select {items := [item 1,item 2]}} : Advanced.Query))
  return ()

private def estimateRows (r : Routine) (b : PLProgram) : Option Entry := do
  let _ ← estimateProjection? r b
  return ⟨explainSelect,.ok "The first EXPLAIN ANALYZE line for a constant SELECT contains one estimated and one actual row. Both captures fit integer."⟩

private def tempExtension (r : Routine) (b : PLProgram) : Option Entry := do
  let .declared ds (.selectInto [.cast (.call ["pg_my_temp_schema"] []) ⟨.named none "regnamespace",[]⟩]
      false [tmp] none (.assign dest (.concat (.concat (.literal (.text lead)) (.column none x none))
        (.literal (.text finish))) (.raiseMessage .notice _ [.column none arg none]
        (.executeSQL (.runtime (.column none cmd none)) [] .discard .done)))) .done := b | none
  guard (r.arguments.isEmpty && r.properties.isEmpty && simpleNames [tmp,dest] &&
    ds == [scalarLocal tmp .text,scalarLocal dest .text] && x == tmp && arg == dest && cmd == dest)
  let ["create","extension",name,"schema",""] := lead.toLower.splitOn " " | none
  guard (TableNamespace.idOK name && name.toList.all (fun c => c.isAlphanum || c == '_') &&
    finish.toLower == " cascade;")
  let .extensionDDL _ ← singleCommand (lead ++ "public" ++ finish) | none
  guard ((PostgresGrammar.parse (lead ++ "-" ++ finish)).toOption.isNone)
  return ⟨"The session has never allocated a temporary namespace. pg_my_temp_schema() returns OID zero.",
    .error ⟨"postgresql.42601","The regnamespace output for OID zero is a dash, which cannot serve as an unquoted schema name."⟩⟩

private def temporaryView (r : Routine) (b : PLProgram) : Option Entry := do
  guard (r.arguments.isEmpty && r.properties.isEmpty && r.result == .voidFunction)
  let .declared ds (.sqlStatement (.table (.drop t true true)) (.sqlStatement (.queryInto into)
      (.sqlStatement (.view v) (.forQuery none [dest] q
       (.raiseMessage .notice _ [.column none src none] .done) .done)))) .done := b | none
  let .select s := into.query.body | none
  let some source := s.source | none
  let .rangeFunction (.call ["generate_series"] [.literal (.int 1),.literal (.int limit)])
      (some n) [] false false := source | none
  guard (simpleNames [t,v.name,dest,n] && src == dest && limit > 0 && limit ≤ 16 &&
    ![t,v.name].any relationNames.contains && ![t,v.name].any catalogNames.contains &&
    ds == [scalarLocal dest .int] && into.destination == ⟨{name := t},.temporary,false,[],none,[],false,none,none⟩ &&
    into.withData && !into.materialized && into.innerInto.isNone && into.query == selectAllFrom source &&
    v == ⟨none,v.name,[],selectAllFrom (.table t none [] none),false,false,.temporary,[],none,none⟩ &&
    q == selectAllFrom (.table v.name none [] none))
  return ⟨"The caller permits temporary table and view creation and has an empty temporary namespace.",
    .ok "DROP IF EXISTS skips an absent table. The temporary table stores an integer series. Its temporary view supplies integer rows to the notice loop."⟩

namespace MetadataInsert

/-- No SQL range variables participate. The firing fixes the non-null
metadata used by these predicates and the bounds of the argument loop. -/
def predicate : Nat → Advanced.Expr → Option Bool
  | 0, _ => none
  | _+1, .literal (.bool b) => some b
  | fuel+1, .binary .and a b => do
    let x ← predicate fuel a
    let y ← predicate fuel b
    return x && y
  | _+1, .binary op (.column (some "new") "i" none) (.literal (.int n)) => do
    guard (n ≤ 2147483647 && (op == .eq || op == .ne))
    return (probeInteger == n) == (op == .eq)
  | _+1, .binary op (.column none n none) (.literal (.text v)) => do
    let value ← [("tg_op","INSERT"),("tg_level","ROW"),("tg_when","BEFORE")].lookup n
    guard (op == .eq || op == .ne)
    return (value == v) == (op == .eq)
  | _, _ => none

/-- Only the INSERT witness on public.probe(i integer) is used by
this evaluator. Its supported assignments never modify NEW. -/
theorem incomingInteger {n : Nat} (fits : n ≤ 2147483647) (fuel : Nat) :
    predicate (fuel+1) (.binary .eq (.column (some "new") "i" none) (.literal (.int n))) =
      some (2 == n) := by
  have self : (BinOp.eq == BinOp.eq) = true := rfl
  simp [predicate, fits, probeInteger, guard, self]

/-- Both categories admit %s formatting. Only the first unifies with the
element of text[] in array_append(anycompatiblearray, anycompatible).
An unrecognized expression supplies no positive or negative evidence. -/
inductive Element where
  | compatible
  | incompatible

def element? (texts : List Name) : Nat → Advanced.Expr → Option Element
  | 0, _ => none
  | _+1, .column none n none => do
    -- pl_exec.c installs the row descriptor for both records, even when
    -- OLD has no value. TG_NARGS is int4 and TG_RELID is an OID.
    if ["new","old","tg_nargs","tg_relid"].contains n then return .incompatible
    guard (texts.contains n || ["tg_name","tg_when","tg_level","tg_op",
      "tg_relname","tg_table_name","tg_table_schema"].contains n)
    return .compatible
  | _+1, .literal (.text _) => some .compatible
  | fuel+1, .cast arg target => do
    if arg == .column none "tg_relid" none && SelectContract.isRegclassTarget target then
      return .incompatible
    guard (target == ⟨.text,[]⟩ || target == ⟨.named (some "pg_catalog") "text",[]⟩)
    let _ ← element? texts fuel arg
    return .compatible
  | fuel+1, .concat a (.literal (.text _)) => do
    let _ ← element? texts fuel a
    return .compatible
  | fuel+1, .call path (.literal (.text fmt) :: args) => do
    let parts := fmt.splitOn "%s"
    guard (SelectContract.builtinName path == some "format" && args.length < 100 &&
      !parts.any (·.contains '%') && parts.length == args.length + 1 &&
      args.all fun arg => (element? texts fuel arg).isSome)
    return .compatible
  | fuel+1, .caseExpr none choices none => do
    guard (!choices.isEmpty && choices.all fun (test,value) =>
      (predicate 4 test).isSome && (value matches .call ..) && (element? texts fuel value).isSome)
    return .compatible
  | _, _ => none

/-- A qualified name is not a stock builtin by virtue of its last
component. In this firing only the newly created trigger routine and
the probe table have been added to the initial public namespace. -/
inductive Lookup where
  | routine (owner name : Name)
  | publicType (name : Name)
  | newField (name : Name)

private def isolated (self : Name) (locals reserved : List Name) : Bool :=
  simpleNames (self :: locals) && (self :: locals).all fun n =>
    !n.startsWith "tg_" && !["probe","i","public","pg_catalog","array_append","format",
      "regclass","text"].contains n && !reserved.contains n

def Lookup.issue? (self : Name) (locals : List Name) : Lookup → Option SelectContract.Diagnostic
  | .routine owner name => do
    guard (TableNamespace.idOK owner && isolated self locals [owner,name])
    if owner == "public" then
      return ⟨"postgresql.42883",s!"The fresh public schema has no routine named '{name}'."⟩
    guard (unknownSchema owner)
    return ⟨"postgresql.3F000",s!"Schema '{owner}' does not exist."⟩
  | .publicType name => do
    guard (isolated self locals [name] && ["text","regclass"].contains name)
    return ⟨"postgresql.42704",s!"The fresh public schema has no type named '{name}'."⟩
  | .newField name => do
    -- The probe has just one user field. System attributes and names
    -- with another possible binding require a separate resolution rule.
    guard (isolated self locals [name] && simpleNames [name] && name != "i" &&
      !name.startsWith "tg_" && !routineNames.contains name && !catalogNames.contains name)
    return ⟨"postgresql.42703",s!"The trigger record NEW has no field '{name}'."⟩

def argumentLookup? : Advanced.Expr → Option Lookup
  | .column (some "new") field none => some (.newField field)
  | .cast (.column none "tg_relid" none) ⟨.named (some "public") "regclass",[]⟩ =>
    some (.publicType "regclass")
  | .cast (.column none "new" none) ⟨.named (some "public") "text",[]⟩ =>
    some (.publicType "text")
  | .call [owner,"format"] [.literal (.text _),.column none n none] =>
    if n == "new" || n == "old" then some (.routine owner "format") else none
  | _ => none

private def qualifiedAppend? : List Name → Advanced.Expr → Option Lookup
  | [owner,"array_append"],.column none arg none =>
    if arg == "old" || arg == "new" then some (.routine owner "array_append") else none
  | _,_ => none

inductive Outcome where
  | proceed
  | returned
  | mismatch
  | zeroDivisor
  | lookup (problem : Lookup)

/-- These locals are fresh, uninitialized text declarations. A comparison
with NULL cannot enter the THEN arm. Casting a local to regclass gives
the argument that type before any runtime conversion of its value. -/
def shadow? (a : Name) : Name → PLProgram → Option Outcome
  | "tg_op", .branch (.binary .eq (.column none "tg_op" none) (.literal (.text _))) _
      .done (.returnValue (.column none "new" none) _) => some .returned
  | "tg_relid", .assign dest (.call path [.column none src none,
      .cast (.column none "tg_relid" none) target]) _ => do
    guard (src == a && dest == a && SelectContract.builtinName path == some "array_append" &&
      SelectContract.isRegclassTarget target)
    return .mismatch
  | _,_ => none

theorem nullShadowSkips (a value : Name) (arm next : PLProgram) :
    shadow? a "tg_op" (.branch (.binary .eq (.column none "tg_op" none) (.literal (.text value)))
      arm .done (.returnValue (.column none "new" none) next)) = some .returned := by
  rfl

/-- Only fallthrough reaches the continuation. An unknown operation
blocks a verdict about any later statement on the same path. -/
def run (texts arrays : List Name) : Nat → PLProgram → Option Outcome
  | 0, _ => none
  | fuel+1, b =>
    match b with
    | .done => some .proceed
    | .returnValue (.column none "new" none) _ => some .returned
    | .perform (.binary .div (.literal (.int n)) (.literal (.int 0))) _ =>
      if !arrays.isEmpty && n ≤ 2147483647 then some .zeroDivisor else none
    | .branch test yes no next =>
      match predicate 4 test with
      | none => none
      | some chosen =>
        match run texts arrays fuel (if chosen then yes else no) with
        | some .proceed => run texts arrays fuel next
        | stopped => stopped
    | .forRange none _ false (.literal (.int 0))
        (.binary .sub (.column none "tg_nargs" none) (.literal (.int 1))) none _ next =>
      run texts arrays fuel next
    | .raiseMessage .notice _ args next => do
      guard (args.all fun arg => match arg with
        | .call path [.column none n none,.literal (.text _)] =>
          SelectContract.builtinName path == some "array_to_string" && arrays.contains n
        | _ => (element? texts 8 arg).isSome)
      run texts arrays fuel next
    | .assign n (.cast (.literal (.text "{}")) ⟨.array .text,[]⟩) next => do
      guard (arrays.contains n)
      run texts arrays fuel next
    | .assign n (.call path [.column none a none,e]) next =>
      if SelectContract.builtinName path == some "array_append" && arrays.contains a then
        match element? texts 8 e with
        | some .incompatible =>
          -- A whole NEW record prevents lookup before assignment
          -- coercion, even when writing a different declared local.
          if a == n || ((e matches .column none "new" none) && (arrays.contains n || texts.contains n))
          then some .mismatch else none
        | some .compatible => if a == n then run texts arrays fuel next else none
        | none => if a == n then (argumentLookup? e).map Outcome.lookup else none
      else if a == n && arrays.contains a then
        (qualifiedAppend? path e).map Outcome.lookup
      else none
    | .assign n e next | .selectInto [e] false [n] none next => do
      guard (texts.contains n && (element? texts 8 e).isSome)
      run texts arrays fuel next
    | _ => none

/-- A known incompatible element fails at call resolution, before any
later statement can return a row or raise a different error. -/
theorem firstMismatch {path : List Name} {n : Name} {e : Advanced.Expr}
    {texts arrays : List Name} (stock : SelectContract.builtinName path = some "array_append")
    (array : arrays.contains n = true) (bad : element? texts 8 e = some .incompatible)
    (fuel : Nat) (next : PLProgram) :
    run texts arrays (fuel+1) (.assign n (.call path [.column none n none,e]) next) =
      some .mismatch := by
  simp only [run,stock,array,bad]
  simp

/-- Argument transformation can fail before resolution of the outer call.
Do not inspect any continuation until both have succeeded. -/
theorem firstArgumentLookup {path : List Name} {n : Name} {e : Advanced.Expr}
    {texts arrays : List Name} {problem : Lookup}
    (stock : SelectContract.builtinName path = some "array_append")
    (array : arrays.contains n = true) (unbound : element? texts 8 e = none)
    (issue : argumentLookup? e = some problem) (fuel : Nat) (next : PLProgram) :
    run texts arrays (fuel+1) (.assign n (.call path [.column none n none,e]) next) =
      some (.lookup problem) := by
  simp only [run,stock,array,unbound,issue]
  simp

theorem wholeNewMismatch {path : List Name} {src dst : Name} {texts arrays : List Name}
    (stock : SelectContract.builtinName path = some "array_append")
    (array : arrays.contains src = true) (writable : (arrays.contains dst || texts.contains dst) = true)
    (fuel : Nat) (next : PLProgram) :
    run texts arrays (fuel+1)
      (.assign dst (.call path [.column none src none,.column none "new" none]) next) =
      some .mismatch := by
  simp only [run,stock,array,writable,element?]
  simp

theorem firstDivision {texts arrays : List Name} {n : Nat}
    (active : arrays.isEmpty = false) (fits : n ≤ 2147483647) (fuel : Nat) (next : PLProgram) :
    run texts arrays (fuel+1) (.perform (.binary .div (.literal (.int n)) (.literal (.int 0))) next) =
      some .zeroDivisor := by
  simp [run,active,fits]

/-- The unchosen arm cannot affect the outcome. A return, a mismatch or
a lack of evidence in the selected arm also excludes the continuation. -/
theorem branchStops {texts arrays : List Name} {fuel : Nat} {test : Advanced.Expr}
    {yes no : PLProgram} {chosen : Bool} {out : Option Outcome}
    (selected : predicate 4 test = some chosen)
    (arm : run texts arrays fuel (if chosen then yes else no) = out)
    (stops : out ≠ some .proceed) (next : PLProgram) :
    run texts arrays (fuel+1) (.branch test yes no next) = out := by
  simp only [run,selected,arm]

end MetadataInsert

private def metadataInsert (self : Name) (b : PLProgram) : Option Entry := do
  let .declared ds body .done := b | none
  let scope ← enter {} ds
  let names := scope.scalars
  guard (!names.isEmpty && names.length ≤ 8)
  let texts := names.filter (fun n => ds.contains (scalarLocal n .text))
  let arrays := names.filter (fun n => ds.contains (scalarLocal n (.array .text)))
  guard (texts.length + arrays.length == ds.length)
  let outcome ← if names.any (fun n => n.startsWith "tg_") then do
      let [a] := arrays | none
      let [shadow] := texts | none
      guard (MetadataInsert.isolated self [a] [])
      MetadataInsert.shadow? a shadow body
    else do
      guard (simpleNames names)
      MetadataInsert.run texts arrays 32 body
  match outcome with
  | .proceed => none
  | .returned =>
    rowEntry "INSERT" ["i"] "integer" (.ok "The trigger metadata supplies an INSERT row with no trigger arguments. The executed path returns NEW.")
  | .mismatch =>
    rowEntry "INSERT" ["i"] "integer" (.error ⟨"postgresql.42883",
      "The stock array_append function cannot combine text[] with this trigger expression."⟩)
  | .zeroDivisor =>
    rowEntry "INSERT" ["i"] "integer" (.error ⟨"postgresql.22012",
      "The selected trigger path divides by zero before executing its continuation."⟩)
  | .lookup problem =>
    rowEntry "INSERT" ["i"] "integer" (.error (← MetadataInsert.Lookup.issue? self names problem))

/-- Bind a COPY-progress projection in a plain INSERT trigger. No COPY is
active in this backend, so non-STRICT INTO installs a typed null field. -/
private def copyProgress (b : PLProgram) : Option Entry := do
  let .declared [.recordVar n] (.intoRows q false [target]
    (.raiseMessage .info _ [.cast (.column (some ref) "value" none) ⟨.text,[]⟩]
      (.returnValue (.column none "new" none) .done))) .done := b | none
  guard (simpleNames [n] && target == n && ref == n && n != "r" && !n.startsWith "tg_" &&
    !["pid","relid","command","type","bytes_processed","bytes_total","tuples_processed","tuples_excluded"].contains n)
  let .query expected ← singleCommand ("WITH progress_data AS (SELECT relid::regclass::text AS relname, " ++
    "command,type,bytes_processed>0 AS has_bytes_processed,bytes_total>0 AS has_bytes_total, " ++
    "tuples_processed,tuples_excluded FROM pg_stat_progress_copy WHERE pid=pg_backend_pid()) " ++
    "SELECT to_jsonb(r) AS value FROM progress_data r") | none
  guard (q == expected)
  let firing ← rowEntry "INSERT" ["i"] "integer"
    (.ok "The backend has no COPY progress row. SELECT INTO initializes a null JSONB field, INFO formats the null and RETURN NEW preserves the row.")
  return {firing with condition := firing.condition ++ " The top-level statement is INSERT, with no active COPY."}

/-- Substitute only plain format %I directives and reparse the complete
command. No PL parameters participate in binding the resulting query. -/
private def classQuery (r : Routine) (b : PLProgram) : Option Entry := do
  let .executeSQL (.runtime (.call ["format"] (.literal (.text fmt) :: args))) [] dest .done := b | none
  let names ← r.arguments.mapM fun a => do
    let ⟨some n,⟨.text,[]⟩,.input⟩ := a | none
    some n
  guard (simpleNames names && r.properties.isEmpty &&
    args == names.map (fun n => .column none n none) && fmt.utf8ByteSize ≤ 4096)
  let pieces := fmt.splitOn "%I"
  guard (pieces.all fun p => !p.contains '%')
  if let [leading,middle,last] := pieces then
    guard (names.length == 2 && dest == .discard && r.result == .voidFunction)
    let actual ← singleCommand (leading ++ "probe" ++ middle ++ "pg_class" ++ last)
    let expected ← singleCommand ("CREATE TABLE probe AS SELECT oid,relname,relfilenode,relkind,reltoastrelid " ++
      "FROM pg_class WHERE oid IN (SELECT relid FROM pg_partition_tree('pg_class'))")
    guard (actual == expected)
    return ⟨"The text arguments are probe and pg_class. The public schema is empty.",
      .ok "pg_class is not partitioned. Its empty partition tree leaves the five catalog columns in a new table with no rows."⟩
  let [leading,last] := pieces | none
  let .table [(a,⟨.name,[]⟩),(c,⟨.named none "char",[]⟩),(s,⟨.text,[]⟩)] := r.result | none
  guard (names.length == 1 && simpleNames (a :: c :: s :: names) && dest == .returnRows)
  let .query q ← singleCommand (leading ++ "pg_class" ++ last) | none
  let .query expected ← singleCommand ("SELECT b.relname,b.relkind,CASE WHEN a.relfilenode=b.relfilenode " ++
    "THEN 'relfilenode is unchanged' ELSE 'relfilenode has changed' END " ++
    "FROM pg_class b JOIN pg_class a ON b.relname=a.relname ORDER BY 1") | none
  guard (q == expected)
  return ⟨"The text argument is pg_class.",
    .ok "The pg_class self join projects name, internal char and text from CASE. These match the declared table result in order."⟩

private def localRef (n : Name) : Advanced.Expr := .column none n none

private def textRows (q : Advanced.Query) : Option (List String) := do
  let .values rows := q.body | none
  guard (q == {body := .values rows} && !rows.isEmpty && rows.length ≤ 64)
  rows.mapM fun row => do
    let [.literal (.text t)] := row | none
    guard (t.utf8ByteSize ≤ 128)
    return t

/-- Values are assigned to the loop variables before entering the exception
block. Even an OTHERS arm does not justify skipping input conversion. -/
private def addressLoop (b : PLProgram) : Option String := do
  let .declared ds (.forQuery none [obj] types body .done) .done := b | none
  let labels ← textRows types
  let validArray := fun (s : String) => s.utf8ByteSize ≤ 128 &&
    (s == "{}" || (s.startsWith "{" && s.endsWith "}" &&
      (((s.drop 1).dropEnd 1).toString.splitOn ",").all (fun t =>
        let word := t.trimAscii.toString
        !word.isEmpty && word != "null" && word.toList.all (fun c => c.isLower || c == '_')))) &&
    SelectContract.LiteralInput.classify (.array .text) s == .accepted
  if let .handled [] (.perform (.call ["pg_get_object_address"]
      [kind,.literal (.text names),.literal (.text args)]) .done) hs .done := body then
    -- These relkind/attribute labels have no reverse lookup in PG16's
    -- object type map. get_object_type raises invalid_parameter_value.
    guard (simpleNames [obj,"sqlerrm","sqlstate"] && ds == [scalarLocal obj .text] &&
      kind == localRef obj && validArray names && validArray args &&
      labels.all fun t => ["toast table","index column","sequence column","toast table column",
        "view column","materialized view column"].contains t)
    let selected ← choose "22023" hs
    let .raiseMessage .warning _ fields .done := selected.action | none
    guard (fields == [kind,localRef "sqlerrm"])
    return "Each object label lacks a reverse lookup. The selected 22023 handler formats the label and SQLERRM."
  let .forQuery none [names] qs (.forQuery none [args] qt (.handled []
    (.perform (.call ["pg_get_object_address"] fields) .done)
    (.last [.others] (.raiseMessage .warning _ message .done)) .done) .done) .done := body | none
  guard (simpleNames [obj,names,args,"sqlerrm","sqlstate"] && ds == [scalarLocal obj .text,
    scalarLocal names (.array .text),scalarLocal args (.array .text)])
  let ns ← textRows qs
  let ts ← textRows qt
  guard (ns.all validArray && ts.all validArray && labels.length * ns.length * ts.length ≤ 512 &&
    fields == [localRef obj,localRef names,localRef args] && message == fields ++ [localRef "sqlerrm"])
  return "The VALUES loops supply text and two text arrays. Every lookup either completes or reports its ordinary SQL error through WHEN OTHERS."

/-- FROM is bound before the target list. A missing nullary function in
the first table-function argument has a hint but no DETAIL. GET STACKED
DIAGNOSTICS supplies empty text and NOT LIKE selects the rethrow. -/
private def missingArgument (b : PLProgram) : Option SelectContract.Diagnostic := do
  let .handled [.scalar v] (.performRows q .done) hs .done := b | none
  guard (simpleNames [v.name,"sqlerrm","sqlstate"] && v == {name := v.name,type := ⟨.text,[]⟩} &&
    q.ctes.isEmpty && !q.recursive)
  let .select sel := q.body | none
  let some (.functionTable _ [.call [_] (.call [name] [] :: _)]) := sel.source | none
  let failure ← missingCall {} [name] []
  let selected ← choose "42883" hs
  let .diagnostics true [(dest,.detail)] (.branch (.unary .not
    (.pattern field (.literal (.text pat)) false)) (.rethrow .done) .done .done) := selected.action | none
  guard (dest == v.name && field == localRef v.name && !pat.isEmpty &&
    !pat.startsWith "%" && !pat.contains '\\')
  return failure.diagnostic

/-- The strict backend call receives a typed NULL. No signal is sent, no
handler runs, and the definer and invoker are the same bootstrap user. -/
def strictBackend (r : Routine) (b : PLProgram) : Option Entry := do
  let [⟨some arg,⟨.int,[]⟩,.input⟩] := r.arguments | none
  guard (!routineNames.contains r.name && simpleNames [arg] &&
    [RoutineResult.scalar ⟨.bool,[]⟩,.scalar ⟨.named none "bool",[]⟩].contains r.result &&
    r.properties == [.security true,.config (.set "client_min_messages" (some "error"))])
  let .handled [] (.returnValue (.call ["pg_terminate_backend"] [.parameter (.numbered 1)]) .done)
    (.last [.others] (.returnValue (.literal (.bool false)) .done)) .done := b | none
  return ⟨"The integer argument is NULL. The stock pg_terminate_backend function is strict.",
    .ok "The call returns a null Boolean without invoking the backend operation."⟩

/-- The single SELECT 1 plan contains one top-level object with Plan and
one Result node without children. Execute the two queue transitions,
checking the expressions including their field and local identities. -/
def planTraversal? (r : Routine) (b : PLProgram) : Option Unit := do
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  guard (r.properties.isEmpty && r.result == .scalar ⟨.jsonb,[]⟩)
  let .declared ds (.executeSQL (.runtime (.concat (.literal (.text lead)) sql)) []
    (.into true [queue]) (.loopStmt none (some loopTest)
      (.assign item first (.assign rest tail (.caseStmt (some tag) arms .done)))
      (.returnValue (.column none output none) .done))) .done := b | none
  guard (simpleNames [arg,queue,item,output] && rest == queue && sql == localRef arg &&
    lead == "explain (analyze, costs off, summary off, timing off, format 'json') " &&
    ds == [scalarLocal queue .jsonb,scalarLocal item .jsonb,
      .scalar {name := output,type := ⟨.jsonb,[]⟩,initializer := some (.cast (.literal (.text "[]")) ⟨.jsonb,[]⟩)}])
  let q := localRef queue
  let x := localRef item
  let zero := Advanced.Expr.literal (.int 0)
  let nonempty := fun v => Advanced.Expr.binary .gt (.call ["jsonb_array_length"] [v]) zero
  guard (loopTest == nonempty q && first == .jsonAccess .field q zero &&
    tail == .binary .sub q zero && tag == .call ["jsonb_typeof"] [x])
  let enqueue := fun v => PLProgram.assign queue (.concat q v) .done
  let move := fun key => PLProgram.assign queue (.concat q (.call ["jsonb_build_array"]
    [.jsonAccess .field x key])) (.assign item (.binary .sub x key) .done)
  let plan := Advanced.Expr.literal (.text "Plan")
  let children := Advanced.Expr.literal (.text "Plans")
  let test := Advanced.Expr.binary .eq
    (.cast (.jsonAccess .fieldText x (.literal (.text "Node Type"))) ⟨.text,[]⟩) (.literal (.text "Incremental Sort"))
  let take := PLProgram.assign output (.concat (localRef output) x) .done
  let node := PLProgram.branch (.jsonExistence .key x children) (move children) .done
    (.branch test take .done .done)
  guard (arms == .whenArm [.literal (.text "array")] (.branch (nonempty x) (enqueue x) .done .done)
    (.whenArm [.literal (.text "object")] (.branch (.jsonExistence .key x plan) (move plan) node .done) .missing))
  return ()

private def explainPlan (r : Routine) (b : PLProgram) : Option Entry := do
  let _ ← planTraversal? r b
  return ⟨explainSelect,.ok "EXPLAIN produces one JSON document. Its Result node has no children and does not match Incremental Sort. The queue empties and the result is an empty JSONB array."⟩

/-- The aggregate produces one bounded text literal. It contains only
digits, the two separators and floating-point punctuation. Reparse the
command with a non-null literal and check both the column and CHECK. -/
private def temporaryCheck (b : PLProgram) : Option String := do
  let .executeSQL (.runtime (.call ["format"] [.literal (.text fmt),.scalarQuery q])) [] .discard .done := b | none
  let .select s := q.body | none
  let some (.rangeFunction (.call ["generate_series"] [.literal (.int 1),.literal (.int n)])
    (some rel) [col] false false) := s.source | none
  guard (simpleNames [rel] && simpleNames [col] && n > 0 && n ≤ 1024 && q == {body := .select s})
  let part := Advanced.Expr.concat (.concat (.cast (.column (some rel) col none) ⟨.text,[]⟩)
    (.literal (.text ":"))) (.cast (.call ["random"] []) ⟨.text,[]⟩)
  guard (s == {source := s.source,items := [.expression (.call ["string_agg"] [part,.literal (.text "|")]) none]})
  let [pre,post] := fmt.splitOn "%L" | none
  guard (!pre.contains '%' && !post.contains '%' && fmt.toList.all fun c =>
    c.isAlphanum || c.isWhitespace || ['_','(',')','<','%'].contains c)
  let .createTable t ← singleCommand (pre ++ "'1:0.5'" ++ post) | none
  let [c] := t.columns | none
  let test := Advanced.Expr.binary .lt (localRef c.name) (.literal (.text "1:0.5"))
  let rule : TableRule := ⟨none,.check test,[]⟩
  let options : CreateTableOptions :=
    {persistence := .temporary, onCommit := some .drop, declarations := [.column c [rule]]}
  guard (simpleNames [t.name,c.name] && !relationNames.contains t.name &&
    c == ({name := c.name,type := ⟨.text,[]⟩} : Advanced.Column) &&
    t == {name := t.name,columns := [c],options := options})
  return "A nonempty integer series and random() give a bounded text aggregate. FORMAT quotes it as one CHECK operand in an empty temporary table dropped at commit."

/-- A two-byte UTF-8 scalar above the C1 controls is legal literal XML
character data. Its XPath text node is the same code point after conversion. -/
private def utf8Pair (s : String) : Bool := Id.run do
  let ['\\','x',a,b,c,d] := s.toLower.toList | return false
  let hex := "0123456789abcdef".toList
  unless [a,b,c,d].all hex.contains do return false
  let lead := 16 * hex.idxOf a + hex.idxOf b
  let trail := 16 * hex.idxOf c + hex.idxOf d
  return s.startsWith "\\x" && 194 ≤ lead && lead ≤ 223 && 128 ≤ trail && trail ≤ 191 &&
    (lead > 194 || trail ≥ 160)

def xpathText (b : PLProgram) : Option String := do
  let .handled ds (.branch test skip .done (.assign code (.call ["convert_from"] [.literal (.text bytes),encoding])
    (.assign dest (.call ["xpath"] [.literal (.text "text()"),operand])
      (.branch unequal (.raiseMessage .exception _ terms .done) .done .done)))) hs .done := b | none
  let [.scalar decl,_,_] := ds | none
  let header := decl.name
  guard (simpleNames [header,code,dest] && utf8Pair bytes && encoding == .literal (.text "UTF8") &&
    ds == [.scalar {name := header,type := ⟨.text,[]⟩,initializer := some (.literal (.text "<?xml version=\"1.0\" encoding=\"ISO-8859-1\"?>"))},
      scalarLocal code .text,scalarLocal dest (.array (.named none "xml"))])
  let setting := Advanced.Expr.call ["current_setting"] [.literal (.text "server_encoding")]
  let .raiseMessage .log _ [observed] (.returnVoid .done) := skip | none
  guard (test == .binary .ne setting encoding && observed == setting)
  let ch := localRef code
  let doc := Advanced.Expr.concat (.concat (.concat (localRef header) (.literal (.text "<x>"))) ch) (.literal (.text "</x>"))
  let first := Advanced.Expr.subscript (localRef dest) [.index (.literal (.int 1))]
  let value := Advanced.Expr.cast first ⟨.text,[]⟩
  guard (operand == .cast doc ⟨.named none "xml",[]⟩ && unequal == .binary .ne ch value &&
    terms == [ch,.call ["convert_to"] [ch,encoding],first,.call ["convert_to"] [value,encoding]])
  let selected ← choose "0A000" hs
  let .raiseMessage .log _ [message] .done := selected.action | none
  guard (message == localRef "sqlerrm")
  return "UTF-8 conversion produces one XML character. XPath text() returns it unchanged on a UTF8 server, or the selected handler consumes feature_not_supported."

/-- A fully typed query can still require a server setting at first use.
Keep these invocation checks independent of the type checker's diagnostics. -/
def typedInvocation? (statement : Advanced.Statement) :
    Option (String × Except SelectContract.Diagnostic String) := do
  let .routine r := statement | none
  let .plpgsql b := r.body | none
  guard (r.schema.isNone && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    (RoutineContract.triggerKind? r).isNone)
  let entry ← logicalSlot r b
  return (entry.condition, entry.result)

private def invocationEntry (statement : Advanced.Statement) (reason : String) : Option Entry := do
  let .routine r := statement | none
  let .plpgsql b := r.body | none
  guard (r.schema.isNone && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  if let some kind := RoutineContract.triggerKind? r then
    guard (r.arguments.isEmpty && r.properties.isEmpty)
    if kind == .event then
      guard (reason == "function_signature" || reason == "table_function_descriptor")
      return ← rewriteEvent b <|> eventLookup r b
    guard (kind == .data)
    match reason with
    | "plpgsql_expression" | "plpgsql_dynamic_sql" =>
      return ← lookupRow r b <|> rowResult b <|> depthFiring b <|> truncation b <|> metadataInsert r.name b
    | "cte_row_sources" => copyProgress b
    | "cast_type" | "function_signature" => metadataInsert r.name b
    | "pg_scalar_operands" => return ← rowResult b
    | "plpgsql_assignment_cast" => return ← triggerArguments b
    | _ => none
  else
    match reason with
    | "routine_polymorphic_invocation" => do
      guard (r.name != "probe_metal" && !routineNames.contains r.name)
      return ⟨← Polymorphic.condition? r,.ok "The concrete signature, parameter and local bindings, and result or OUT fields are checked for each listed call."⟩
    | "routine_property" => strictBackend r b
    | "routine_plpgsql_arguments" => eachArray r b
    | "function_signature" | "plpgsql_assignment_cast" => simpleParameter r b <|> callPrefix r b
    | "plpgsql_expression" => callPrefix r b
    | "cast_type" => tempExtension r b
    | "routine_signature" => observesRewrite r b <|> callPrefix r b <|> classQuery r b
    | "table_function_descriptor" => logicalSlot r b
    | "plpgsql_record_assignment" | "plpgsql_return_record" => recordReturn r b
    | "plpgsql_dynamic_sql" | "plpgsql_setting" => dynamicRows r b <|> estimateRows r b <|> classQuery r b <|> explainPlan r b
    | "ddl_shape" => tempSum r b <|> temporaryView r b
    | _ => none

def entryCondition? (statement : Advanced.Statement) (reason : String) : Option String :=
  (invocationEntry statement reason).map Entry.condition

/-- Resolve only missing invocation judgments. A trigger is assessed on a
real firing, never as a direct SQL function call. -/
def decide? (statement : Advanced.Statement) (reason : String) :
    Option (Except SelectContract.Diagnostic String) := do
  if let some d := refute? statement reason then return .error d
  if let some entry := invocationEntry statement reason then return entry.result
  match statement with
  | .doBlock b =>
    if reason == "function_signature" then
      if let some d := missingArgument b then return .error d
      return .ok (← addressLoop b)
    if reason == "plpgsql_query_assignment" then return .ok (← addressLoop b)
    if reason == "plpgsql_local_type" then return .ok (← xpathText b)
    if reason == "literal_input" then return .error (← arrayOverflow b)
    if reason == "plpgsql_dynamic_sql" then return .ok (← createLocale b <|> innerDivision b <|> temporaryCheck b)
    guard (reason == "guc.catalog")
    return .ok (← ioControl b)
  | .routine r =>
    let .plpgsql b := r.body | none
    if let some outcome := extendedRoutine r b reason then return outcome
    if RoutineContract.triggerKind? r == some .event then
      guard (reason == "table_function_descriptor")
      return .ok (← eventNotice r b)
    if RoutineContract.triggerKind? r == some .data then
      guard (r.arguments.isEmpty && r.properties.isEmpty)
      if ["plpgsql_field_assignment","plpgsql_expression"].contains reason then
        return .ok (← fieldFiring r b).condition
      if ["plpgsql_dynamic_sql","plpgsql_trigger_site"].contains reason then
        return .error (← triggerDDL b)
      if reason == "plpgsql_cursor_value" then
        -- Functional notation can also read a column of the input row.
        -- This refutation is for the stated public.probe(i integer) firing.
        let .assign "new" (.call [name] [.column none "new" none]) _ := b | none
        guard (name != "i" && name != probeSite.table)
        return .error (← missingCall {self := some r.name, scalars := ["new"]} [name]
          [.column none "new" none]).diagnostic
      if reason == "routine_plpgsql_fallthrough" && (directFallthrough b).isSome then
        return .error ⟨"postgresql.2F005", "The trigger reaches its end without a RETURN."⟩
      if let .perform (.call path []) _ := b then
        guard (reason == "function_signature")
        return .error (← missingCall {self := some r.name} path []).diagnostic
      none
    else if reason == "materialization.catalog" then
      return .ok (← materialization r b)
    else if reason == "routine_signature" then
      guard (r.arguments.all (·.mode == .output) && (r.result matches .setOf _) &&
        r.defaults.isEmpty && r.properties.isEmpty)
      let .returnRows q .done := b | none
      guard (q.ctes.isEmpty && !q.recursive)
      let .select sel := q.body | none
      guard (sel.source matches some (.table ..) | some (.join _ (.table ..) _ _))
      let some (.noRelation name) := QueryLookup.refute? q | none
      return .error (Failure.lookup (.noRelation name)).diagnostic
    else
      guard (["routine_plpgsql_fallthrough","function_signature","nonvolatile_function_body",
        "plpgsql_expression","plpgsql_nullable_value","table_function_descriptor"].contains reason)
      handled r b
  | _ => none

end SQLean.PLpgSQL.Initial
