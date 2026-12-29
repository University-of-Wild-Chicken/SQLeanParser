import SQLean.PLpgSQL.FreshRegistration
import SQLean.PLpgSQL.Initial

/-!
First SQL lookup after a fresh application registration. The catalog now
contains the new function as well as the declared application routines.
An absent callee can reject entry or transfer control to a checked handler.
This module never draws an absence conclusion from a table list alone.
-/
namespace SQLean.PLpgSQL.RegisteredCall
open Advanced InitialCatalog FreshRegistration
open Lean (Json toJson)

inductive Site where
  | perform | result | assignment | field | selectInto | rangeArgument

def Site.text : Site → String
  | .perform => "perform"
  | .result => "return"
  | .assignment => "assignment"
  | .field => "field-selection"
  | .selectInto => "select-into"
  | .rangeArgument => "range-function-argument"

structure Call where
  name : Name
  args : List Advanced.Expr
  site : Site

/-- Only inert statements precede the call. In a range function the
argument transforms before the outer function and the SELECT list.
No descent into a conditional arm, a loop body or an unknown query. -/
def first? (s : Initial.Scope) : PLProgram → Option Call
  | .skip next => first? s next
  | .raiseMessage .notice msg [] next => do
    guard (!msg.contains '%')
    first? s next
  | .perform (.call [n] args) _ => some ⟨n,args,.perform⟩
  | .returnValue (.call [n] args) _ => some ⟨n,args,.result⟩
  | .assign dest (.call [n] args) _ => do
    guard (s.scalars.contains dest)
    return ⟨n,args,.assignment⟩
  | .assign dest (.fieldSelect (.call [n] args) _) _ => do
    guard (s.scalars.contains dest)
    return ⟨n,args,.field⟩
  | .selectInto [.call [n] args] _ [dest] none _ => do
    guard (s.scalars.contains dest)
    return ⟨n,args,.selectInto⟩
  | .forQuery none [dest] q _ _ => do
    guard (s.scalars.contains dest && q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
    let .select sel := q.body | none
    let some (.rangeFunction (.call [_] [.call [n] args]) _ [] false false) := sel.source | none
    return ⟨n,args,.rangeArgument⟩
  | _ => none

structure Entry where
  ctx : Context
  locals : Locals
  scope : Initial.Scope
  call : Call
  handlers : Option (PLHandlers × PLProgram)

/-- The scope includes positional aliases. A local can hide a parameter.
Uninitialized records do not qualify as safe scalar arguments. -/
def entry? (r : Routine) : Option Entry := do
  let .plpgsql block := r.body | none
  guard (r.schema.all (· == "public") && r.defaults.isEmpty &&
    r.properties.all (fun p => p matches .volatility "immutable" | .volatility "volatile" | .volatility "stable") &&
    r.arguments.all (·.mode == .input) && (RoutineContract.triggerKind? r).isNone &&
    (r.result matches .scalar _ | .voidFunction))
  let ctx ← RoutineContract.plContext? r
  guard (ctx.rowResult.isNone && ctx.arguments.length == r.arguments.length +
    (r.arguments.filter (·.name.isSome)).length)
  let (ds,action,handlers) := match block with
    | .handled ds a hs next => (ds,a,some (hs,next))
    | .declared ds (.handled [] a hs next) .done => (ds,a,some (hs,next))
    | .declared ds a .done => (ds,a,none)
    | b => ([],b,none)
  let mut locals := ctx.entryLocals
  let mut names : List Name := []
  for d in ds do
    let n ← match d with
      | .scalar v => some v.name
      | .recordVar n => some n
      | _ => none
    guard (TableNamespace.idOK n && !n.startsWith "$" && !names.contains n)
    names := n :: names
    match d with
    | .scalar v =>
      guard (!v.constant && !v.notNull && v.type.modifiers.isEmpty)
      let ty ← localScalarType v.type
      match v.type.name,v.initializer with
      | _,none => pure ()
      | .jsonb,some (.cast (.literal (.text "[]")) ⟨.jsonb,[]⟩) => pure ()
      | _,_ => none
      locals := bindLocal locals v ty
    | .recordVar _ =>
      guard handlers.isNone
      locals := withoutScalar locals n
    | _ => none
  let s : Initial.Scope := {self := some r.name,scalars := locals.map (·.name)}
  return ⟨ctx,locals,s,← first? s action,handlers⟩

/-- Keep the selected arm, its typed derivation and its termination
premise. An unchecked or nonmatching handler stays unresolved. -/
inductive Route (e : Entry) where
  | escape (unprotected : e.handlers = none)
  | recovered (protectedBy : e.handlers = some (hs,next)) (known : knownHandlers hs = true)
      (handler : Initial.Recovery e.ctx e.locals "42883" hs next)

def route? (e : Entry) : Option (Route e) := do
  match h : e.handlers with
  | none => return .escape h
  | some (hs,next) =>
    if k : knownHandlers hs then
      return .recovered h k (← Initial.recovery e.ctx e.locals "42883" hs next)
    none

structure Witness (env source : String) where
  routine : Routine
  input : Input env source routine
  installed : Installed input
  entry : Entry
  activated : entry? routine = some entry
  route : Route entry
  stock : Initial.missingCall entry.scope [entry.call.name] entry.call.args =
    some (.lookup (.noRoutine entry.call.name))
  distinct : input.header.name ≠ entry.call.name
  old : input.registry.definitions.all (fun r => r.name != entry.call.name) = true
  types : input.names.types = []
  relations : input.names.relations = []

/-- Even a one-argument call can resolve as a type conversion. Include
relation row types in the alternatives as well as the just-inserted row. -/
inductive Candidate (w : Witness env source) : Prop where
  | self (equal : w.installed.cert.registration.certificate.row.name = w.entry.call.name)
  | prior (member : old ∈ w.input.registry.definitions) (equal : old.name = w.entry.call.name)
  | builtin (member : w.entry.call.name ∈ routineNames)
  | castType (member : w.entry.call.name ∈ catalogNames)
  | declaredType (member : (schema,w.entry.call.name) ∈ w.input.names.types)
  | rowType (member : (schema,w.entry.call.name) ∈ w.input.names.relations)

theorem Witness.absent (w : Witness env source) : ¬ Candidate w := by
  have stock := Initial.missingCall_bound w.stock
  intro c
  cases c with
  | self h => exact w.distinct (w.installed.identity.1.symm.trans h)
  | prior member h => exact bne_iff_ne.mp (List.all_eq_true.mp w.old _ member) h
  | builtin member => exact stock.2.1 member
  | castType member => exact stock.2.2.1 member
  | declaredType member => simp [w.types] at member
  | rowType member => simp [w.relations] at member

def Witness.handled (w : Witness env source) : Bool :=
  match w.route with | .escape _ => false | .recovered .. => true

theorem Witness.recovery (w : Witness env source) (ok : w.handled = true) :
    ∃ hs next, w.entry.handlers = some (hs,next) ∧
      Nonempty (Initial.Recovery w.entry.ctx w.entry.locals "42883" hs next) := by
  unfold handled at ok
  cases route : w.route with
  | escape => simp [route] at ok
  | recovered h _ handler => exact ⟨_,_,h,⟨handler⟩⟩

def check? (env source : String) (r : Routine) (reason : String) : Option (Witness env source) := do
  guard (["function_signature","plpgsql_expression","nonvolatile_function_body"].contains reason)
  let some ⟨a,i,.accept ok⟩ := FreshRegistration.check? env source r | none
  match activated : entry? a with
  | none => none
  | some e =>
    match stock : Initial.missingCall e.scope [e.call.name] e.call.args with
    | none => none
    | some _ =>
      have missing := stock.trans (congrArg some (Initial.missingCall_bound stock).2.2.2)
      if h : i.header.name ≠ e.call.name ∧ i.registry.definitions.all (fun old => old.name != e.call.name) = true ∧
          i.names.types = [] ∧ i.names.relations = [] then
        return ⟨a,i,ok,e,activated,← route? e,missing,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
      none

def Witness.diagnostic (w : Witness env source) : SelectContract.Diagnostic :=
  (Initial.Failure.lookup (.noRoutine w.entry.call.name)).diagnostic

def Witness.report (w : Witness env source) : Json :=
  Json.mkObj [("callee",toJson w.entry.call.name),("arguments",toJson w.entry.call.args.length),
    ("site",toJson w.entry.call.site.text),("sqlstate","42883"),("handled",toJson w.handled)]

def conditions := FreshRegistration.conditions.take 2 ++ [
  "First entry after registration with the same complete routine and type inventories, effective public search path and stock PostgreSQL 16.15 system objects. No temporary objects or intervening catalog changes.",
  "The function is invoked with well-typed arguments and normal resources. No hooks, cancellation, diagnostics failures or caller-dependent side effects intervene."]

end SQLean.PLpgSQL.RegisteredCall
