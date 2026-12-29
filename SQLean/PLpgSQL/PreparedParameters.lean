import SQLean.PLpgSQL.ViewInspections

/-! Variable external parameters in dynamically prepared queries.
The first coercion fixes a slot's type OID, including when slots appear
out of order. Later uses are checked against that binding. In particular,
a later cast is a conversion, not a second declaration. -/
namespace SQLean.PLpgSQL.PreparedParameters
open Advanced SelectContract SessionCommand
open Lean (Json toJson)

structure Use where
  index : Nat
  hint : Option DataType
  deriving Repr, DecidableEq

private def stockLabel (t : ScalarType) :=
  ViewInspections.exposed ⟨"",⟨t,true⟩,t.defaultCollation⟩

private def oidType (t : DataType) : Option DataType := do
  let a ← concreteType t
  let b := a.unmodified
  guard (stockLabel b && concreteType b.dataType == some b)
  return b.dataType

/-- Only resolve an unknown operand against an unambiguous integer or
Boolean peer. The full query checker still has to derive the operator. -/
private def peer (op : BinOp) : Advanced.Expr → Option DataType
  | .literal (.int n) => do
    guard (![BinOp.and,.or].contains op && n ≥ 0 && n ≤ 9223372036854775807)
    return if n ≤ 2147483647 then ⟨.int,[]⟩ else ⟨.bigInt,[]⟩
  | .literal (.bool _) => do
    guard (![BinOp.add,.sub,.mul,.div,.mod].contains op)
    return ⟨.bool,[]⟩
  | _ => none

def uses : Nat → Advanced.Expr → Option (List Use)
  | 0, _ => none
  | _+1, .parameter (.numbered i) => some [⟨i,none⟩]
  | _+1, .cast (.parameter (.numbered i)) t => do return [⟨i,some (← oidType t)⟩]
  | _+1, .unary .not (.parameter (.numbered i)) => some [⟨i,some ⟨.bool,[]⟩⟩]
  | _+1, .binary op (.parameter (.numbered i)) (.literal v)
  | _+1, .binary op (.literal v) (.parameter (.numbered i)) =>
    if v matches .text _ then none else some [⟨i,peer op (.literal v)⟩]
  | n+1, .binary _ x y => do return (← uses n x) ++ (← uses n y)
  | n+1, .cast x _ | n+1, .unary _ x | n+1, .isNull x _ => uses n x
  | _+1, .null | _+1, .literal (.bool _) | _+1, .literal (.int _) => some []
  | _,_ => none

private def projection : Advanced.SelectItem → Option (List Use)
  | .expression e _ => uses 64 e
  | _ => none

def occurrences (q : Advanced.Query) : Option (List Use) := do
  match q.body with
  | .select s =>
    guard (q == { body := .select { items := s.items, whereClause := s.whereClause } })
    let items := (← s.items.mapM projection).flatten
    let filter ← match s.whereClause with
      | some (.parameter (.numbered i)) => pure [Use.mk i (some ⟨.bool,[]⟩)]
      | some e => uses 64 e
      | none => pure []
    return items ++ filter
  | .values rows =>
    guard (q == {body := .values rows})
    return (← rows.flatten.mapM (uses 64)).flatten
  | _ => none

def lookup (s : ParameterEnv) (i : Nat) : Option ParameterBinding :=
  s.find? (·.index == i)

/-- A bare unknown is outside this rule. It must never be retroactively
assigned a type just because a subsequent expression forces one. -/
inductive Step (s : ParameterEnv) (u : Use) : ParameterEnv → Prop where
  | reuse (known : lookup s u.index = some prior) : Step s u s
  | first (fresh : lookup s u.index = none) (hint : u.hint = some t) :
      Step s u (⟨u.index,t,true⟩ :: s)

inductive Inference : ParameterEnv → List Use → ParameterEnv → Prop where
  | nil : Inference s [] s
  | cons (bound : 0 < u.index ∧ u.index ≤ 65535) (one : Step s u next)
      (tail : Inference next us last) : Inference s (u :: us) last

theorem Step.unique (h : Step s u a) (g : Step s u b) : a = b := by
  cases h <;> cases g <;> simp_all

theorem Inference.unique (h : Inference s us a) (g : Inference s us b) : a = b := by
  induction h with
  | nil => cases g; rfl
  | cons _ step _ ih =>
    cases g with
    | cons _ next rest =>
      cases step.unique next
      exact ih rest

theorem Inference.fixed (h : Inference s us a) (slot : lookup s i = some b) :
    lookup a i = some b := by
  induction h with
  | nil => exact slot
  | @cons _ u _ _ _ _ step _ ih =>
    apply ih
    cases step with
    | reuse => exact slot
    | first fresh _ =>
      have ne : u.index ≠ i := by rintro rfl; simp [fresh] at slot
      simp [lookup,ne] at slot ⊢
      exact slot

theorem Inference.covers (h : Inference s us a) (slot : u ∈ us) :
    ∃ b, lookup a u.index = some b := by
  induction h with
  | nil => simp at slot
  | @cons _ use _ _ _ _ step tail ih =>
    rcases List.mem_cons.mp slot with same | later
    · subst u
      cases step with
      | reuse known => exact ⟨_,tail.fixed known⟩
      | @first t _ _ =>
        exact ⟨⟨use.index,t,true⟩,tail.fixed (by simp [lookup])⟩
    · exact ih later

def infer? (s : ParameterEnv) : (us : List Use) → Option {a // Inference s us a}
  | [] => some ⟨s,.nil⟩
  | u :: us => do
    if ok : 0 < u.index ∧ u.index ≤ 65535 then
      match known : lookup s u.index with
      | some _ =>
        let next ← infer? s us
        return ⟨next.val,.cons ok (.reuse known) next.property⟩
      | none =>
        match hint : u.hint with
        | none => none
        | some t =>
          let next ← infer? (⟨u.index,t,true⟩ :: s) us
          return ⟨next.val,.cons ok (.first known hint) next.property⟩
    else none


def indexes (env : ParameterEnv) : List Nat := List.range' 1 ((env.map (·.index)).max?.getD 0)

def signature (env : ParameterEnv) (slots : List Nat) : Option (List DataType) :=
  slots.mapM fun i => (lookup env i).map (·.type)

theorem incomplete (absent : lookup env i = none) (atSlot : i ∈ slots) :
    signature env slots = none := by
  induction slots with
  | nil => simp at atSlot
  | cons h t ih =>
    rcases List.mem_cons.mp atSlot with same | tail
    · subst h; simp [signature,absent]
    · have no := ih tail
      unfold signature at no ⊢
      simp only [List.mapM_cons,no]
      cases lookup env h <;> rfl

def inferred (d : PreparedQuery) (ts : List DataType) : PreparedQuery :=
  {d with types := ts, writtenTypes := []}

open PreparedContract in
theorem noBlindExecute {d : PreparedQuery} {cols : List OutputColumn}
    (required : d.types ≠ []) :
    ¬ Transition p [] [⟨d,cols⟩] (.execute d.name []) out after := by
  intro step
  cases step with
  | @execute _ entry _ found _ args =>
    simp [named] at found
    subst entry
    change ArgumentsValid p [] (effectiveOperands d.types []) d.types at args
    cases types : d.types with
    | nil => contradiction
    | cons t rest =>
      rw [types] at args
      cases args

structure Scan (d : PreparedQuery) where
  query : Advanced.Query
  body : d.body = .query query
  refs : List Use
  occurrences : PreparedParameters.occurrences query = some refs
  nonempty : refs ≠ []
  env : ParameterEnv
  binds : Inference (PreparedContract.parameters d) refs env

/-- Plain EXPLAIN without GENERIC_PLAN analyzes the SQL text again, with
no external bindings. Even a correctly installed plan cannot supply one. -/
def Supplies (env : ParameterEnv) (refs : List Use) :=
  ∀ u ∈ refs, ∃ b, lookup env u.index = some b

theorem Scan.supplies (s : Scan d) : Supplies s.env s.refs := fun _ m => s.binds.covers m

theorem Scan.noStandalone (s : Scan d) : ¬ Supplies [] s.refs := by
  intro covers
  obtain ⟨ref,member⟩ := List.exists_mem_of_ne_nil _ s.nonempty
  have no := covers ref member
  simp [lookup] at no

/-- A gap refers to an untyped, lower-numbered slot, even if every
actual occurrence is well typed. No arbitrary type is invented for it. -/
inductive Outcome (p : Profile) {d : PreparedQuery} (s : Scan d) where
  | missing (i : Nat) (needed : i ∈ indexes s.env) (hole : lookup s.env i = none)
      (query : SelectContract.Certificate p [] s.env s.query)
  | installed (types : List DataType) (dense : signature s.env (indexes s.env) = some types)
      (required : types ≠ []) (cols : List OutputColumn)
      (valid : PreparedContract.DefinitionValid p [] (inferred d types) cols)

theorem Scan.gap {s : Scan d} (needed : i ∈ indexes s.env) (hole : lookup s.env i = none)
    (alternative : Inference (PreparedContract.parameters d) s.refs other) :
    signature other (indexes other) = none := by
  rw [← s.binds.unique alternative]
  exact incomplete hole needed

open PreparedContract in
theorem Scan.lifecycle (s : Scan d) (required : types ≠ [])
    (valid : DefinitionValid p [] (inferred d types) cols) :
    Cycle p (inferred d types) false cols ∧
    ∀ out after, ¬ Transition p [] [⟨inferred d types,cols⟩] (.execute d.name []) out after := by
  refine ⟨cycle valid (q := s.query) s.body (by simp), ?_⟩
  intro out after
  exact noBlindExecute (d := inferred d types) required

def scan? (d : PreparedQuery) : Option (Scan d) := do
  guard (d.writtenTypes.isEmpty && d.types.all fun t =>
    t.modifiers.isEmpty && (concreteType t).any stockLabel)
  match body : d.body with
  | .query q =>
    match os : occurrences q with
    | some refs =>
      if var : refs ≠ [] then
        guard (refs.all fun u => u.index ≤ 256)
        let b ← infer? (PreparedContract.parameters d) refs
        return ⟨q,body,refs,os,var,b.val,b.property⟩
      none
    | none => none
  | _ => none

def outcome? (p : Profile) {d : PreparedQuery} (s : Scan d) (fuel : Nat) : Option (Outcome p s) := do
  match sig : signature s.env (indexes s.env) with
  | some ts =>
    if required : ts ≠ [] then
      let cert ← (PreparedContract.checkDefinition p [] (inferred d ts) fuel).toOption
      guard (cert.val.all ViewInspections.exposed)
      return .installed ts sig required cert.val cert.property
    none
  | none =>
    let i ← (indexes s.env).find? (fun i => (lookup s.env i).isNone)
    if needed : i ∈ indexes s.env then
      if hole : lookup s.env i = none then
        return .missing i needed hole (← (SelectContract.checkQuery p [] s.env s.query fuel).toOption)
    none


/-- The flag controls whether EXECUTE is actually reached. If that
statement can fail after PREPARE, insist on the guarded cleanup handler,
not just a bare RETURN SQLSTATE. Phase frames use separate handlers and
reach the unconditional DEALLOCATE after both attempts. -/
inductive Route (r : Routine) (plan : Plan) (input : Inputs) : Bool → Prop where
  | prepareOnly (plain : plan.executes = false) (one : plan.explains = false) :
      Route r plan input false
  | flagged (test : input.extra = .flag b) (branch : plan.executes = true)
      (one : plan.explains = false) (cleanup : ∃ k body handler,
        r.body = .plpgsql (.handled [.scalar k] body handler .done)) :
      Route r plan input b
  | phases (explain : plan.explains = true) (run : plan.executes = true) : Route r plan input true

def route? (r : Routine) (plan : Plan) (input : Inputs) : Option {run // Route r plan input run} := do
  match expl : plan.explains, ex : plan.executes with
  | false,false => return ⟨false,.prepareOnly ex expl⟩
  | true,true => return ⟨true,.phases expl ex⟩
  | false,true =>
    match flag : input.extra, body : r.body with
    | .flag b, .plpgsql (.handled [.scalar _] _ _ .done) =>
      return ⟨b,.flagged flag ex expl ⟨_,_,_,body⟩⟩
    | _,_ => none
  | _,_ => none

structure Certificate (p : Profile) (r : Routine) (src : String) where
  input : Inputs
  binding : inputs? src = some input
  plan : Plan
  frame : extract r input = some plan
  run : Bool
  route : Route r plan input run
  scan : Scan plan.definition
  result : Outcome p scan

def check? (p : Profile) (r : Routine) (src : String) (fuel : Nat) :
    Option (Certificate p r src) := do
  match binding : inputs? src with
  | some input =>
    match frame : extract r input with
    | some plan =>
      let run ← route? r plan input
      let scan ← scan? plan.definition
      return ⟨input,binding,plan,frame,run.val,run.property,scan,← outcome? p scan fuel⟩
    | none => none
  | none => none

def Outcome.missingSlot {s : Scan d} : Outcome p s → Option Nat
  | .missing i .. => some i
  | .installed .. => none

open PreparedContract in
/-- A successful PREPARE corresponds exactly to a dense inferred
signature and an actual installation/deallocation sequence. Neither a
different choice of first use nor a zero-operand execution is possible. -/
theorem Outcome.prepared_iff {s : Scan d} (o : Outcome p s) :
    o.missingSlot = none ↔
      ∃ env ts cols, Inference (parameters d) s.refs env ∧
        signature env (indexes env) = some ts ∧
        Cycle p (inferred d ts) false cols ∧
        ∀ out after, ¬ Transition p [] [⟨inferred d ts,cols⟩] (.execute d.name []) out after := by
  cases o with
  | missing i needed hole _ =>
    constructor
    · simp [missingSlot]
    · rintro ⟨env,_,_,binds,dense,_⟩
      rw [Scan.gap needed hole binds] at dense
      contradiction
  | installed ts dense required cols valid =>
    constructor
    · intro _
      exact ⟨s.env,ts,cols,s.binds,dense,s.lifecycle required valid⟩
    · intro _
      rfl

def Certificate.report {p r src} (c : Certificate p r src) : Json :=
  let missing := c.result.missingSlot
  let params := match c.result with
    | .missing .. => none
    | .installed ts .. => some (ts.map fun t => (concreteType t).map ViewInspections.display)
  let output := match c.result with
    | .missing .. => none
    | .installed _ _ _ cols _ => some (cols.map fun (col : OutputColumn) => ViewInspections.formatType col.type.base)
  let prepare := if missing.isSome then "42P18" else "00000"
  let plan := if missing.isNone && c.plan.explains then some "42P02" else none
  let execute := if missing.isNone && c.run then some "42601" else none
  let cleanup := if missing.isSome then none
    else if c.run && !c.plan.explains then some "handler" else some "normal"
  let result := if c.plan.explains then
      Json.mkObj [("prepare",toJson prepare),("plan",toJson plan),("execute",toJson execute)]
    else toJson (execute.getD prepare)
  Json.mkObj [("parameterTypes",toJson params),("outputTypes",toJson output),
    ("missingParameter",toJson missing),("prepare",toJson prepare),("plan",toJson plan),
    ("execute",toJson execute),("deallocate",toJson cleanup),("returned",result)]

end SQLean.PLpgSQL.PreparedParameters
