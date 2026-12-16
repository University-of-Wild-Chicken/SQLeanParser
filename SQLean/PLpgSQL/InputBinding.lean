import SQLean.InitialCatalog.SignatureObligation
import SQLean.PLpgSQL.BodyDefect
import SQLean.PLpgSQL.BodyEffects
import SQLean.PLpgSQL.BodyTransfer

/-!
A PL/pgSQL declaration may repeat an absent input type in another
argument or the result. Isolate a single substitution and check its
application against the actual signature algorithm. A projected binding
can discharge signature lookup alone. Body compilation, domain checks
and actual function/operator resolution need separate evidence.
-/
namespace SQLean.PLpgSQL.InputBinding

open Advanced LanguageRoutineContract
open InitialCatalog.SignatureObligation
open Lean (Json toJson)

inductive Slot where
  | same
  | fixed (oid : Nat)

def Slot.fill (oid : Nat) : Slot → Nat
  | .same => oid
  | .fixed known => known

structure Plan where
  target : Name
  rest : List Slot
  result : Slot

def Plan.apply (p : Plan) (oid : Nat) : List Nat × Nat × Bool :=
  (oid :: p.rest.map (Slot.fill oid), Slot.fill oid p.result, false)

theorem Plan.unique (p : Plan) {i j : Nat} (h : p.apply i = p.apply j) : i = j := by
  simpa [Plan.apply] using congrArg (fun x => x.1.head?) h

private def named (name : Name) : DataType := ⟨.named none name,[]⟩

private def slot? (s : State) (target : Name) (t : DataType) : Option Slot := do
  if t == named target then return .same
  let oid ← (typeOid s t).toOption
  return .fixed oid

private def plan? (s : State) (d : RoutineDeclaration) : Option Plan := do
  let ⟨_,⟨.named none t,[]⟩,.input⟩ :: args := d.arguments | none
  let rest ← args.mapM fun a => do
    guard (a.mode == .input)
    slot? s t a.type
  let result ← match d.result with
    | .voidFunction => some (.fixed 2278)
    | .scalar ty => slot? s t ty
    | _ => none
  return ⟨t,rest,result⟩

structure Header {source : String} {r : Routine} (bad : Rejected source r) where
  plan : Plan
  pattern : plan? bad.initial bad.decl = some plan
  absent : typeOid bad.initial (named plan.target) = .error (.sql "42704")

variable {source : String} {r : Routine} {bad : Rejected source r}

structure Filled (h : Header bad) (s : State) where
  oid : Nat
  admissible : legal s = true
  bound : typeOid s (named h.plan.target) = .ok oid
  linked : signature s bad.decl = .ok (h.plan.apply oid)

theorem Filled.unique {h : Header bad} {s : State} (x y : Filled h s) : x.oid = y.oid :=
  h.plan.unique (Except.ok.inj (x.linked.symm.trans y.linked))

theorem Header.unavailable (h : Header bad) (x : Filled h bad.initial) : False := by
  have clash := bad.rejected.symm.trans x.linked
  contradiction

def fill? (h : Header bad) (s : State) : Option (Filled h s) := do
  if legalOK : legal s = true then
    match resolved : typeOid s (named h.plan.target) with
    | .ok oid =>
      match checked : signature s bad.decl with
      | .ok actual =>
        if same : actual = h.plan.apply oid then
          return ⟨oid,legalOK,resolved,same ▸ checked⟩
        else none
      | _ => none
    | _ => none
  else none

/-- One counterfactual signature projection. A fresh OID in this model
is not a prediction about the OID allocator or the rest of pg_type. -/
def model (h : Header bad) (oid : Nat) (row : Bool) : State :=
  let extra : TypeBinding := ⟨oid,"public",h.plan.target,true,true,none,some row⟩
  {bad.initial with types := extra :: bad.initial.types, closedTypes := false}

private def header? (bad : Rejected source r) : Option (Header bad) := do
  match pattern : plan? bad.initial bad.decl with
  | none => none
  | some p =>
    match absent : typeOid bad.initial (named p.target) with
    | .error (.sql "42704") => return ⟨p,pattern,absent⟩
    | _ => none

theorem filled_iff (h : Header bad) (s : State) :
    (fill? h s).isSome = true ↔ Nonempty (Filled h s) := by
  constructor
  · intro yes
    obtain ⟨x,_⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨x⟩
  · rintro ⟨x⟩
    unfold fill?
    split
    · split
      · next oid found =>
        have eq := Except.ok.inj (found.symm.trans x.bound)
        subst oid
        split
        · next checked =>
          exact (by simp [Except.ok.inj (checked.symm.trans x.linked)])
        · next checked =>
          exact False.elim (checked _ x.linked)
      · next found =>
        exact False.elim (found _ x.bound)
    · next missing => exact False.elim (missing x.admissible)

private def operationTarget : BodyEffects.Operation → Option Name
  | .appendLabel t _ | .negateResult t _ | .equalArrays t | .compareField t _ _ => some t
  | _ => none

/-- The operation and the signature must use the same type variable. -/
inductive Use (r : Routine) (t : Name) where
  | identity (p : PLProgram) (body : r.body = .plpgsql p)
      (proof : BodyDefect.Identity r.arguments r.result p t)
  | state (proof : BodyEffects.StateProof r) (linked : proof.target = t)
  | operand (proof : BodyEffects.OperationProof r) (linked : operationTarget proof.plan = some t)
  | localDomain (proof : BodyTransfer.PositiveProof r) (linked : proof.target = t)
  | diagnostic (p : PLProgram) (body : r.body = .plpgsql p)
      (proof : BodyDefect.Derives r.arguments r.result p (.diagnosticRecord t))

private def use? (r : Routine) (t : Name) : Option (Use r t) := do
  if let some proof := BodyEffects.operationProof? r then
    if same : operationTarget proof.plan = some t then return .operand proof same
  if let some proof := BodyEffects.stateProof? r then
    if same : proof.target = t then return .state proof same
  if let some proof := BodyTransfer.positiveProof? r then
    if same : proof.target = t then return .localDomain proof same
  match body : r.body with
  | .plpgsql p =>
    if let some ⟨name,proof⟩ := BodyDefect.identity? r.arguments r.result p then
      if same : name = t then return .identity p body (same ▸ proof.down)
    let w ← BodyDefect.certify r.arguments r.result p
    match defect : w.issue with
    | .diagnosticRecord name =>
      if same : name = t then return .diagnostic p body (same ▸ defect ▸ w.proof)
      else none
    | _ => none
  | _ => none

private def profile {t : Name} : Use r t → String × Bool × String
  | .identity .. => ("identity",false,
      "Use one ordinary non-domain scalar for both input and result. Preserve the input, including NULL.")
  | .state proof _ => match proof.action with
    | .transition a b => ("transition",true,
        s!"Supply exactly two bigint fields {a} and {b}, working notices and checked bigint addition.")
    | .finish a b => ("finish",true,
        s!"Supply bigint fields {String.intercalate ", " (a :: b.toList)}, with stock division if used and narrowing to int4.")
  | .operand proof _ => match proof.plan with
    | .appendLabel .. => ("enum",false,
        "Supply an enum with stock label output and stock text concatenation within the text size limit.")
    | .negateResult _ fn => ("negate",false,
        s!"Resolve {fn} on the two ordinary input values with Boolean result. Negate that result only after a successful call.")
    | .equalArrays .. => ("array",false,
        "Supply a domain of one-dimensional integer arrays with lower bound one. Use stock array_eq on valid inputs.")
    | .compareField _ field _ => ("predicate",true,
        s!"Supply a composite with int4 field {field}, with successful stock row_to_json and notice delivery.")
    | _ => ("unreachable",false,"")
  | .localDomain .. => ("domain",false,
      "Use exactly an int4 domain with NOT NULL and CHECK (VALUE > 0), no default and a positive int4 argument.")
  | .diagnostic .. => ("diagnostic",true,
      "For the composite counterexample enable validator checks. A row is not a scalar GET DIAGNOSTICS destination (42601).")

private def describe (h : Header bad) (proof : Use r h.plan.target)
    (x : Filled h (model h 100000 (profile proof).2.1)) : Json :=
  let (rule,row,assumption) := profile proof
  let (args,result,_) := h.plan.apply x.oid
  Json.mkObj [("kind","input-binding"),("stage","signature"),("evidence","declarative-derivation"),
    ("routine",toJson r.name),("rule",toJson rule),("missingType",toJson h.plan.target),
    ("registration",Json.mkObj [("status","invalid"),("sqlstate","42704")]),
    ("invocation","unresolved"),
    ("signatureExample",Json.mkObj [("oid",toJson x.oid),("composite",toJson row),
      ("inputs",toJson args),("result",toJson result),("returnsSet",toJson false)]),
    ("conditions",toJson [
      "Fresh PostgreSQL 16.15 with an empty public schema, default search path, stock built-ins, PL/pgSQL and no interfering hooks.",
      "The synthetic OID illustrates signature substitution only. It makes no prediction of the assigned OID, successful validation or invocation."]),
    ("obligations",toJson [
      "Supply a visible ordinary type for the first argument and every repeated occurrence. Recheck the complete signature in the supplied catalog.",
      assumption,
      "For execution claims require successful registration and compilation, permissions, well-typed values, stock resolution and sufficient resources."])]

def report? (source : String) (stmt : Statement) : Option Json := do
  let .routine r := stmt | none
  let bad ← refusal? source r
  let h ← header? bad
  let proof ← use? r h.plan.target
  let x ← fill? h (model h 100000 (profile proof).2.1)
  return describe h proof x

end SQLean.PLpgSQL.InputBinding
