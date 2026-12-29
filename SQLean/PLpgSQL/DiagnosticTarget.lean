import SQLean.InitialCatalog.SignatureRegistration
import SQLean.PLpgSQL.InputBinding
import SQLean.PLpgSQL.CompositeReturn
import SQLean.PLpgSQL.StandaloneInvocation
import SQLean.PLpgSQL.DelayedCompilation

/-! A GET DIAGNOSTICS destination must be scalar. Resolve the first
parameter in two separate catalogs, then compile the same decoded body.
A missing type, a rejected destination and deferred validation are three
different outcomes. -/
namespace SQLean.PLpgSQL.DiagnosticTarget
open Advanced LanguageRoutineContract PostgresScript.PLDefinition InitialCatalog
open Lean (Json toJson)
open DelayedCompilation (postponed)

variable {src stored n : String} {r : Routine} {decl : RoutineDeclaration} {s : State}

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def program (n : Name) : PLProgram :=
  .diagnostics false [(n,.rowCount)] (.returnVoid .done)

/-- Recover the first destination from both the decoded syntax and
the compiler's operand projection. No initializer precedes the write. -/
structure Operand (stored : String) (n : Name) where
  parsed : Advanced.parsePLBlock stored = .ok (program n)
  parts : SourceBlock
  read : sourceBlock? stored = some parts
  first : Step
  head : parts.steps.head? = some first
  operation : first.op = .diagnostic [n] true

private def operand? (stored : String) (n : Name) : Option (Operand stored n) := do
  match parsed : Advanced.parsePLBlock stored with
  | .ok (.diagnostics false [(m,.rowCount)] (.returnVoid .done)) =>
    let ⟨same⟩ ← requireProof (m = n)
    let ⟨parts,read⟩ ← (sourceBlock? stored).attach
    let ⟨first,head⟩ ← parts.steps.head?.attach
    let ⟨op⟩ ← requireProof (first.op = .diagnostic [n] true)
    return ⟨by subst m; exact parsed,parts,read,first,head,op⟩
  | _ => none

variable {operand : Operand stored n}

structure Scope (o : Operand stored n) (decl : RoutineDeclaration) (s : State) where
  ctx : CompileContext
  context : compileContext (some s) decl = some ctx
  locals : CompileContext
  bound : bindLocals? stored ctx (peel (program n)).1 o.parts.declarations = some (locals,[])

private def scope? (o : Operand stored n) (decl : RoutineDeclaration) (s : State) :
    Option (Scope o decl s) := do
  let ⟨ctx,context⟩ ← (compileContext (some s) decl).attach
  match bound : bindLocals? stored ctx (peel (program n)).1 o.parts.declarations with
  | some (locals,[]) => return ⟨ctx,context,locals,bound⟩
  | _ => none

structure Failure (o : Operand stored n) (decl : RoutineDeclaration) (s : State)
    extends Scope o decl s where
  record : locals.records.contains n = true
  blocked : locals.writable o.first = false
  failed : scopeError? stored locals o.parts.steps = some (0,"42601")
  issue : SelectContract.Diagnostic
  rejected : checkBlock stored (program n) ctx = .error (.invalid issue)
  code : issue.code = "postgresql.42601"

private def failure? (o : Operand stored n) (decl : RoutineDeclaration) (s : State) :
    Option (Failure o decl s) := do
  let scope ← scope? o decl s
  let ⟨record⟩ ← requireProof (scope.locals.records.contains n = true)
  let ⟨blocked⟩ ← requireProof (scope.locals.writable o.first = false)
  let ⟨failed⟩ ← requireProof (scopeError? stored scope.locals o.parts.steps = some (0,"42601"))
  match rejected : checkBlock stored (program n) scope.ctx with
  | .error (.invalid issue) =>
    let ⟨code⟩ ← requireProof (issue.code = "postgresql.42601")
    return ⟨scope,record,blocked,failed,issue,rejected,code⟩
  | _ => none

/-- Even changing the proposed output AST cannot supply a successful
assignment proof for the stored operand stream in this context. -/
theorem Scope.impossible (f : Scope operand decl s)
    (failed : scopeError? stored f.locals operand.parts.steps = some (0,"42601")) (block : PLProgram) :
    ¬ Nonempty (CompiledBlock stored block f.ctx) := by
  rintro ⟨p⟩
  have scope := p.scope
  rw [Option.some.inj (p.operands.symm.trans operand.read),Except.ok.inj (p.parsed.symm.trans operand.parsed),
      f.bound] at scope
  have same := (Prod.mk.inj (Option.some.inj scope)).1
  have ok := p.assignments
  rw [Option.some.inj (p.operands.symm.trans operand.read),← same,failed] at ok
  contradiction

theorem Scope.noRegistration (f : Scope operand decl s)
    (failed : scopeError? stored f.locals operand.parts.steps = some (0,"42601"))
    (header : Advanced.quotedRoutineHeader? src = some decl)
    (extracted : PostgresGrammar.quotedRoutineLiteral? src = some stored)
    (enabled : s.checkFunctionBodies = true) :
    ¬ Nonempty (RegisteredPL src r (some s)) := by
  rintro ⟨p⟩
  obtain ⟨defn⟩ := p.compiled ((congrArg State.checkFunctionBodies
    (Option.some.inj p.registration.supplied)).symm.trans enabled)
  have same := Option.some.inj (header.symm.trans defn.header)
  have bound := congrArg (compileContext (some s)) same
  have ctx := Option.some.inj ((f.context.symm.trans bound).trans defn.bound)
  apply f.impossible failed defn.block
  rw [ctx,Option.some.inj (extracted.symm.trans defn.extracted)]
  exact ⟨defn.compiled⟩

def shape : SignatureRegistration.Shape := ([17000],2278,false)

/-- A writable scalar alone does not authorize the statement. A visible
parameter can hide an unreserved word before the destination is read.
The check uses the actual AS text, since rendering can erase CURRENT. -/
inductive ScalarResult (outer : Advanced.parse src = .ok (.routine r))
    (stock : SignatureObligation.Rejected src r) (t : Name)
    (q : Scope operand stock.decl s) where
  | compiled (visible : diagnosticKeywordsVisible stored n = true)
      (accepted : scopeError? stored q.locals operand.parts.steps = none)
      (registration : SignatureRegistration.Certificate stock t false shape)
      (same : registration.state = s)
  | shadow (hidden : diagnosticKeywordsVisible stored n = false)
      (failed : scopeError? stored q.locals operand.parts.steps = some (0,"42601"))
      (issue : SelectContract.Diagnostic)
      (compile : checkBlock stored (program n) q.ctx = .error (.invalid issue))
      (code : issue.code = "postgresql.42601")
      (rejected : registerPL src r (some s) [] 1024 outer = .error (.invalid issue))

structure Scalar (outer : Advanced.parse src = .ok (.routine r))
    {stock : SignatureObligation.Rejected src r} (header : InputBinding.Header stock)
    (o : Operand stored n) where
  state : State
  projected : state = SignatureRegistration.model stock.initial header.plan.target false
  enabled : state.checkFunctionBodies = true
  integer : typeOid state ⟨.int,[]⟩ = .ok 23
  companion : typeOid state ⟨.array (.named none header.plan.target),[]⟩ = .ok 17001
  filled : InputBinding.Filled header state
  oid : filled.oid = 17000
  control : Scope o stock.decl state
  variableTarget : control.locals.variables.contains n = true
  writable : control.locals.writable o.first = true
  result : ScalarResult outer stock header.plan.target control

private def scalar? (outer : Advanced.parse src = .ok (.routine r))
    {stock : SignatureObligation.Rejected src r} (header : InputBinding.Header stock)
    (o : Operand stored n) : Option (Scalar outer header o) := do
  let t := header.plan.target
  let state := SignatureRegistration.model stock.initial t false
  let ⟨enabled⟩ ← requireProof (state.checkFunctionBodies = true)
  let filled ← InputBinding.fill? header state
  let ⟨oid⟩ ← requireProof (filled.oid = 17000)
  let control ← scope? o stock.decl state
  let ⟨target⟩ ← requireProof (control.locals.variables.contains n = true)
  let ⟨writable⟩ ← requireProof (control.locals.writable o.first = true)
  let result : ScalarResult outer stock t control ← do
    match visible : diagnosticKeywordsVisible stored n with
    | true =>
      let ⟨accepted⟩ ← requireProof (scopeError? stored control.locals o.parts.steps = none)
      let reg ← SignatureRegistration.certify? outer stock t false shape
      pure (.compiled visible accepted reg reg.projected)
    | false =>
      let ⟨failed⟩ ← requireProof (scopeError? stored control.locals o.parts.steps = some (0,"42601"))
      match compile : checkBlock stored (program n) control.ctx,
          rejected : registerPL src r (some state) [] 1024 outer with
      | .error (.invalid issue), .error (.invalid msg) =>
        let ⟨code⟩ ← requireProof (issue.code = "postgresql.42601")
        let ⟨same⟩ ← requireProof (msg = issue)
        pure (.shadow visible failed issue compile code (by rw [← same]; exact rejected))
      | _,_ => none
  match integer : typeOid state ⟨.int,[]⟩, arr : typeOid state ⟨.array (.named none t),[]⟩ with
  | .ok 23, .ok 17001 =>
    return ⟨state,rfl,enabled,integer,arr,filled,oid,control,target,writable,result⟩
  | _,_ => none

structure Certificate (src : String) (r : Routine) where
  outer : Advanced.parse src = .ok (.routine r)
  stock : SignatureObligation.Rejected src r
  initial : SelectContract.Diagnostic
  refused : registerPL src r (some stock.initial) [] 1024 outer = .error (.invalid initial)
  missing : initial.code = "postgresql.42704"
  header : InputBinding.Header stock
  names : SignatureRegistration.installationNames r header.plan.target = true
  input : header.plan.apply 17000 = shape
  defect : ResolvedLocals.Rejection r
  compact : StandaloneInvocation.CompositeTarget r defect.pending
  aligned : compact.defect.target = header.plan.target
  name : Name
  body : r.body = .plpgsql (program name)
  catalog : State
  projected : catalog = CompositeReturn.project stock.initial header.plan.target [("i",23)]
  filled : InputBinding.Filled header catalog
  oid : filled.oid = 17000
  integer : typeOid catalog ⟨.int,[]⟩ = .ok 23
  companion : typeOid catalog ⟨.array (.named none header.plan.target),[]⟩ = .ok 17001
  enabled : catalog.checkFunctionBodies = true
  issue : SelectContract.Diagnostic
  rejected : registerPL src r (some catalog) [] 1024 outer = .error (.invalid issue)
  code : issue.code = "postgresql.42601"
  deferred : RegisteredPL src r (some (postponed catalog))
  registered : registerPL src r (some (postponed catalog)) [] 1024 outer = .ok deferred
  saved : SignatureRegistration.rowShape deferred.registration.certificate.row = shape
  operand : Operand deferred.registration.certificate.row.source name
  early : Failure operand stock.decl catalog
  late : Failure operand stock.decl (postponed catalog)
  scalar : Scalar outer header operand

private theorem diagnostic {args result issue t}
    (d : BodyDefect.Derives args result (program n) issue)
    (early : issue.compileTime = true) (target : issue.composite = some t) :
    args = [⟨some n,⟨.named none t,[]⟩,.input⟩] ∧ result = .voidFunction ∧ issue.state = "42601" := by
  unfold program at d
  cases d with
  | diagnostic =>
    simp [BodyDefect.Issue.composite] at target
    subst t
    exact ⟨rfl,rfl,rfl⟩
  | mismatch => contradiction

/-- The compact compiler defect belongs to the same named input and
instruction as the registration and source-level failure above. -/
theorem Certificate.destination (c : Certificate src r) :
    r.arguments = [⟨some c.name,⟨.named none c.header.plan.target,[]⟩,.input⟩] ∧
    r.result = .voidFunction ∧ c.compact.defect.witness.issue.state = "42601" := by
  have same := RoutineBody.plpgsql.inj (c.compact.defect.body.symm.trans c.body)
  apply diagnostic _ c.compact.defect.early (c.compact.record.trans (congrArg some c.aligned))
  rw [← same]
  exact c.compact.defect.witness.proof

theorem Certificate.sameSignature (c : Certificate src r) :
    signature c.catalog c.stock.decl = .ok shape ∧ signature c.scalar.state c.stock.decl = .ok shape := by
  constructor
  · rw [← c.input,← c.oid]
    exact c.filled.linked
  · rw [← c.input,← c.scalar.oid]
    exact c.scalar.filled.linked

theorem Certificate.noRegistration (c : Certificate src r) :
    ¬ Nonempty (RegisteredPL src r (some c.stock.initial)) ∧
    ¬ Nonempty (RegisteredPL src r (some c.catalog)) := by
  refine ⟨?_,c.early.toScope.noRegistration c.early.failed c.stock.read c.deferred.extracted c.enabled⟩
  rintro ⟨p⟩
  have failed := c.stock.rejected
  rw [Option.some.inj p.registration.supplied,Option.some.inj (c.stock.read.symm.trans p.header),
    p.registration.certificate.types] at failed
  contradiction

def Certificate.shadowed (c : Certificate src r) : Bool :=
  !diagnosticKeywordsVisible c.deferred.registration.certificate.row.source c.name

/-- Replacing the row type by a domain allows validation precisely when
the actual GET keywords survive name resolution in the scalar scope. -/
theorem Certificate.domain (c : Certificate src r) :
    Nonempty (RegisteredPL src r (some c.scalar.state)) ↔ c.shadowed = false := by
  unfold shadowed
  cases c.scalar.result with
  | compiled visible _ reg same =>
    exact ⟨fun _ => by simp [visible],fun _ => ⟨same ▸ reg.registration⟩⟩
  | shadow hidden failed _ _ _ _ =>
    have impossible := c.scalar.control.noRegistration (r := r) failed c.stock.read c.deferred.extracted c.scalar.enabled
    simp [hidden,impossible]

private def derive? (outer : Advanced.parse src = .ok (.routine r)) : Option (Certificate src r) := do
  let defect ← ResolvedLocals.compile? r
  let compact ← StandaloneInvocation.composite? r defect.pending
  let stock ← SignatureObligation.refusal? src r
  let header ← InputBinding.header? stock
  let t := header.plan.target
  let ⟨names⟩ ← requireProof (SignatureRegistration.installationNames r t = true)
  let ⟨input⟩ ← requireProof (header.plan.apply 17000 = shape)
  let ⟨aligned⟩ ← requireProof (compact.defect.target = t)
  let s := CompositeReturn.project stock.initial t [("i",23)]
  let filled ← InputBinding.fill? header s
  let ⟨oid⟩ ← requireProof (filled.oid = 17000)
  let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
  match body : r.body, integer : typeOid s ⟨.int,[]⟩,
      arr : typeOid s ⟨.array (.named none t),[]⟩ with
  | .plpgsql (.diagnostics false [(n,.rowCount)] (.returnVoid .done)), .ok 23, .ok 17001 =>
    match refused : registerPL src r (some stock.initial) [] 1024 outer,
        rejected : registerPL src r (some s) [] 1024 outer,
        registered : registerPL src r (some (postponed s)) [] 1024 outer with
    | .error (.invalid initial), .error (.invalid issue), .ok deferred =>
      let ⟨missing⟩ ← requireProof (initial.code = "postgresql.42704")
      let ⟨code⟩ ← requireProof (issue.code = "postgresql.42601")
      let row := deferred.registration.certificate.row
      let ⟨saved⟩ ← requireProof (SignatureRegistration.rowShape row = shape)
      let op ← operand? row.source n
      let early ← failure? op stock.decl s
      let late ← failure? op stock.decl (postponed s)
      let scalar ← scalar? outer header op
      return ⟨outer,stock,initial,refused,missing,header,names,input,defect,compact,aligned,n,body,s,rfl,
        filled,oid,integer,arr,enabled,issue,rejected,code,deferred,registered,saved,op,early,late,
        scalar⟩
    | _,_,_ => none
  | _,_,_ => none

def certify? (src : String) : Option (Σ r : Routine, Certificate src r) := do
  match outer : Advanced.parse src with
  | .ok (.routine r) => return ⟨r,← derive? outer⟩
  | _ => none

def Certificate.report (c : Certificate src r) : Json :=
  let common := c.compact.report.setObjVal! "target" (toJson c.name)
    |>.setObjVal! "item" "ROW_COUNT"
    |>.setObjVal! "validator" (toJson c.early.issue.code)
    |>.setObjVal! "deferredRegistration" "valid"
    |>.setObjVal! "firstCompilation" (toJson c.late.issue.code)
  if c.shadowed then
    (common.setObjVal! "shadowedKeyword" (toJson c.name)).setObjVal! "domainControl"
      (Json.mkObj [("baseTypeOid",toJson 23),("compiled",false),("sqlstate","42601")])
  else common.setObjVal! "domainControl" (Json.mkObj [("baseTypeOid",toJson 23),("compiled",true)])

def Certificate.conditions (c : Certificate src r) : List String :=
  StandaloneInvocation.compositeConditions ++ [
    "The initial CREATE fails with 42704. Use a separate fresh database with effective search path pg_catalog, public, bootstrap access, sufficient resources and no interfering hooks.",
    if c.shadowed then
      "The named parameter hides the displayed keyword in GET. Validation fails with 42601 before reaching the destination. With validation off, CREATE stores the same source and the first compilation fails at the same keyword."
    else
      "With check_function_bodies on, CREATE fails at validation. With it off, CREATE stores the same source. A call reaching compilation of that unchanged definition fails at the same target.",
    "For the scalar control alone, replace the composite in a separate fresh database with a nullable domain over int4 without constraints or defaults. " ++
      (if c.shadowed then "Validation still fails with 42601 because the parameter hides the keyword."
       else "CREATE with validation enabled succeeds.")]

end SQLean.PLpgSQL.DiagnosticTarget
