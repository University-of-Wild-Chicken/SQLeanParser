import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript.PLDefinition

/-! Compilation of a DO block under the stock PL/pgSQL inline handler.
For a two-part target, a block label can qualify a writable local. It
does not create a record variable. The assignment still goes through
RAW_PARSE_PLPGSQL_ASSIGN2 with both original name components. -/
namespace SQLean.PLpgSQL.InlineAnalysis
open Advanced LanguageRoutineContract PostgresScript.PLDefinition

private def requireProof (P : Prop) [Decidable P] : Option (PLift P) :=
  if h : P then some ⟨h⟩ else none

/-- Names introduced in this block only. In particular, the implicit
FOUND in the enclosing inline handler cannot be addressed via this label. -/
def scalarNames? (label : Name) (ds : List PLDeclaration) : Option (List Name) := do
  guard (ConversionContract.nameOk label && label != "found")
  ds.mapM fun
    | .scalar d => do
      guard (ConversionContract.nameOk d.name && d.name != label && d.name != "found")
      guard (d.type.modifiers.isEmpty && (d.type.name matches
        .int | .bigInt | .smallInt | .text | .bool | .numeric | .date))
      return d.name
    | _ => none

/-- Resolution of a sequence of label-qualified writes in a single
declaration frame. The compiler checks the raw SQL separately. -/
inductive Writes (label : Name) (names : List Name) (ctx : CompileContext) : PLProgram → Prop where
  | done : Writes label names ctx .done
  | assign (declared : n ∈ names) (writable : ctx.target n = true)
      (rest : Writes label names ctx next) :
      Writes label names ctx (.assignField label n value next)

theorem Writes.target {label names ctx q n e next}
    (h : Writes label names ctx (.assignField q n e next)) :
    q = label ∧ n ∈ names ∧ n ∉ ctx.constants := by
  cases h with
  | assign declared writable _ =>
    simp [CompileContext.target] at writable
    exact ⟨rfl,declared,writable.1⟩

private def writes? (label : Name) (names : List Name) (ctx : CompileContext) :
    (p : PLProgram) → Option (PLift (Writes label names ctx p))
  | .done => some ⟨.done⟩
  | .assignField q n _ next => do
    if eq : q = label then
      let ⟨declared⟩ ← requireProof (n ∈ names)
      let ⟨writable⟩ ← requireProof (ctx.target n = true)
      let ⟨rest⟩ ← writes? label names ctx next
      return ⟨by subst q; exact .assign declared writable rest⟩
    none
  | _ => none

structure Qualified (stored : String) (p : PLProgram) (s : State) where
  label : Name
  ds : List PLDeclaration
  body : PLProgram
  shape : p = .namedBlock label ds body .done
  names : List Name
  frame : scalarNames? label ds = some names
  parts : SourceBlock
  operands : sourceBlock? stored = some parts
  original : corresponds p (parts.steps.map (·.op))
  locals : CompileContext
  defaults : List Step
  scope : bindLocals? stored (inlineContext (some s)) ds parts.declarations = some (locals,defaults)
  initialized : SequenceValid .voidFunction defaults
  targets : Writes label names locals body
  compiled : SequenceValid .voidFunction parts.steps

private def qualified? (stored : String) (p : PLProgram) (s : State) :
    Option (Qualified stored p s) := do
  match shape : p with
  | .namedBlock label ds body .done =>
    guard (body matches .assignField ..)
    let ⟨names,frame⟩ ← (scalarNames? label ds).attach
    let ⟨parts,operands⟩ ← (sourceBlock? stored).attach
    let ⟨original⟩ ← requireProof (corresponds p (parts.steps.map (·.op)))
    let ⟨(locals,defaults),scope⟩ ← (bindLocals? stored (inlineContext (some s)) ds parts.declarations).attach
    let ⟨initialized⟩ ← (checkSteps .voidFunction defaults).toOption
    let ⟨targets⟩ ← writes? label names locals body
    let ⟨compiled⟩ ← (checkSteps .voidFunction parts.steps).toOption
    return ⟨label,ds,body,shape,names,frame,parts,operands,original,locals,defaults,
      scope,initialized,targets,compiled⟩
  | _ => none

/-- OPEN needs a declaration resolved to refcursor (OID 1790). GET
DIAGNOSTICS checks the area and the writable targets before execution.
Use the original compiler and stock type inventory for both. -/
def needsCatalog : PLProgram → Bool
  | .declared _ (.diagnostics false entries _) .done => entries.any (·.2 == .routineOid)
  | .declared _ (.openQuery ..) .done => true
  | _ => false

inductive Derivation (stored : String) (p : PLProgram) (s : State) where
  | stock (applies : needsCatalog p = true)
      (block : CompiledBlock stored p (inlineContext (some s)))
  | qualified (assignment : Qualified stored p s)

structure Certificate (source stored : String) (p : PLProgram) where
  extracted : inlinePLSource? source = some stored
  block : PLProgram
  parsed : parsePLBlock stored = .ok block
  same : (block == p) = true
  state : State
  stock : InitialCatalog.initialRoutineState [] = some state
  access : InlineAccess (some state)
  derivation : Derivation stored block state

def Certificate.ruleName {source stored p} (c : Certificate source stored p) : String :=
  match c.derivation with
  | .stock .. => "stock-local-types"
  | .qualified .. => "block-qualified-assignment"

def conditions : List String :=
  ["Default PostgreSQL 16.15 PL/pgSQL inline handler and unshadowed stock types on the default search path.",
   "Only compilation is certified. SQL evaluation, assertion outcomes and the presence of a cursor portal are execution conditions."]

def check? (source stored : String) (p : PLProgram) : Option (Certificate source stored p) := do
  let ⟨extracted⟩ ← requireProof (inlinePLSource? source = some stored)
  let ⟨state,stock⟩ ← (InitialCatalog.initialRoutineState []).attach
  let ⟨access⟩ ← (checkPLAccess (some state)).toOption
  match parsed : parsePLBlock stored with
  | .ok b =>
    let ⟨same⟩ ← requireProof ((b == p) = true)
    let derivation ← if applies : needsCatalog b = true then do
        let block ← (checkBlock stored b (inlineContext (some state))).toOption
        pure (Derivation.stock applies block)
      else do pure (Derivation.qualified (← qualified? stored b state))
    return ⟨extracted,b,parsed,same,state,stock,access,derivation⟩
  | _ => none

end SQLean.PLpgSQL.InlineAnalysis
