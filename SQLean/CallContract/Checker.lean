import SQLean.CallContract.Spec
import SQLean.RoutineContract.Checker

namespace SQLean.CallContract
open Advanced SelectContract

private def definitions (profile : Profile) (catalog : Catalog) (reg : Registry) (fuel : Nat) : (rs : List Routine) →
    Except Failure (PLift (∀ r ∈ rs, RoutineContract.Certificate profile catalog r {registry := some reg}))
  | [] => pure ⟨by simp⟩
  | r :: rs => do
    let head ← RoutineContract.check profile catalog r fuel {registry := some reg}
    let tail ← definitions profile catalog reg fuel rs
    return ⟨by
      intro x member
      rcases List.mem_cons.mp member with eq | member
      · subst x; exact head.down
      · exact tail.down x member⟩

private def checkRegistry (profile : Profile) (catalog : Catalog) (reg : Registry) (fuel : Nat) :
    Except Failure (PLift (RegistryValid profile catalog reg)) := do
  if wf : reg.wellFormed = true then return ⟨⟨wf, (← definitions profile catalog reg fuel reg.definitions).down⟩⟩
  throw (unsupported "call_registry" "Require schema-qualified definitions with distinct concrete IN signatures and a declared search path")

structure ArgumentAnalysis (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (args : List Advanced.Expr) where
  inputs : List ScalarInput
  uses : List Parameter
  valid : ArgumentsValid profile catalog params args inputs uses

private def arguments (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (fuel : Nat) : (args : List Advanced.Expr) → Except Failure (ArgumentAnalysis profile catalog params args)
  | [] => pure ⟨[], [], .nil⟩
  | arg :: rest => do
    if allowed : operand arg = true then
      let head ← checkCompleteExprCore _ [] (checkExpressionSubquery fuel profile catalog params [])
        fuel profile params .empty arg
      let tail ← arguments profile catalog params fuel rest
      return ⟨_, _, .cons allowed head.valid head.collationValid tail.valid⟩
    else if arg matches .scalarQuery _ | .arrayQuery _ | .exists _ | .inQuery .. | .quantifiedQuery .. then
      throw (invalid "postgresql.0A000" "A CALL argument cannot contain a subquery")
    else throw (unsupported "call_operand" "CALL argument derivations support literals, parameters, unary and binary operators and casts")

private def checkIn (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (reg : Registry) (cmd : ProcedureCall) (first : rejectsDefault cmd = false) (fuel : Nat) : Except Failure (Certificate profile catalog params (some reg) cmd) := do
  let .isTrue arity := (inferInstance : Decidable (cmd.arguments.length ≤ 100)) |
    throw (invalid "postgresql.54023" "CALL accepts at most 100 supplied arguments, including OUT placeholders")
  let ⟨env⟩ ← checkEnvironment profile catalog params
  unless RoutineContract.exactIdentifier cmd.name && cmd.schema.all RoutineContract.exactIdentifier do
    throw (unsupported "call_name" "Use representable procedure identifiers of at most 63 UTF-8 bytes")
  let registry ← checkRegistry profile catalog reg fuel
  let args ← arguments profile catalog params fuel cmd.arguments
  if numbered : RoutineContract.nativeUses args.uses = true then
    let ⟨r, selected⟩ ← resolve reg cmd args.inputs
    match result : r.result with
    | .procedure =>
      match desc : RoutineContract.outputColumns? r with
      | none => throw (unsupported "call_output" "Procedure output requires further type rules")
      | some cols => return ⟨reg, rfl, r, args.uses, cols,
          .invoke first arity env.wellFormed env.collations env.supported registry.down args.valid numbered selected result desc⟩
    | _ => throw (invalid "call_function" "Resolved routine is a function; CALL requires a procedure")
  else throw (unsupported "call_parameters" "PostgreSQL CALL takes numbered parameter references")

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (environment : Option Registry) (cmd : ProcedureCall) (fuel : Nat := 1024) :
    Except Failure (Certificate profile catalog params environment cmd) := do
  if fuel == 0 then throw exhausted
  if let some fault := ArgumentAnalysis.check? (fun _ => true) cmd.arguments then
    throw (.invalid fault.val.diagnostic)
  if first : rejectsDefault cmd = false then
    match h : environment with
    | none => throw (unsupported "call_environment" "Supply routineRegistry with a search path and schema-qualified definitions")
    | some reg => return h ▸ (← checkIn profile catalog params reg cmd first fuel)
  else throw (invalid "postgresql.42601" "DEFAULT is not allowed as a CALL argument")

private def dropIn (profile : Profile) (catalog : Catalog) (reg : Registry) (cmd : DropRoutine) (fuel : Nat) :
    Except Failure (DropCertificate profile catalog (some reg) cmd) := do
  unless RoutineContract.exactIdentifier cmd.name && cmd.schema.all RoutineContract.exactIdentifier do
    throw (unsupported "drop_routine_name" "Use representable routine identifiers of at most 63 UTF-8 bytes")
  let before ← checkRegistry profile catalog reg fuel
  if typed : cmd.types.all (fun t => RoutineContract.signatureType (dropAlias t)) = true then
    match resolved : dropMatches reg cmd with
    | [] =>
      if cond : cmd.ifExists = true then return ⟨reg, rfl, none, reg, before.down, .skip typed resolved cond, before.down⟩
      throw (invalid "drop_routine_missing" "No visible routine has the declared input signature")
    | [r] =>
      if kind : rightKind cmd.kind r = true then
        match conditions : reg.dropConditions with
        | some ⟨true, true⟩ =>
          let after ← checkRegistry profile catalog (removeDefinition reg r) fuel
          return ⟨reg, rfl, some r, _, before.down, .drop typed resolved kind conditions, after.down⟩
        | _ => throw (unsupported "drop_routine_conditions" "Supply effective authority and absence of dependent objects")
      else throw (invalid "drop_routine_kind" "Resolved catalog routine has the wrong kind")
    | _ => throw (unsupported "drop_routine_ambiguous" "Multiple visible routines have the same input signature")
  else throw (unsupported "drop_routine_type" "Exact concrete input types without typmods are required")

def checkDrop (profile : Profile) (catalog : Catalog) (environment : Option Registry) (cmd : DropRoutine)
    (fuel : Nat := 1024) : Except Failure (DropCertificate profile catalog environment cmd) := do
  if fuel == 0 then throw exhausted
  match h : environment with
  | none => throw (unsupported "call_environment" "Supply routineRegistry with a search path and schema-qualified definitions")
  | some reg => return h ▸ (← dropIn profile catalog reg cmd fuel)

private def install (catalog : Catalog) (ctx : CreationContext) (reg : Registry) (r : Routine) :
    Except Failure ((old : Option Routine) × {after // InstallIn catalog ctx reg r old after}) := do
  match h : definitionMatches reg r with
  | [] => return ⟨none, _, .create h⟩
  | [old] =>
    if replace : r.replace then
      if owner : ctx.mayReplaceAll then
        if result : compatibleDeclaration old r catalog then
          if names : namesPreserved old r then return ⟨some old, _, .replace h replace owner result names⟩
          else throw (invalid "routine_parameter_rename" "A replacement must preserve existing input parameter names")
        else throw (invalid "routine_change_result" "A replacement must keep the routine kind and return type")
      else throw (unsupported "routine_owner" "The supplied privileges do not establish authority to replace this routine")
    else throw (invalid "routine_exists" "A routine with this name and input signature already exists")
  | _ => throw (unsupported "routine_registry" "The registry contains duplicate input signatures")

def checkInstall (p : Profile) (catalog : Catalog) (ctx : CreationContext) (reg : Registry)
    (source : Routine) (fuel : Nat) (atomic : Bool := false) : Except Failure (InstallCertificate p catalog ctx reg source atomic) := do
  if fuel = 0 then throw exhausted
  if valid : ctx.wellFormed then
    match resolved : source.schema.orElse (fun _ => ctx.currentSchema) with
    | none => throw (invalid "routine_namespace" "No creation schema is selected")
    | some schema =>
      if writable : schema ∈ ctx.writableSchemas then
        let before ← checkRegistry p catalog reg fuel
        let ⟨old, successor⟩ ← install catalog ctx reg {source with schema := some schema}
        let body ← RoutineContract.check p catalog source fuel {registry := some successor.val, atomic}
        let after ← checkRegistry p catalog successor.val fuel
        return ⟨schema, resolved, valid, writable, before.down, old, successor.val, successor.property, body.down, after.down⟩
      else throw (invalid "routine_namespace" "Routine creation requires an existing writable schema")
  else throw (unsupported "routine_creation_environment" "The namespace and privilege snapshot is inconsistent")

end SQLean.CallContract
