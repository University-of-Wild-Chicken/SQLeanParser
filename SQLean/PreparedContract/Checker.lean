import SQLean.MutationTreeContract.Checker
import SQLean.PreparedContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.PreparedContract
open Advanced SelectContract

private def inferredParams := unsupported "prepare_inference"
  "The SELECT body needs a parameter type inferred by PostgreSQL; supply the complete signature for this profile"

def checkDefinition (profile : Profile) (catalog : Catalog) (d : PreparedQuery) (fuel : Nat) :
    Except Failure {out // DefinitionValid profile catalog d out} := do
  if fuel = 0 then throw exhausted
  if id : nameSupported d.name then
    let spelling ← (show Except Failure (PLift (d.writtenTypes = [] ∨ writtenParameters d.writtenTypes = .ok d.types)) from do
      if h : d.writtenTypes = [] then return ⟨Or.inl h⟩
      match eq : writtenParameters d.writtenTypes with
      | .ok ts =>
        if h : ts = d.types then return ⟨Or.inr (h ▸ eq)⟩
        throw (unsupported "prepare_type" "The supplied OIDs differ from the written parameter declarations")
      | .error (.sql code) => throw (invalid ("postgresql." ++ code) "Invalid type modifier in PREPARE signature")
      | .error .outside => throw (unsupported "prepare_type" "The modifier needs catalog lookup or a type input function"))
    if types : d.types.all (fun t => t.modifiers.isEmpty && (concreteType t).isSome) then
      let ⟨env⟩ ← checkEnvironment profile catalog (parameters d)
      let inference := fun (failure : Failure) => match failure with
        | .invalid diag => if diag.code == "parameter_binding" then inferredParams else failure
        | other => other
      let child := fun q => (checkTopLevelQuery fuel profile catalog (parameters d) q).mapError inference
      match shape : d.body with
      | .query q =>
        let cert ← child q
        if slots : numbered cert.uses then
          return ⟨cert.output,id,spelling.down,types,env.wellFormed,env.collations,env.supported,shape ▸ BodyValid.query cert.valid slots⟩
        else throw (invalid "prepare_parameter" "PostgreSQL PREPARE takes numbered parameter references")
      | .selectInto _ q =>
        let cert ← child q
        if slots : numbered cert.uses then
          return ⟨[],id,spelling.down,types,env.wellFormed,env.collations,env.supported,shape ▸ BodyValid.into cert.valid slots⟩
        else throw (invalid "prepare_parameter" "PostgreSQL PREPARE takes numbered parameter references")
      | .mutation t =>
        let cert ← (MutationTreeContract.check profile catalog (parameters d) t fuel).mapError inference
        if empty : parameters d = [] then
          return ⟨cert.output,id,spelling.down,types,env.wellFormed,env.collations,env.supported,shape ▸ BodyValid.mutation cert.valid (.closed empty)⟩
        match lowered : MutationTreeContract.ordinary t with
        | some stmt =>
          let body ← (MutationContract.analyzeIn fuel profile catalog (parameters d) [] stmt).mapError inference
          if same : body.output = cert.output then
            if slots : numbered body.uses then
              return ⟨cert.output,id,spelling.down,types,env.wellFormed,env.collations,env.supported,shape ▸ BodyValid.mutation cert.valid
                (.positional lowered (same ▸ body.valid) slots)⟩
          throw (unsupported "prepare_mutation.parameters" "The prepared mutation needs a numbered parameter derivation")
        | none => throw (unsupported "prepare_mutation.parameters" "The written mutation needs a numbered parameter derivation")
    else throw (unsupported "prepare_type" "Prepared parameter types must be concrete and have no explicit modifiers")
  else throw (unsupported "prepare_name" "Prepared statement names require 1 to 63 non-NUL UTF-8 bytes")

private def plansValid (profile : Profile) (catalog : Catalog) : (fuel : Nat) → (reg : Registry) →
    Except Failure (PLift (∀ e ∈ reg, DefinitionValid profile catalog e.definition e.output))
  | _, [] => .ok ⟨by simp⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, e :: es => do
    let analysis ← checkDefinition profile catalog e.definition (n + 1)
    if same : analysis.val = e.output then
      let tail ← plansValid profile catalog n es
      return ⟨by
        intro x member
        rcases List.mem_cons.mp member with eq | there
        · subst x
          exact same ▸ analysis.property
        · exact tail.down x there⟩
    else throw (invalid "prepare_descriptor" "The saved result descriptor disagrees with the current catalog")

def checkRegistry (profile : Profile) (catalog : Catalog) (reg : Registry) (fuel : Nat) :
    Except Failure (PLift (RegistryValid profile catalog reg)) := do
  if unique : (reg.map (·.definition.name)).Nodup then
    return ⟨⟨unique, (← plansValid profile catalog fuel reg).down⟩⟩
  else throw (invalid "prepare_registry" "A session registry cannot contain duplicate prepared statement names")

private def closedOperand : (fuel : Nat) → (arg : Advanced.Expr) → Except Failure (PLift (ClosedOperand arg))
  | 0, _ => .error exhausted
  | _ + 1, .null => .ok ⟨.null⟩
  | _ + 1, .literal _ => .ok ⟨.literal⟩
  | _ + 1, .decimal _ => .ok ⟨.decimal⟩
  | n + 1, .unary _ e => do return ⟨.unary (← closedOperand n e).down⟩
  | n + 1, .binary _ a b => do return ⟨.binary (← closedOperand n a).down (← closedOperand n b).down⟩
  | n + 1, .cast e _ => do return ⟨.cast (← closedOperand n e).down⟩
  | _, _ => .error (unsupported "execute_operand" "EXECUTE operands support closed literals, operators and casts")

/-- The top-level expression kind can prohibit a sublink before analysis
of its query. Do not scan arbitrary descendants ahead of earlier operands. -/
private def operandError : Advanced.Expr → Option String
  | .setToDefault => some "42601"
  | .scalarQuery _ | .exists _ | .arrayQuery _ => some "0A000"
  | .column none _ none => some "42703"
  | .column (some _) _ _ => some "42P01"
  | .parameter (.numbered _) => some "42P02"
  | .countAll => some "42803"
  | .rowNumber ⟨[],[],_⟩ => some "42P20"
  | _ => none

/-- Only consumed operands are transformed. A DEFAULT marker at any
such position rules out a successful parameter derivation. -/
theorem ArgumentsValid.no_default (valid : ArgumentsValid p cat args types) :
    Advanced.Expr.setToDefault ∉ args := by
  induction valid with
  | nil => simp
  | cons closed _ _ _ _ _ rest =>
    cases closed <;> simp [rest]

private def arguments (profile : Profile) (catalog : Catalog) : (fuel : Nat) →
    (args : List Advanced.Expr) → (declarations : List DataType) →
    Except Failure (PLift (ArgumentsValid profile catalog args declarations))
  | _, [], [] => .ok ⟨.nil⟩
  | 0, _, _ => .error exhausted
  | n + 1, a :: as_, d :: ds => do
    if let some state := operandError a then
      throw (invalid ("postgresql." ++ state) "Expression is not permitted in an EXECUTE parameter")
    let closed ← closedOperand (n + 1) a
    let value ← checkCompleteExprCore _ [] (checkExpressionSubquery (n + 1) profile catalog [] [])
      (n + 1) profile [] .empty a
    if uses : value.uses = [] then
      match declared : concreteType d with
      | some base =>
        if coerces : assignable a value.type base then
          return ⟨.cons closed.down (uses ▸ value.valid) value.collationValid declared coerces
            (← arguments profile catalog n as_ ds).down⟩
        else match assignment a value.type base with
          | .refused state => throw (invalid ("postgresql." ++ state) "Invalid input for prepared parameter")
          | _ => throw (unsupported "execute_coercion" "This argument requires another assignment or input function")
      | none => throw (unsupported "prepare_type" "Unknown prepared parameter type")
    else throw (invalid "execute_parameter" "EXECUTE cannot bind an outer parameter in this profile")
  | _, _, _ => .error (invalid "execute_arity" "EXECUTE argument count differs from the prepared signature")

private def missing (name : Name) := invalid "prepared_missing" s!"No prepared statement named '{name}' exists"

def check (profile : Profile) (catalog : Catalog) (before : Registry) (cmd : PreparedCommand)
    (fuel : Nat := 1024) : Except Failure (Certificate profile catalog before cmd) := do
  if fuel = 0 then throw exhausted
  let _ ← checkEnvironment profile catalog []
  let initial ← checkRegistry profile catalog before fuel
  match form : cmd with
  | .prepare d =>
    if fresh : named before d.name = [] then
      let out ← checkDefinition profile catalog d fuel
      let after := ⟨d, out.val⟩ :: before
      let finalState ← checkRegistry profile catalog after fuel
      return ⟨[], after, initial.down, form.symm ▸ .prepare fresh out.property, finalState.down⟩
    else throw (invalid "prepared_duplicate" s!"The prepared statement '{d.name}' already exists")
  | .execute name args =>
    unless nameSupported name do throw (unsupported "prepare_name" "Name clipping requires PostgreSQL identifier normalization")
    match exists_ : named before name with
    | [entry] =>
      let consumed := effectiveOperands entry.definition.types args
      if consumed.length != entry.definition.types.length then
        throw (invalid "postgresql.42601" "EXECUTE argument count differs from the prepared signature")
      let checked ← arguments profile catalog fuel consumed entry.definition.types
      if simple : descriptorOnly entry.definition.body then
        return ⟨entry.output, before, initial.down, form.symm ▸ .execute exists_ simple checked.down, initial.down⟩
      else throw (unsupported "prepared_select_into.execution" "EXECUTE requires a destination catalog and a materialization transition")
    | _ => throw (missing name)
  | .deallocate none =>
    return ⟨[], [], initial.down, form.symm ▸ .all, ⟨by simp, by simp⟩⟩
  | .deallocate (some name) =>
    unless nameSupported name do throw (unsupported "prepare_name" "Name clipping requires PostgreSQL identifier normalization")
    match exists_ : named before name with
    | [_entry] =>
      let finalState ← checkRegistry profile catalog (before.filter (fun e => e.definition.name != name)) fuel
      return ⟨[], _, initial.down, form.symm ▸ .deallocate exists_, finalState.down⟩
    | _ => throw (missing name)

end SQLean.PreparedContract
