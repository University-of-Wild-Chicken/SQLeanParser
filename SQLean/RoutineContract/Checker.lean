import SQLean.MutationTreeContract.Checker
import SQLean.WindowContract.Checker
import SQLean.MaintenanceContract.Checker
import SQLean.CursorContract.Checker
import SQLean.RoutineContract.Spec
import SQLean.UtilityContract
import SQLean.WithContract.Checker
import SQLean.PLpgSQL.Checker

namespace SQLean.RoutineContract
open Advanced SelectContract

private def parameterError := invalid "routine_parameter" "SQL routine bodies require numbered PostgreSQL arguments"
private def resultGap := unsupported "routine_return" "The final command needs a single value compatible with the declared scalar result"

private def queryResultError (result : RoutineResult) (last : Option (List OutputColumn)) : Failure :=
  if (result matches .scalar _ | .setOf _) && !(last.any fun cols => cols.length == 1) then
    invalid "routine_result_arity" "A scalar SQL function needs a final query returning one column"
  else resultGap

private structure CommandCertificate (profile : Profile) (catalog : Catalog) (r : Routine) (q : Advanced.WithBody) where
  output : List OutputColumn
  uses : List Parameter
  valid : CommandValid profile catalog r q output uses

private def scopeGap := unsupported "routine_mutation_scope" "The routine argument and relation namespaces need another binding rule"

private def checkArgumentItems (profile : Profile) (catalog : Catalog) (r : Routine) (readScope target : Scope) :
    (fuel : Nat) → (items : List Advanced.SelectItem) →
    Except Failure ((output : List OutputColumn) × {uses // ArgumentItems profile catalog r readScope target items output uses})
  | _, [] => .ok ⟨[], [], .nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, .expression (.pgScalar (.windowed w) es) alias :: rest => do
    if label : ∀ n ∈ alias, n ≠ "" then
      let ⟨c,uses,witness⟩ ← WindowContract.checkFramed profile catalog (parameters r) target readScope (n+1) w es
      let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target n rest
      return ⟨{c with name := alias.getD c.name} :: tail, uses ++ remaining.val,.framed witness label remaining.property⟩
    else throw (invalid "empty_alias" "A projection alias must be nonempty")
  | n + 1, item :: rest => do
    let head ← checkReturningItems (n + 1) profile catalog (parameters r) (itemScope readScope target item) [item]
    let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target n rest
    return ⟨head.output ++ tail, head.uses ++ remaining.val, .cons head.valid remaining.property⟩

private def checkMutationTail (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) (target : Scope)
    (condition : Option Advanced.Expr) (items : List Advanced.SelectItem) :
    Except Failure ((output : List OutputColumn) × {uses // MutationTail profile catalog r target condition items output uses}) := do
  match h : argumentReadScope r target with
  | none => throw scopeGap
  | some readScope =>
    let predicate ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
      fuel profile (parameters r) readScope condition
    let ⟨out,result⟩ ← checkArgumentItems profile catalog r readScope target fuel items
    return ⟨out, _, .checked h predicate.property result.property⟩

private def checkNamedWrite (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (cmd : Advanced.WithBody) : Except Failure (CommandCertificate profile catalog r cmd) := do
  match form : cmd with
  | .insert i =>
    if header : i.headerAllowed then
      if plain : i.onConflict = none then
        let t ← checkTargetScope fuel profile catalog (parameters r) i.table i.alias i.schema
        let writes ← MutationContract.checkInput fuel profile catalog (parameters r) [] (namedScope r) t.scope.output i.columns i.source
        let ⟨output, rest⟩ ← checkMutationTail fuel profile catalog r t.scope none i.returning
        return ⟨output, t.uses ++ writes.val ++ rest.val, form.symm ▸ CommandValid.namedInsert header plain t.valid writes.property rest.property⟩
      else throw (unsupported "routine_insert_conflict" "The conflict clause needs the routine argument and EXCLUDED namespaces")
    else throw (invalid "postgresql.42601" "DEFAULT VALUES follows the INSERT target directly")
  | .update u =>
    if single : u.fromSource = none then
      let t ← checkTargetScope fuel profile catalog (parameters r) u.table u.alias u.schema
      match binding : argumentReadScope r t.scope with
      | none => throw scopeGap
      | some scope =>
        if nonempty : u.assignments ≠ [] then
          match targets : MutationContract.namedTargets t.scope.output (u.assignments.map Advanced.Assignment.column) with
          | none => throw (invalid "write_targets" "UPDATE targets must be distinct columns of the target relation")
          | some written =>
            let writes ← MutationContract.checkWrites profile catalog (parameters r) [] scope
              (checkExpressionSubquery fuel profile catalog (parameters r)) fuel (u.assignments.map Advanced.Assignment.value) written
            let ⟨output, rest⟩ ← checkMutationTail fuel profile catalog r t.scope u.whereClause u.returning
            return ⟨output, t.uses ++ writes.val ++ rest.val, form.symm ▸ CommandValid.namedUpdate single t.valid binding nonempty targets writes.property rest.property⟩
        else throw (invalid "empty_assignment" "UPDATE requires at least one assignment")
    else throw scopeGap
  | .delete d =>
    if single : d.usingSource = none then
      let t ← checkTargetScope fuel profile catalog (parameters r) d.table d.alias d.schema
      let ⟨output, rest⟩ ← checkMutationTail fuel profile catalog r t.scope d.whereClause d.returning
      return ⟨output, t.uses ++ rest.val, form.symm ▸ CommandValid.namedDelete single t.valid rest.property⟩
    else throw scopeGap
  | _ => throw (unsupported "routine_mutation_arguments" "This command requires more SQL routine argument binding rules")

private def checkCommand (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (cmd : Advanced.WithBody) : Except Failure (CommandCertificate profile catalog r cmd) := do
  match eq : cmd with
  | .query q =>
    if SetReturningContract.handles q then
      match shape : q with
      | ⟨.select ⟨items,src,cond,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
        if r.arguments.any (·.name.isSome) then
          let source ← checkSource fuel profile catalog (parameters r) [] src
          match bound : argumentReadScope r source.scope with
          | some scope =>
            if present : items.any SetReturningContract.direct then
              if names : items.all (fun i => match i with | .all .. => false | _ => true) = true then
                let cols ← SetReturningContract.checkItems profile catalog (parameters r) [] scope fuel items
                let cond ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
                  fuel profile (parameters r) scope cond
                return ⟨_,_,eq.symm ▸ shape.symm ▸ CommandValid.argumentSets source.valid bound present cols.valid names cond.property⟩
          | none => pure ()
      | _ => pure ()
      let head ← SetReturningContract.analyze fuel profile catalog (parameters r) [] q
      return ⟨head.output, head.uses, eq.symm ▸ .projectSet head.valid⟩
    if r.arguments.any (·.name.isSome) || WindowContract.handles q then
      match shape : q with
      | ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
        let source ← checkSource fuel profile catalog (parameters r) [] src
        match bound : argumentReadScope r source.scope with
        | some readScope =>
          if nonempty : items ≠ [] then
            let ⟨out,projection⟩ ← checkArgumentItems profile catalog r readScope source.scope fuel items
            let predicate ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
              fuel profile (parameters r) readScope filterExpr
            return ⟨out, _, eq.symm ▸ shape.symm ▸ CommandValid.arguments source.valid bound nonempty projection.property predicate.property⟩
        | none => pure ()
      | _ => pure ()
    if (inputArgs r).all (·.name.isNone) then
      let head ← checkTopLevelQuery fuel profile catalog (parameters r) q
      return ⟨head.output, head.uses, eq.symm ▸ .query head.valid⟩
    let head ← checkExpressionSubquery fuel profile catalog (parameters r) [] q
    return ⟨head.output, head.uses, eq.symm ▸ .query head.valid⟩
  | .insert _ | .update _ | .delete _ =>
    if positional : r.arguments.all (fun a => a.name.isNone) then
      let head ← WithContract.analyze fuel profile catalog (parameters r) [] cmd
      return ⟨head.output, head.uses, .mutation (by simp [eq]) positional head.valid⟩
    else checkNamedWrite fuel profile catalog r cmd

private def checkQueries (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) :
    (qs : List Advanced.WithBody) → Except Failure {last // QueriesValid profile catalog r qs last}
  | [] => pure ⟨none, .nil⟩
  | q :: qs => do
    let head ← checkCommand fuel profile catalog r q
    if numbered : nativeUses head.uses then
      let tail ← checkQueries fuel profile catalog r qs
      pure ⟨_, .cons head.valid numbered tail.property⟩
    else throw parameterError

private structure AnalyzedCommand (profile : Profile) (catalog : Catalog) (r : Routine)
    (caller : PLpgSQL.Caller) (atomic : Bool) (c : RoutineCommand) where
  columns : List OutputColumn
  uses : List Parameter
  valid : GeneralCommand profile catalog r caller atomic c columns uses

/-- A successful ordinary SQL analysis gives SQL columns their native
precedence. A failed lookup may still be an in-scope named routine parameter. -/
private def scopeFailure (r : Routine) (e : Failure) : Failure :=
  if !(inputArgs r).any (·.name.isSome) then e else match e with
    | .invalid _ => unsupported "routine_command_arguments" "The command may reference a named SQL routine argument"
    | _ => e

private def checkExplainedChild (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    (cmd : ExplainChild) → Except Failure {uses // ExplainedChild p catalog r cmd uses}
  | .mutationTree tree => do
    if noneDeclared : parameters r = [] then
      let cert ← MutationTreeContract.check p catalog [] tree fuel
      return ⟨[],.written noneDeclared cert.valid⟩
    let cert ← (MutationTreeContract.check p catalog (parameters r) tree fuel).mapError (scopeFailure r)
    match lowered : MutationTreeContract.ordinary tree with
    | some cmd =>
      let body ← (MutationContract.analyzeIn fuel p catalog (parameters r) [] cmd).mapError (scopeFailure r)
      if shape : body.output = cert.output then return ⟨body.uses,.writtenParameters lowered cert.valid (shape ▸ body.valid)⟩
      else throw (unsupported "routine_mutation_descriptor" "Routine mutation output witnesses differ")
    | _ => throw (unsupported "routine_mutation_parameters" "The mutation needs a routine argument binding derivation")
  | .insert i => do
    let c ← checkCommand fuel p catalog r (.insert i)
    return ⟨c.uses,.insert c.valid⟩
  | .update u => do
    let c ← checkCommand fuel p catalog r (.update u)
    return ⟨c.uses,.update c.valid⟩
  | .delete d => do
    let c ← checkCommand fuel p catalog r (.delete d)
    return ⟨c.uses,.delete c.valid⟩
  | .merge m => do
    let c ← (MutationContract.analyzeIn fuel p catalog (parameters r) [] (.merge m)).mapError (scopeFailure r)
    return ⟨c.uses,.merge c.valid⟩
  | .withStatement w => do
    let c ← (WithContract.check p catalog (parameters r) w fuel).mapError (scopeFailure r)
    return ⟨c.uses,.writableWith c.valid⟩
  | .declare d => do
    let c ← (CursorContract.checkDefinition p catalog (parameters r) d fuel).mapError (scopeFailure r)
    return ⟨[],.declare c.property⟩
  | .materialization (.refresh _ ns n _) =>
    if name : CursorContract.nameValid n && ns.all CursorContract.nameValid then pure ⟨[],.refresh name⟩
    else .error (unsupported "routine_explain_relation" "The materialized view name needs a representable identifier")
  | .execute .. | .executeInto _ | .queryInto _ | .selectInto .. | .materialization (.create ..) =>
    .error (unsupported "routine_explain_session" "EXPLAIN of this command needs the invocation-time session catalog")

private def checkExplainOptions (opts : List ExplainOption) : Except Failure (PLift (ExplainContract.OptionsValid opts)) :=
  if h : ExplainContract.OptionsValid opts then .ok ⟨h⟩ else
    .error (invalid ("postgresql." ++ (explainOptionError opts).getD "22023") "Invalid EXPLAIN options at SQL routine invocation")

private def checkGeneralCommand (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (caller : PLpgSQL.Caller) (atomic : Bool) : (cmd : RoutineCommand) → Except Failure (AnalyzedCommand profile catalog r caller atomic cmd)
  | .intermediateReturn expr => do
    if h : atomic = true then
      let checkChild := checkExpressionSubquery fuel profile catalog (parameters r)
      let t ← checkCompleteExprCore _ [] checkChild fuel profile (parameters r) (namedScope r) expr
      return ⟨_,t.uses,.intermediateReturn h t.valid t.collationValid⟩
    throw (invalid "postgresql.42601" "A bare RETURN requires a SQL-standard function body")
  | .ordinary cmd => do
    let v ← checkCommand fuel profile catalog r cmd
    return ⟨v.output, v.uses, .ordinary v.valid⟩
  | .merge m => do
    let v ← (MutationContract.analyzeIn fuel profile catalog (parameters r) [] (.merge m)).mapError (scopeFailure r)
    return ⟨v.output,v.uses,.merge v.valid⟩
  | .withStatement w => do
    let v ← (WithContract.check profile catalog (parameters r) w fuel).mapError (scopeFailure r)
    return ⟨v.output,v.uses,.writableWith v.valid⟩
  | .explain opts q => do
    let child ← checkCommand fuel profile catalog r (.query q)
    if quoted : atomic = false then
      let options ← checkExplainOptions opts
      return ⟨[], child.uses, .explain quoted options.down child.valid⟩
    throw (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
  | .explainCommand opts cmd => do
    let child ← checkExplainedChild fuel profile catalog r cmd
    if quoted : atomic = false then
      let options ← checkExplainOptions opts
      return ⟨[], child.val, .explainCommand quoted options.down child.property⟩
    throw (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
  | .utility (.notify channel msg) => do
    if quoted : atomic = false then
      let v ← (UtilityContract.check (.notify channel msg)).mapError (fun detail => invalid "routine_notify" detail)
      return ⟨[], [], .notify quoted v.valid⟩
    throw (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
  | .transaction _ =>
    .error (invalid "postgresql.0A000" (if atomic then "Transaction commands are prohibited in an unquoted SQL routine body"
      else "PostgreSQL refuses a transaction command at SQL routine invocation"))
  | .procedureCall cmd => do
    match supplied : caller.registry with
    | none => throw (unsupported "call_environment" "SQL CALL requires a routine registry")
    | some reg =>
      if concrete : reg.concrete = true then
        if arity : cmd.arguments.length ≤ 100 then
          let child := checkExpressionSubquery fuel profile catalog (parameters r)
          let values ← checkExprListCore _ [] child fuel (parameters r) (namedScope r) cmd.arguments
          let effects ← checkCollationListCore _ [] child fuel profile (parameters r) (namedScope r) cmd.arguments
          let ⟨callee,binding⟩ ← (CallContract.resolve reg cmd (scalarInputs cmd.arguments values.types)).mapError fun
            | .invalid d => if d.code == "call_missing" then invalid "postgresql.42883" d.message else .invalid d
            | f => f
          match proc : callee.result with
          | .procedure =>
            if quoted : atomic = false then
              if noOutput : outputArgs callee = [] then
                if same : effects.types = values.types then
                  return ⟨[],values.uses,.call quoted supplied concrete arity values.valid (same ▸ effects.valid) binding proc noOutput⟩
                throw (unsupported "routine_call_collation" "CALL argument type and collation witnesses differ")
              throw (invalid "postgresql.0A000" "SQL routines cannot call a procedure with output parameters")
            throw (invalid "postgresql.0A000" "CALL is prohibited in an unquoted SQL routine body")
          | _ => throw (invalid "postgresql.42809" "CALL requires a procedure")
        throw (invalid "postgresql.54023" "CALL accepts at most 100 argument positions")
      throw (unsupported "call_registry" "SQL CALL requires a concrete signature inventory")
  | .cursor (.declare d) => do
    let c ← (CursorContract.checkDefinition profile catalog (parameters r) d fuel).mapError (scopeFailure r)
    if quoted : atomic = false then return ⟨[],[],.declareCursor quoted c.property⟩
    throw (invalid "postgresql.0A000" "DECLARE is prohibited in an unquoted SQL routine body")
  | .queryInto c => do
    if c.innerInto.isSome then throw (invalid "postgresql.42601" "The defining SELECT contains another INTO")
    discard <| checkCommand fuel profile catalog r (.query c.query)
    if atomic then throw (invalid "postgresql.0A000" "CREATE TABLE AS is prohibited in an unquoted SQL routine")
    throw (unsupported "routine_utility_execution" "The destination needs its execution-time relation and storage state")
  | .materialization (.create _ _ _ _ _ q _) => do
    discard <| checkCommand fuel profile catalog r (.query q)
    if atomic then throw (invalid "postgresql.0A000" "CREATE AS is prohibited in an unquoted SQL routine")
    throw (unsupported "routine_utility_execution" "The destination needs its execution-time relation and storage state")
  | .maintenance cmd => do
    if quoted : atomic = false then
      let cert ← MaintenanceContract.check caller.privileges .active cmd fuel
      return ⟨[],[],.maintenance quoted cert⟩
    throw (invalid "postgresql.0A000" "Maintenance is prohibited in an unquoted SQL routine")
  | .role _ | .privileges _ | .replication _ | .cursor _ | .materialization (.refresh ..)
  | .utility _ | .truncate _ | .transactionControl _ | .guc _ | .createTable _ | .alterTable .. | .dropTable .. =>
    if atomic then .error (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
    else .error (unsupported "routine_utility_execution" "The quoted SQL utility needs catalog or result rules for execution")

private def checkGeneralCommands (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) (atomic : Bool) :
    (cs : List RoutineCommand) → Except Failure {last // GeneralCommands profile catalog r caller atomic cs last}
  | [] => pure ⟨none,.nil⟩
  | c :: cs => do
    let v ← checkGeneralCommand fuel profile catalog r caller atomic c
    if numbered : nativeUses v.uses then
      let rest ← checkGeneralCommands fuel profile catalog r caller atomic cs
      return ⟨_,.cons v.valid numbered rest.property⟩
    else throw parameterError

private def checkReturn (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (expr : Advanced.Expr) : Except Failure (PLift (ReturnValid profile catalog r expr)) := do
  let child := checkExpressionSubquery fuel profile catalog (parameters r)
  let value ← checkCompleteExprCore _ [] child fuel profile (parameters r) (namedScope r) expr
  if numbered : nativeUses value.uses then
    if result : bodyExprFits r value.type then
      pure ⟨.expression value.valid value.collationValid numbered result⟩
    else throw resultGap
  else throw parameterError

private def checkBody (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) :
    Except Failure (PLift (BodyValidIn profile catalog r caller r.body)) := do
  match shape : functionReturn? r.body, supplied : caller.registry with
  | some (names,args), some reg =>
    if (CallContract.functionCall? reg names args).isSome then
      let child := checkExpressionSubquery fuel profile catalog (parameters r)
      let values ← checkExprListCore _ [] child fuel (parameters r) (namedScope r) args
      let effects ← checkCollationListCore _ [] child fuel profile (parameters r) (namedScope r) args
      let ⟨callee,binding⟩ ← CallContract.resolveFunction reg names args (scalarInputs args values.types)
      match result : callee.result, scalar : r.result with
      | .procedure, _ => throw (invalid "postgresql.42809" "A procedure requires CALL")
      | .scalar declared, .scalar _ =>
        match oid : routineType declared with
        | some t =>
          if numbered : nativeUses values.uses then
            if same : effects.types = values.types then
              if fits : bodyExprFits r (some ⟨t.unmodified,true⟩) then
                return ⟨.registeredReturn shape supplied values.valid (same ▸ effects.valid) numbered binding result oid scalar fits⟩
          throw resultGap
        | none => throw resultGap
      | _, _ => throw (unsupported "function_result" "This SQL return requires a scalar function result")
    else if CallContract.hasVisibleFunctionName reg names then
      throw (unsupported "function_binding" "Visible candidates require additional function argument binding rules")
  | _, _ => pure ()
  match eq : r.body with
  | .atomicCommands qs none =>
    let cs ← checkGeneralCommands fuel profile catalog r caller true qs
    if result : bodyOutputFits r cs.val then return ⟨eq.symm ▸ .atomicCommands cs.property result⟩
    else throw (queryResultError r.result cs.val)
  | .atomicCommands qs (some e) =>
    let cs ← checkGeneralCommands fuel profile catalog r caller true qs
    return ⟨eq.symm ▸ .atomicCommandsReturn cs.property (← checkReturn fuel profile catalog r e).down⟩
  | .quotedCommands qs =>
    let cs ← checkGeneralCommands fuel profile catalog r caller false qs
    if result : bodyOutputFits r cs.val then return ⟨eq.symm ▸ .quotedCommands cs.property result⟩
    else throw (queryResultError r.result cs.val)
  | .directReturn e =>
    let ret ← checkReturn fuel profile catalog r e
    return ⟨eq.symm ▸ .direct ret.down⟩
  | .atomic qs none =>
    let commands ← checkQueries fuel profile catalog r qs
    if result : bodyOutputFits r commands.val then return ⟨eq.symm ▸ .atomicQuery commands.property result⟩
    else throw (queryResultError r.result commands.val)
  | .atomic qs (some e) =>
    let commands ← checkQueries fuel profile catalog r qs
    let ret ← checkReturn fuel profile catalog r e
    return ⟨eq.symm ▸ .atomicReturn commands.property ret.down⟩
  | .quoted qs =>
    let commands ← checkQueries fuel profile catalog r qs
    if result : bodyOutputFits r commands.val then return ⟨eq.symm ▸ .quoted commands.property result⟩
    else throw (queryResultError r.result commands.val)
  | .plpgsql block =>
    match signature : plContext? r catalog caller with
    | none => throw (unsupported "routine_plpgsql_arguments" "The argument declarations require additional PL/pgSQL binding rules")
    | some ctx =>
      let typed ← PLpgSQL.checkCompiled profile ctx fuel ctx.entryLocals block
      if returns : !ctx.needsReturn || PLpgSQL.alwaysReturns block then
        have noFall : ctx.needsReturn = true → ¬ PLpgSQL.FallsThrough block := by
          intro scalar path
          simp_all [path.noReturn]
        return ⟨eq.symm ▸ .plpgsql signature typed.down noFall⟩
      else throw (unsupported "routine_plpgsql_fallthrough" "The function can reach its end without an explicit scalar RETURN")

private def checkProperties (r : Routine) : Except Failure (PLift (bodyAccessSupported r = true)) := do
  match variadicElement r with
  | .error .order => throw (invalid "postgresql.42P13" "VARIADIC must be the final input of a function or the final parameter of a procedure")
  | .error .nonArray => throw (invalid "postgresql.42P13" "A VARIADIC parameter needs an array type")
  | .error .unsupported => throw (unsupported "routine_variadic_type" "VARIADIC needs a recognized concrete PostgreSQL array type")
  | .ok _ => pure ()
  match functionBehavior r with
  | .error .procedure => throw (invalid "postgresql.42P13" "This function attribute is prohibited in a procedure declaration")
  | .error .duplicate => throw (invalid "postgresql.42601" "Conflicting or redundant function options")
  | .error .invalidEstimate => throw (invalid "postgresql.22023" "COST and ROWS must be positive, and ROWS requires a set result")
  | .error .invalidParallel => throw (invalid "postgresql.42601" "Invalid parallel safety value")
  | .error .unsupported => throw (unsupported "routine_property" "Function property outside the CREATE profile")
  | .ok _ => pure ()
  if access : bodyAccessSupported r then return ⟨access⟩
  else throw (unsupported "nonvolatile_function_body" "This nonvolatile function needs additional read-only execution rules")

def signatureFailure : SignatureError → Failure
  | .missingTable => invalid "postgresql.42P01" "Routine %TYPE relation is absent from the supplied visible catalog"
  | .missingColumn => invalid "postgresql.42703" "Routine %TYPE column is absent from its relation"
  | .ambiguous => unsupported "routine_signature_catalog" "Supply unique relation and column identities"
  | .type => unsupported "routine_signature_type" "Routine signature requires a resolved type OID and a checked type modifier"
  | .setArgument => invalid "postgresql.42P13" "A routine argument or RETURNS TABLE column cannot be SETOF"
  | .anchorArity => invalid "postgresql.42601" "A %TYPE name requires a relation and column, with optional schema and database"
  | .shape => unsupported "routine_signature_reference" "Invalid routine signature type-reference position"

private def checkDefaults (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    (ds : List (Nat × Advanced.Expr)) → Except Failure (PLift (DefaultsValid p catalog r ds))
  | [] => pure ⟨.nil⟩
  | (i,e) :: rest => do
    match arg : r.arguments[i]? with
    | none => throw (invalid "routine.defaults" "Default argument index outside the declared signature")
    | some a =>
      match binding : routineType a.type with
      | none => throw (unsupported "routine.default_type" "The declared default target type needs a catalog binding")
      | some target =>
        if allowed : defaultOperand e = true then
          let checkChild := checkExpressionSubquery fuel p catalog []
          let t ← checkCompleteExprCore _ [] checkChild fuel p [] .empty e
          if used : t.uses = [] then
            if coercion : defaultAssignable e t.type target = true then
              return ⟨.cons arg allowed binding (used ▸ t.valid) t.collationValid coercion
                (← checkDefaults fuel p catalog r rest).down⟩
          throw (unsupported "routine.default_coercion" "This parameter default requires another assignment or literal input rule")
        else match e with
          | .scalarQuery _ | .arrayQuery _ => throw (invalid "postgresql.0A000" "Subqueries cannot appear in parameter defaults")
          | .column .. => throw (invalid "postgresql.42703" "Routine parameter defaults have no column or argument namespace")
          | _ => throw (unsupported "routine.default_operand" "This expression needs another parameter default rule")

private def checkConcrete (profile : Profile) (catalog : Catalog) (r : Routine) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (PLift (ConcreteCertificate profile catalog r caller)) := do
  if fuel = 0 then throw exhausted
  let access ← checkProperties r
  unless defaultOrder r do throw (invalid "postgresql.42P13" "Only trailing input parameters can have defaults")
  let ds ← checkDefaults fuel profile catalog r r.defaults
  if (triggerKind? r).isSome && !r.arguments.isEmpty then
    throw (invalid "postgresql.42P13" "A trigger function has no declared arguments")
  unless (outputArgs r).isEmpty || signatureNamesValid r do throw (invalid "routine_parameter_name" "Duplicate names in the routine argument namespace")
  unless agreesWithOutputs r do throw (invalid "routine_output_signature" "The RETURN declaration conflicts with the output parameters or lacks a result type")
  if supported : headerSupportedAt catalog caller r then
    let ⟨env⟩ ← checkEnvironment profile catalog (scalarParameters r)
    let body ← checkBody fuel profile catalog r caller
    return ⟨⟨env.wellFormed, env.collations, env.supported, supported, access.down, ds.down, body.down⟩⟩
  else throw (unsupported "routine_signature" "Routine argument names or declared types exceed the supported signature profile")

def check (profile : Profile) (catalog : Catalog) (r : Routine) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (PLift (Certificate profile catalog r caller)) := do
  if fuel = 0 then throw exhausted
  match h : invocationRoutine r caller.routineInvocationTypes (arrayPolymorphic r) with
  | .ok concrete => return ⟨.atInvocation h (← checkConcrete profile catalog concrete fuel caller).down⟩
  | .error .undeducibleResult => throw (invalid "postgresql.42P13" "The polymorphic result requires a determining input of the same family")
  | .error .outputConflict => throw (invalid "postgresql.42P13" "The declared return type must agree with the OUT parameter")
  | .error .sqlStandard => throw (invalid "postgresql.42P13" "Unquoted SQL function bodies cannot have polymorphic inputs")
  | .error .invocation => throw (unsupported "routine_polymorphic_invocation" "Supply the invocation's positional input types")
  | .error .argument => throw (unsupported "routine_polymorphic_binding" "These inputs do not establish a common polymorphic binding for the selected declaration")
  | .error .unsupportedType => throw (unsupported "routine_polymorphic_types" "This invocation requires further polymorphic type or call rules")

def checkDeclared (p : Profile) (catalog : Catalog) (source : Routine) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (DeclaredCertificate p catalog source caller) := do
  match binding : resolveSignature catalog source with
  | .error e => throw (signatureFailure e)
  | .ok effective => return ⟨effective,binding,(← check p catalog effective fuel caller).down⟩

def checkTrigger (profile : Profile) (catalog : Catalog) (r : Routine) (site : TriggerSite) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (TriggerCertificate profile catalog r site caller) := do
  if fuel = 0 then throw exhausted
  let access ← checkProperties r
  if !r.arguments.isEmpty then throw (invalid "postgresql.42P13" "A trigger function has no declared arguments")
  if head : headerSupported r then
    match lang : r.body with
    | .plpgsql block =>
      match h : triggerContext? r catalog site caller with
      | none => throw (unsupported "trigger_invocation_context" "Supply one represented ordinary table, valid firing metadata and disjoint transition table names")
      | some ctx =>
        let ⟨env⟩ ← checkEnvironment profile catalog (parameters r)
        let typed ← PLpgSQL.checkCompiled profile ctx fuel ctx.entryLocals block
        if complete : PLpgSQL.alwaysReturns block then
          have closed : ¬ PLpgSQL.FallsThrough block := fun path => by simp_all [path.noReturn]
          return ⟨block,ctx,lang,head,access.down,h,env.wellFormed,env.collations,env.supported,typed.down,closed⟩
        else throw (unsupported "routine_plpgsql_fallthrough" "The data trigger can reach its end without RETURN")
    | _ => throw (unsupported "trigger_language" "Trigger body analysis requires PL/pgSQL")
  else throw (unsupported "routine_signature" "Unsupported trigger signature")

end SQLean.RoutineContract
