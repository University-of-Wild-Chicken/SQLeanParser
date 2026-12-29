import SQLean.LanguageRoutineContract.Spec
import SQLean.AdvancedParser
import SQLean.PLpgSQL.Checker

namespace SQLean.LanguageRoutineContract
open Advanced SelectContract

private def failure : Error → Failure
  | .sql code => invalid ("postgresql." ++ code) "PostgreSQL routine declaration or anonymous execution precondition failed"
  | .outside rule => unsupported "language_routine.catalog" s!"Additional evidence is required for {rule}"

private def need (p : Prop) [Decidable p] (err : Error) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw (failure err)

private def observed {α : Type} (v : Except Error α) : Except Failure {x // v = .ok x} :=
  match v with
  | .error e => .error (failure e)
  | .ok x => .ok ⟨x,rfl⟩

private def bindBody (s : State) (l : Language) (symbol : String) (file : Option String)
    (sqlBody : String → Prop) (verify : (text : String) → Except Failure (Option (PLift (sqlBody text)))) :
    Except Failure (PLift (BodyBound s l symbol file sqlBody)) := do
  if lang : l.oid = 12 then
    let ⟨v⟩ ← need (l.validator = 2246) (.outside "internal validator identity")
    let ⟨f⟩ ← need (file = none) (.outside "internal function source")
    if bound : symbol ∈ s.internalSymbols then return ⟨.internal lang v bound f⟩
    throw (failure (if s.absentInternal.contains symbol then .sql "42883" else .outside "internal symbol"))
  if lang : l.oid = 13 then
    let ⟨v⟩ ← need (l.validator = 2247) (.outside "C validator identity")
    let some path := file | throw (failure (.outside "C object file"))
    match hit : s.libraries.find? (·.spelling == path) with
    | none => throw (failure (if s.absentLibraries.contains path then .sql "58P01" else .outside "library resolution"))
    | some lib =>
      let ⟨f⟩ ← need (file = some lib.spelling) (.outside "library path")
      if b : symbol ∈ lib.symbols then return ⟨.objectFile lang v (List.mem_of_find?_eq_some hit) f b⟩
      throw (failure (if lib.absentSymbols.contains symbol then .sql "42883" else .outside "library symbol"))
  if disabled : s.checkFunctionBodies = false then
    if sourceOnly : file = none then
      if sql : l.oid = 14 ∧ l.name = "sql" ∧ l.validator = 2248 then
        return ⟨.deferred disabled sourceOnly (.inl sql)⟩
      if pl : l.name = "plpgsql" ∧ l.validator ≠ 0 ∧ s.plpgsqlValidator = some l.validator then
        return ⟨.deferred disabled sourceOnly (.inr pl)⟩
  if enabled : s.checkFunctionBodies = true then
    if sql : l.oid = 14 ∧ l.name = "sql" ∧ l.validator = 2248 then
      if let some code := PostgresGrammar.routineBodyError? symbol then throw (failure (.sql code))
      if sourceOnly : file = none then
        if let some checked ← verify symbol then return ⟨.sqlAnalyzed enabled sourceOnly sql checked.down⟩
    if pl : l.name = "plpgsql" ∧ l.validator ≠ 0 ∧ s.plpgsqlValidator = some l.validator then
      if sourceOnly : file = none then
        if let some checked ← verify symbol then return ⟨.plCompiled enabled sourceOnly pl checked.down⟩
  if s.checkFunctionBodies && l.name == "plpgsql" && l.validator != 0 &&
      (missingPLBlock symbol || (s.plpgsqlValidator == some l.validator && (plStructureError? symbol).isSome)) then throw (failure (.sql "42601"))
  let ⟨ext⟩ ← need (l.oid ∉ [12,13,14] ∧ l.name ≠ "plpgsql") (.outside "built-in routine body")
  let ⟨v⟩ ← need (l.validator = 0) (.outside "installed language validator")
  return ⟨.noValidator ext v⟩

/-- A lone malformed option can fail inside compute_function_attributes
before the missing language or return type is reported. A support name
requires the matching internal-argument signature and role checks. -/
def loneOption (s : State) (r : RoutineDeclaration) : Except Error Unit := do
  if r.result == .procedure || r.hasInlineBody then return ()
  match r.clauses with
  | [.property (.parallelSafety n)] =>
    unless ["safe","restricted","unsafe"].contains n do throw (.sql "42601")
  | [.property (.support fn)] =>
    if fn.database.isNone && fn.schema.isNone && ConversionContract.nameOk fn.name &&
        s.closedRoutines.contains fn.name && !s.existing.any (·.name == fn.name) then
      throw (.sql "42883")
    throw (.outside "support function resolution before language")
  | _ => return ()

def checkWithValidator (state : Option State) (r : RoutineDeclaration) (params : ParameterEnv) (fuel : Nat)
    (sqlBody : String → Prop) (verify : (text : String) → Except Failure (Option (PLift (sqlBody text)))) :
    Except Failure (Registered state r sqlBody) := do
  if fuel == 0 then throw exhausted
  unless params.isEmpty do throw (failure (.outside "externally supplied parameters"))
  match h : state with
  | none =>
    if r.languages == ["sql"] && r.sources.length == 1 && !r.hasInlineBody then
      if let some ⟨body,none⟩ := r.source then
        if PostgresGrammar.parse body matches .error (.grammatical (.syntax ..)) then
          throw (invalid "routine.sql_body_syntax" "The quoted SQL body fails the PostgreSQL SQL grammar")
    if (effectiveLanguage r).isNone && r.schema.isNone && r.properties.isEmpty then throw (invalid "routine.language" "A quoted or omitted body requires an explicit language")
    throw (failure (.outside "creation namespace and languages"))
  | some s =>
    let ⟨wf⟩ ← need (legal s = true) (.outside "inconsistent catalog")
    let ⟨ns,target⟩ ← observed (creationNamespace s r.schema)
    let ⟨_⟩ ← need (ns ∈ s.schemas) (.sql "3F000")
    let ⟨create⟩ ← need (ns ∈ s.createSchemas) (.sql "42501")
    let ⟨_,opts⟩ ← observed (declarationOptions r)
    let _ ← observed (loneOption s r)
    let some n := effectiveLanguage r | throw (failure (.sql "42P13"))
    let ⟨l,found⟩ ← observed (findLanguage s n)
    let ⟨named⟩ ← need (effectiveLanguage r = some l.name) (.outside "language identity")
    let ⟨a,attrs⟩ ← observed (attributes s r l)
    if absentAnchor s r then throw (failure (.sql "42P01"))
    let ⟨written⟩ ← need (r.typeColumns = []) (.outside "column-referenced signature")
    let ⟨trfs,transformed⟩ ← observed (transformTypes s r l)
    let ⟨(args,ret,set),sig⟩ ← observed (signature s r)
    if r.hasInlineBody && (r.source.isSome || l.oid != 14) then throw (failure (.sql "42P13"))
    let ⟨externalSource⟩ ← need (r.hasInlineBody = false) (.outside "SQL-standard window or transform routine")
    let ⟨(symbol,file),strings⟩ ← observed (bodyStrings l r.name r.source)
    let ⟨layout,bindLayout⟩ ← observed ((parameters s r).map (·.layout))
    let row : ProcRow := {
      parameterLayout := layout
      argumentNames := storedArgumentNames r
      toIdentity := ⟨ns,r.name,args⟩
      toAttributes := a
      language := l.oid
      owner := s.actor
      kind := routineKind r
      result := ret
      setResult := set
      source := symbol
      binary := file }
    let ⟨closed⟩ ← need (r.name ∈ s.closedRoutines) (.outside "overload inventory")
    let ⟨fresh⟩ ← need (s.existing.contains row.toIdentity = false)
      (if r.replace then .outside "replacement compatibility" else .sql "42723")
    let ⟨body⟩ ← bindBody s l symbol file sqlBody verify
    let ⟨registered⟩ ← need (l.name = n) (.outside "language name")
    return ⟨s,h,⟨row,wf,target,create,by simpa using opts,l,named,registered.symm ▸ found,attrs,written,trfs,transformed,externalSource,sig,bindLayout,rfl,strings,body,
      rfl,rfl,rfl,rfl,closed,fresh⟩⟩

def checkWithBody (state : Option State) (r : RoutineDeclaration) (params : ParameterEnv) (fuel : Nat)
    (sqlBody : String → Prop) (verify : (text : String) → Option (PLift (sqlBody text))) :
    Except Failure (Registered state r sqlBody) :=
  checkWithValidator state r params fuel sqlBody (fun text => pure (verify text))

def check (state : Option State) (r : RoutineDeclaration) (params : ParameterEnv) (fuel : Nat) :
    Except Failure (Registered state r) :=
  checkWithBody state r params fuel (fun _ => False) (fun _ => none)

def checkBuiltinAccess (state : Option State) (r : Routine) : Except Failure (PLift (BuiltinAccess r state)) := do
  match h : state with
  | none => return ⟨h.symm ▸ BuiltinAccess.assumed⟩
  | some s =>
    let ⟨wf⟩ ← need (legal s = true) (.outside "inconsistent catalog")
    let ⟨ns,target⟩ ← observed (creationNamespace s r.schema)
    let ⟨nsExists⟩ ← need (ns ∈ s.schemas) (.sql "3F000")
    let ⟨create⟩ ← need (ns ∈ s.createSchemas) (.sql "42501")
    let ⟨l,found⟩ ← observed (findLanguage s (builtinLanguage r))
    let ⟨v⟩ ← need (l.validator ≠ 0) (.outside "built-in validator")
    let ⟨on⟩ ← need (s.checkFunctionBodies = true) (.outside "deferred body validation")
    return ⟨h.symm ▸ BuiltinAccess.registered ⟨⟨wf,ns,target,create,l,found,v,on,nsExists⟩⟩⟩

def checkPLAccess (state : Option State) : Except Failure (PLift (InlineAccess state)) := do
  match h : state with
  | none => return ⟨h.symm ▸ InlineAccess.assumed⟩
  | some s =>
    let ⟨wf⟩ ← need (legal s = true) (.outside "inconsistent catalog")
    let ⟨l,found⟩ ← observed (findLanguage s "plpgsql")
    let ⟨inlineOk⟩ ← need (l.inlineHandler ≠ 0) (.sql "0A000")
    return ⟨h.symm ▸ InlineAccess.registered wf found inlineOk⟩

def TypedBlock (p : Profile) (c : Catalog) (caller : PLpgSQL.Caller) (src : String) : Prop :=
  ∃ b, Advanced.parsePLBlock src = .ok b ∧ PLpgSQL.Certificate p b c caller

def checkDo (state : Option State) (opts : List DoOption) (p : Profile) (c : Catalog) (caller : PLpgSQL.Caller)
    (params : ParameterEnv) (fuel : Nat) : Except Failure (Anonymous state opts (TypedBlock p c caller)) := do
  if fuel == 0 then throw exhausted
  unless params.isEmpty do throw (failure (.outside "externally supplied parameters"))
  let ⟨count⟩ ← need ((doLanguages opts).length ≤ 1) (.sql "42601")
  match single : doBodies opts with
  | [body] =>
    let n := (doLanguages opts).head?.getD "plpgsql"
    match h : state with
    | none =>
      throw (failure (.outside "inline handler and effective language privileges"))
    | some s =>
      let ⟨_⟩ ← need (legal s = true) (.outside "inconsistent catalog")
      let ⟨l,found⟩ ← observed (findLanguage s n)
      let ⟨inlineOk⟩ ← need (l.inlineHandler ≠ 0) (.sql "0A000")
      let some pl := s.languages.find? (·.name == "plpgsql") | throw (failure (.outside "inline language implementation"))
      let ⟨registered⟩ ← need (s.languages.find? (·.name == "plpgsql") = some pl) (.outside "installed PL/pgSQL")
      let ⟨same⟩ ← need (l.inlineHandler = pl.inlineHandler) (.outside "inline handler implementation")
      if missingPLBlock body || (plStructureError? body).isSome then throw (failure (.sql "42601"))
      match parsed : Advanced.parsePLBlock body with
      | .error _ => throw (failure (.outside "embedded PL/pgSQL grammar"))
      | .ok b =>
        let ⟨cert⟩ ← PLpgSQL.check p fuel b c caller
        return ⟨s,h,l,found,count,body,single,inlineOk,pl,registered,same,⟨b,parsed,cert⟩⟩
  | _ => throw (failure (.sql "42601"))

end SQLean.LanguageRoutineContract
