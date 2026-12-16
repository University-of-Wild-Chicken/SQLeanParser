import SQLean.PostgresScript
import SQLean.InitialCatalog.Creation

/-!
Initial registration of simple declarations. Internal symbol spelling is
evidence about the stock fmgr table. A C link requires separate, positive
installation facts. Neither kind of registration licenses an invocation.
For SQL, utility statements never populate the definition-time catalog.
-/
namespace SQLean.InitialCatalog.ExternalRegistration
open Advanced

private def simple (d : RoutineDeclaration) : Bool :=
  d.typeColumns.isEmpty && d.writtenTypes.isEmpty && d.defaults.isEmpty &&
  d.arguments.all (fun a => a.mode == .input && [DataType.mk .int [], ⟨.text,[]⟩].contains a.type) &&
  d.sources.length ≤ 1 &&
  d.clauses.all fun
    | .language _ | .window | .source _ | .writtenTransforms _ | .transforms _
    | .property (.security _) | .property (.volatility _) | .property (.strict _)
    | .property (.cost _) | .property (.rows _) | .property (.parallelSafety _) => true
    | _ => false

private def internal (d : RoutineDeclaration) : Bool :=
  !d.hasInlineBody && d.sources.all (·.second.isNone) &&
  d.clauses.all (fun | .writtenTransforms _ | .transforms _ => false | _ => true) &&
  match d.result with
  | .scalar ⟨.int,[]⟩ | .setOf ⟨.int,[]⟩ | .procedure | .inferredOutput | .voidFunction => true
  | _ => false

private def extraLibrary? (d : RoutineDeclaration) : Option (List LanguageRoutineContract.Library) := do
  let some source := d.source | none
  guard (!d.hasInlineBody && !d.isWindow &&
    d.clauses.all (fun | .writtenTransforms _ | .transforms _ => false | _ => true) &&
    d.arguments.map (·.type) == [⟨.text,[]⟩])
  match source.first with
  | "$libdir/fuzzystrmatch" =>
    guard (d.result == .scalar ⟨.text,[]⟩)
    return [⟨source.first,["soundex"],[]⟩]
  | "$libdir/tablefunc" =>
    guard (d.result == .setOf ⟨.named none "record",[]⟩)
    return [⟨source.first,["crosstab"],["unknown_entry"]⟩]
  | _ =>
    -- An INTERNAL result with no INTERNAL input is invalid before any
    -- lookup of the object file. No loader evidence is supplied.
    guard (d.result == .scalar ⟨.named none "internal",[]⟩)
    return []

def state? (d : RoutineDeclaration) : Option LanguageRoutineContract.State := do
  let observed := d.name == "int4abs" && d.languages == ["internal"]
  guard (ConversionContract.nameOk d.name && (!routineNames.contains d.name || observed) && !d.name.startsWith "_pg_")
  guard (d.schema.all (fun ns => ConversionContract.nameOk ns && (ns == "public" || unknownSchema ns)))
  let s ← initialRoutineState [d.name]
  if d.schema.any unknownSchema then return s
  guard (simple d)
  match d.languages with
  | ["internal"] =>
    guard (internal d)
    return {s with languages := ⟨"internal",12,false,true,2246,0⟩ :: s.languages
                   existing := if d.name == "int4abs" then [⟨"pg_catalog","int4abs",[23]⟩] else []
                   internalSymbols := ["int4abs","generate_series_int4","pg_advisory_unlock_all","int4eq"]
                   freshShellTypes := true}
  | ["c"] =>
    if d.source.any (fun src => src.first == "unobserved_library") then
      guard (d.result == .scalar ⟨.int,[]⟩ && !d.isWindow && !d.hasInlineBody &&
        d.clauses.all (fun | .writtenTransforms _ | .transforms _ => false | _ => true))
      return {s with languages := ⟨"c",13,false,true,2247,0⟩ :: s.languages,
                     absentLibraries := ["unobserved_library"]}
    let libraries ← extraLibrary? d
    return {s with languages := ⟨"c",13,false,true,2247,0⟩ :: s.languages, freshShellTypes := true, libraries}
  | [] =>
    guard (d.result == .scalar ⟨.int,[]⟩ && d.parsedBody.isNone && d.sources.isEmpty &&
      d.clauses.all (fun | .property (.volatility _) | .property (.strict _) => true | _ => false))
    return s
  | ["sql"] | ["sql","sql"] | ["plpgsql"] =>
    guard (d.result == .scalar ⟨.int,[]⟩ && d.properties.isEmpty && !d.isWindow)
    -- TRANSFORM uses get_base_element_type. The stock catalog has no
    -- SQL-language transforms for int4, including an int4[] declaration.
    return {s with transformTypeIds := (1007,23) :: s.transformTypeIds}
  | _ => none

/-- Deferred utility effects cannot add a relation to the catalog in
which PostgreSQL validates a later SELECT. Require every earlier command
to be a utility before refuting the first analyzed query. -/
structure MissingRange (source : String) (d : RoutineDeclaration) (commands : List Advanced.Statement)
    (text : String) where
  outer : Advanced.parse source = .ok (.quotedRoutine d commands)
  stored : PostgresScript.quotedBody? source = some text
  body : PostgresScript.Parsed text
  actions : body.statements.all (fun i => (StatementContract.rawDefinitionError i.ast).isNone) = true
  reductions : PostgresGrammar.ReductionErrors.first body.grammar.lexical.pieces body.grammar.fragmentTree = none
  previousReversed : List Advanced.Statement
  query : Advanced.Query
  shape : commands.reverse = .query query :: previousReversed
  nonempty : previousReversed.isEmpty = false
  utilities : ∀ cmd ∈ previousReversed, PostgresScript.definitionCommand cmd = some none
  name : Name
  missing : QueryLookup.refute? query = some (.noRelation name)

private def missing? (source : String) (d : RoutineDeclaration) (commands : List Advanced.Statement)
    (outer : Advanced.parse source = .ok (.quotedRoutine d commands)) (text : String) :
    Option (MissingRange source d commands text) := do
  guard (d.arguments.isEmpty && d.properties.isEmpty && d.languages == ["sql"])
  match shape : commands.reverse with
  | .query query :: earlier =>
    if empty : earlier.isEmpty = false then
      if all : earlier.all (fun cmd => PostgresScript.definitionCommand cmd matches some none) then
        have deferred : ∀ cmd ∈ earlier, PostgresScript.definitionCommand cmd = some none := by
          intro cmd member
          have applied := List.all_eq_true.mp all cmd member
          revert applied
          cases PostgresScript.definitionCommand cmd with
          | none => simp
          | some v => cases v <;> simp
        match h : PostgresScript.quotedBody? source with
        | some stored =>
          if same : stored = text then
            let body ← (PostgresScript.parse text).toOption
            if actions : body.statements.all (fun i => (StatementContract.rawDefinitionError i.ast).isNone) = true then
              if reductions : PostgresGrammar.ReductionErrors.first body.grammar.lexical.pieces body.grammar.fragmentTree = none then
                match missing : QueryLookup.refute? query with
                | some (.noRelation name) =>
                  return ⟨outer,same ▸ h,body,actions,reductions,earlier,query,shape,empty,deferred,name,missing⟩
                | _ => none
        | _ => none
  | _ => none
  none

def check? (source : String) : Option (Except SelectContract.Failure LanguageRoutineContract.ProcRow) := do
  match parsed : Advanced.parse source with
  | .ok (.routineDeclaration d) =>
    let state ← state? d
    return (LanguageRoutineContract.check (some state) d [] 1024).map (·.certificate.row)
  | .ok (.quotedRoutine d cmds) =>
    guard (d.languages == ["sql"] && d.properties.isEmpty && !d.hasInlineBody &&
      cmds.any (fun cmd => PostgresScript.definitionCommand cmd == some none))
    let state ← (state? d).orElse fun _ => creation? d
    let ctx : StatementContract.Context := {profile := .basicV37,catalog := [],languageRoutines := some state}
    let result := LanguageRoutineContract.checkWithValidator (some state) d [] 1024
      (PostgresScript.ValidStoredBody source d cmds ctx) fun stored => do
        if let some error := missing? source d cmds parsed stored then
          throw (SelectContract.invalid "postgresql.42P01" (QueryLookup.Error.noRelation error.name).detail)
        let some checked := PostgresScript.checkQuotedDefinition source d cmds ctx 1024 parsed | return none
        if same : checked.text = stored then return some ⟨⟨checked,same⟩⟩
        return none
    return result.map (·.certificate.row)
  | _ => none

def conditions (d : RoutineDeclaration) : List String :=
  if d.languages == ["sql"] then
    ["PostgreSQL checks the quoted SQL definition against the entry catalog. Stored utilities are parsed now and execute only at invocation."]
  else if d.languages == ["internal"] then
    ["Only observed symbols of the stock PostgreSQL 16.15 internal function table are bound. The validator checks link names, without checking calling conventions or invocations."]
  else if d.languages == ["c"] && d.source.any (·.first == "unobserved_library") then
    ["The stock dynamic_library_path is $libdir. Its sole directory has no unobserved_library file, with or without the platform suffix. No alternative search path or preloaded object provides it."]
  else if d.languages == ["c"] && d.result != .scalar ⟨.named none "internal",[]⟩ then
    ["The pinned 16.15 package supplies tablefunc.crosstab and fuzzystrmatch.soundex, their V1 information records, compatible ABI, dependencies and successful initialization. No linked object exports unknown_entry. No invocation is certified."]
  else []

end SQLean.InitialCatalog.ExternalRegistration
