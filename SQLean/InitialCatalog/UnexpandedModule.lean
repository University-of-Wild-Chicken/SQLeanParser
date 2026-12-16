import SQLean.InitialCatalog.Creation
import SQLean.LanguageRoutineContract.Checker

/-!
Fresh CREATE FUNCTION in language C with the literal object-file marker
left unexpanded. A missing argument precedes the validator. An unknown
scalar *result* may instead allocate a shell, rolled back on C validation
failure. Module absence is an explicit installation fact. This judgment
never applies inside extension expansion or to a caller-supplied snapshot.
-/
namespace SQLean.InitialCatalog.UnexpandedModule

open Advanced LanguageRoutineContract
open Lean (Json toJson)

def marker := "MODULE_PATHNAME"

private def c : Language := ⟨"c",13,false,true,2247,0⟩

def conditions : List String := [
  "A standalone C declaration as bootstrap superuser in a fresh PostgreSQL 16.15 database. The literal MODULE_PATHNAME has not undergone extension substitution.",
  "Stock C language and validator OIDs 13 and 2247. The default dynamic_library_path is $libdir. MODULE_PATHNAME is absent both there and in the backend working directory, with or without the platform suffix, with no preloaded match, interfering hooks or concurrent changes.",
  "The C validator checks the object file even when check_function_bodies is off. This judgment covers declaration failure, with no persistent shell or callable function."]

/-- Bare BIT retains an ObjectTypeName even without written bounds.
Keep the exact type position and require agreement with the AST. -/
private def written (d : RoutineDeclaration) : Bool :=
  (d.writtenTypes.map Prod.fst).Nodup && d.writtenTypes.all fun
    | (.argument i,.named t) => t == ⟨⟨.bit,[]⟩,false,false,[]⟩ &&
        d.arguments[i]?.any (·.type == t.lookupType)
    | _ => false

private def ordinaryShape (d : RoutineDeclaration) : Bool :=
  d.schema.all (· == "public") && ConversionContract.nameOk d.name &&
  !routineNames.contains d.name && !d.name.startsWith "_pg_" &&
  d.languages == ["c"] && !d.hasInlineBody && d.sources.length == 1 &&
  d.source.any (fun src => src.first == marker && src.second.all ConversionContract.nameOk) &&
  written d && d.typeColumns.isEmpty && d.defaults.isEmpty &&
  d.arguments.length ≤ 100 && (d.arguments.filterMap (·.name)).Nodup &&
  d.arguments.all (fun a => (a.mode == .input || a.mode == .output) &&
    a.name.all ConversionContract.nameOk && a.type.modifierValues.isEmpty) &&
  (match d.result with
   | .voidFunction | .inferredOutput => true
   | .scalar t | .setOf t => t.modifierValues.isEmpty
   | _ => false) &&
  d.clauses.all fun
    | .language _ | .source _ | .property (.strict _) | .property (.parallelSafety _)
    | .property (.volatility _) => true
    | _ => false

private def environment? (d : RoutineDeclaration) : Option State := do
  guard (ordinaryShape d)
  let s ← initialRoutineState [d.name]
  return {s with languages := c :: s.languages, freshShellTypes := true, absentLibraries := [marker]}

private def preflight (s : State) (d : RoutineDeclaration) : Bool :=
  legal s && s.superuser && s.closedTypes && s.closedRoutines.contains d.name &&
  s.existing.isEmpty && s.createSchemas.contains "public" &&
  (creationNamespace s d.schema).toOption == some "public" &&
  (declarationOptions d).isOk && (attributes s d c).isOk &&
  (transformTypes s d c).toOption == some [] && s.absentLibraries.contains marker

structure Layout where
  allTypes : List Nat
  inputs : List Nat
  output : Nat
  many : Bool
  shell : Option Name
  extraPseudo : Bool

/-- Missing IN arguments here are ordinary unqualified type names.
Check each earlier position in order, preserving all argument modes. -/
private def missing? (s : State) (d : RoutineDeclaration) : Option (Nat × Name) := do
  for (arg,i) in d.arguments.zipIdx do
    match typeOid s arg.type [2281] with
    | .ok _ => pure ()
    | .error (.sql "42704") =>
      let ⟨.named none name,[]⟩ := arg.type | none
      guard (arg.mode == .input && ConversionContract.nameOk name)
      return (i+1,name)
    | _ => none
  none

/-- The general signature checker admits internal inputs and C shell
results. The two additional pseudo-type rules are confined to all-IN
signatures. Neither admits arbitrary polymorphic or internal outputs. -/
private def ready? (s : State) (d : RoutineDeclaration) : Option Layout := do
  let allTypes ← d.arguments.mapM fun a => (typeOid s a.type [2277,2281]).toOption
  let inputs := (d.arguments.zip allTypes).filterMap fun (a,id) =>
    if a.mode == .input then some id else none
  match signature s d with
  | .ok (args,ret,many) =>
    guard (inputs == args)
    let shell := shellResult? s d
    guard ((ret == 0) == shell.isSome)
    return ⟨allTypes,args,ret,many,shell,false⟩
  | .error (.outside "pseudo-type") =>
    guard (d.arguments.all (·.mode == .input))
    let .scalar out := d.result | none
    let ret ← (typeOid s out [325,2281]).toOption
    guard ((inputs == [2281] && ret == 325) ||
      (inputs.contains 2277 && ([16,701].contains ret || (ret == 2281 && inputs.contains 2281))))
    return ⟨allTypes,inputs,ret,false,none,true⟩
  | _ => none

inductive Stage (s : State) (d : RoutineDeclaration) where
  | argument (position : Nat) (name : Name) (first : missing? s d = some (position,name))
      (failure : parameters s d = .error (.sql "42704"))
      (rejected : signature s d = .error (.sql "42704"))
  | validator (layout : Layout) (resolved : ready? s d = some layout)
      (symbol : String) (source : bodyStrings c d.name d.source = .ok (symbol,some marker))

private def stage? (s : State) (d : RoutineDeclaration) : Option (Stage s d) := do
  match first : missing? s d with
  | some (i,n) =>
    match failure : parameters s d, rejected : signature s d with
    | .error (.sql "42704"), .error (.sql "42704") => return .argument i n first failure rejected
    | _,_ => none
  | none =>
    match resolved : ready? s d, source : bodyStrings c d.name d.source with
    | some layout, .ok (symbol,some "MODULE_PATHNAME") => return .validator layout resolved symbol source
    | _,_ => none

structure Refused (d : RoutineDeclaration) where
  state : State
  setup : environment? d = some state
  prerequisites : preflight state d = true
  named : effectiveLanguage d = some "c"
  lookup : findLanguage state "c" = .ok c
  empty : state.libraries = []
  stage : Stage state d

/-- C has no deferred body constructor. Disabling check_function_bodies
cannot supply a library entry or a no-validator certificate. -/
theorem noLink (s : State) (empty : s.libraries = []) (enabled : Bool)
    (symbol : String) (file : Option String) (sqlBody : String → Prop) :
    ¬ BodyBound {s with checkFunctionBodies := enabled} c symbol file sqlBody := by
  intro proof
  cases proof <;> simp_all [c]

theorem Refused.noRegistration {d : RoutineDeclaration} (r : Refused d) {sqlBody : String → Prop}
    (cert : Certificate r.state d sqlBody) : False := by
  have same := Option.some.inj (cert.named.symm.trans r.named)
  have found := cert.languageLookup
  rw [same,r.lookup] at found
  have lang := Except.ok.inj found
  have validated := cert.validated
  rw [← lang] at validated
  exact noLink r.state r.empty r.state.checkFunctionBodies _ _ _ validated

def refute? (d : RoutineDeclaration) : Option (Refused d) := do
  match setup : environment? d with
  | none => none
  | some s =>
    match pre : preflight s d, named : effectiveLanguage d, missing : s.libraries with
    | true, some "c", [] =>
      match found : findLanguage s "c" with
      | .ok lang =>
        if same : lang = c then
          return ⟨s,setup,pre,named,same ▸ found,missing,← stage? s d⟩
        else none
      | _ => none
    | _, _, _ => none

def Refused.code {d} (r : Refused d) : String := match r.stage with
  | .argument .. => "42704"
  | .validator .. => "58P01"

def Refused.detail {d} (r : Refused d) : String := match r.stage with
  | .argument _ n .. => s!"type {n} does not exist"
  | .validator .. => "could not access file \"MODULE_PATHNAME\": No such file or directory"

def Refused.report {d} (r : Refused d) : Json :=
  let fields : List (String × Json) := [("routine",toJson d.name),("file",toJson marker)]
  Json.mkObj (fields ++ match r.stage with
    | .argument i n .. => [("stage","parameter-type"),("position",toJson i),("type",toJson n)]
    | .validator l _ symbol _ =>
      [("stage","c-validator"),("symbol",toJson symbol),("allTypes",toJson l.allTypes),
       ("inputs",toJson l.inputs),("returnsSet",toJson l.many),("extraPseudo",toJson l.extraPseudo),
       ("result",if l.output == 0 then Json.null else toJson l.output),("shell",toJson l.shell)])

end SQLean.InitialCatalog.UnexpandedModule
