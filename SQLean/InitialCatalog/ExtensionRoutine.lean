import SQLean.InitialCatalog.Creation
import SQLean.InitialCatalog.ExtensionLibraries
import SQLean.LanguageRoutineContract.Checker
import SQLean.LanguageRoutineContract.Json

/-! Standalone CREATE FUNCTION in a new PostgreSQL 16.15 database.
The C or INTERNAL validator establishes a loadable symbol. It does not
prove compatibility of the declared types with the implementation. -/
namespace SQLean.InitialCatalog.ExtensionRoutine
open Advanced LanguageRoutineContract
open Lean (Json toJson)

/-- Complete input identities of overlapping stock names, checked
against pg_proc. The default creation schema is still public. -/
private def overlaps : List Identity :=
  [⟨"pg_catalog","gen_random_uuid",[]⟩,
   ⟨"pg_catalog","plpgsql_call_handler",[]⟩,
   ⟨"pg_catalog","plpgsql_inline_handler",[2281]⟩,
   ⟨"pg_catalog","plpgsql_validator",[26]⟩,
   ⟨"pg_catalog","querytree",[3615]⟩,
   ⟨"pg_catalog","texticlike",[25,25]⟩,
   ⟨"pg_catalog","texticnlike",[25,25]⟩,
   ⟨"pg_catalog","texticregexeq",[25,25]⟩,
   ⟨"pg_catalog","texticregexne",[25,25]⟩]

private def writtenType : RoutineTypePosition × RoutineTargetType → Bool
  | (_,.named w) => !w.setOf && w.bounds.isEmpty && !w.arrayKeyword &&
      w.base.modifierValues.isEmpty
  | _ => false

private def supported (r : RoutineDeclaration) : Bool :=
  ConversionContract.nameOk r.name && !r.name.startsWith "_pg_" &&
  (!routineNames.contains r.name || overlaps.any (·.name == r.name)) &&
  r.schema.all (fun n => n == "public" || (n == "pg_catalog" && !routineNames.contains r.name)) &&
  !r.hasInlineBody && r.typeColumns.isEmpty && r.writtenTypes.all writtenType &&
  r.sources.length == 1 && r.arguments.length ≤ 100 &&
  r.arguments.all (fun a => a.name.all ConversionContract.nameOk &&
    (a.mode == .input || a.mode == .output) && a.type.modifierValues.isEmpty) &&
  (match r.result with
   | .scalar t | .setOf t => t.modifierValues.isEmpty
   | .inferredOutput | .voidFunction => true
   | _ => false) &&
  r.clauses.all fun
    | .language _ | .source _ | .property (.volatility _) | .property (.strict _)
    | .property (.parallelSafety _) | .property (.security _) => true
    | _ => false

structure Context where
  state : State
  language : Language
  symbol : Name
  library : Option String

/-- A missing library, unknown symbol or unmodeled name collision is an
open lookup, even when another stage might reject the signature. -/
def context? (r : RoutineDeclaration) : Option Context := do
  let lang ← match r.languages with
    | ["internal"] => some (Language.mk "internal" 12 false true 2246 0)
    | ["c"] => some (Language.mk "c" 13 false true 2247 0)
    | _ => none
  guard (supported r)
  let (symbol,path) ← (bodyStrings lang r.name r.source).toOption
  let libs ← match path with
    | none => do
      guard (lang.oid == 12 && ExtensionLibraries.internalSymbols.contains symbol)
      pure []
    | some file => do
      let lib ← ExtensionLibraries.installed.find? (·.spelling == file)
      guard (lang.oid == 13 && lib.symbols.contains symbol)
      pure [lib]
  let s ← initialRoutineState [r.name]
  let state := {s with
    languages := lang :: s.languages
    existing := overlaps.filter (·.name == r.name)
    internalSymbols := ExtensionLibraries.internalSymbols
    libraries := libs
    freshShellTypes := true}
  return ⟨state,lang,symbol,path⟩

private def defaults? (s : State) (r : RoutineDeclaration) :=
  if r.languages == ["c"] then objectDefaults? s r else internalDefaults? s r

/-- Carry the language contract's full registration proof. Result OID
zero is a fresh shell, and has a separate name and no assigned OID. -/
structure Valid (r : RoutineDeclaration) (ctx : Context) where
  registration : Registered (some ctx.state) r
  checked : check (some ctx.state) r [] 1024 = .ok registration
  inputs : List InputDefault
  defaults : defaults? ctx.state r = some inputs
  shell : (registration.certificate.row.result == 0) = (shellResult? ctx.state r).isSome
  symbol : registration.certificate.row.source = ctx.symbol
  file : registration.certificate.row.binary = ctx.library

variable {r : RoutineDeclaration} {ctx : Context}

def Valid.row (p : Valid r ctx) := p.registration.certificate.row

theorem Valid.unique (a b : Valid r ctx) : a.row = b.row ∧ a.inputs = b.inputs := by
  have eq := Except.ok.inj (a.checked.symm.trans b.checked)
  exact ⟨congrArg (fun x => x.certificate.row) eq, Option.some.inj (a.defaults.symm.trans b.defaults)⟩

theorem Valid.fresh (v : Valid r ctx) : ctx.state.existing.contains v.row.toIdentity = false := by
  rw [show ctx.state = v.registration.before from Option.some.inj v.registration.supplied]
  exact v.registration.certificate.fresh

/-- A negative decision must agree with the signature rule independently
of the checker and rule out any registration in this same catalog. -/
inductive Judgment (r : RoutineDeclaration) (ctx : Context) where
  | accept (v : Valid r ctx)
  | reject (code : String) (failure : signature ctx.state r = .error (.sql code))
      (refutes : ∀ _reg : Registered (some ctx.state) r, False)

private def judge? (r : RoutineDeclaration) (ctx : Context) : Option (Judgment r ctx) := do
  match h : check (some ctx.state) r [] 1024 with
  | .ok reg =>
    let ⟨ds,hd⟩ ← (defaults? ctx.state r).attach
    if shell : (reg.certificate.row.result == 0) = (shellResult? ctx.state r).isSome then
      if link : reg.certificate.row.source = ctx.symbol then
        if file : reg.certificate.row.binary = ctx.library then
          return .accept ⟨reg,h,ds,hd,shell,link,file⟩
    none
  | .error (.invalid diag) =>
    match hs : signature ctx.state r with
    | .error (.sql code) =>
      guard (diag.code == "postgresql." ++ code)
      return .reject code hs (by
        intro reg
        have agree : ctx.state = reg.before := Option.some.inj reg.supplied
        rw [agree,reg.certificate.types] at hs
        contradiction)
    | _ => none
  | .error _ => none

structure Certificate (r : RoutineDeclaration) where
  context : Context
  inventory : context? r = some context
  decision : Judgment r context

def check? (r : RoutineDeclaration) : Option (Certificate r) := do
  let ⟨ctx,h⟩ ← (context? r).attach
  return ⟨ctx,h,← judge? r ctx⟩

def Certificate.issue (p : Certificate r) : Option String :=
  match p.decision with
  | .accept _ => none
  | .reject code _ _ => some code

def Certificate.fields (p : Certificate r) : List (String × Json) :=
  ("stage","language-creation") :: match p.decision with
    | .accept v => [("outputRoutine",v.row.reportJson)]
    | .reject .. => []

def Certificate.json (p : Certificate r) : Json :=
  let (inputs,shell) := match p.decision with
    | .accept v => (v.inputs,shellResult? p.context.state r)
    | .reject .. => ([],none)
  let details := inputs.map fun d => Json.mkObj [("position",toJson d.position),
    ("typeOid",toJson d.typeOid),("value",toJson d.value)]
  Json.mkObj [("schema",toJson (r.schema.getD "public")),("name",toJson r.name),
    ("language",toJson p.context.language.name),("symbol",toJson p.context.symbol),
    ("library",toJson p.context.library),("defaults",toJson details),("shellType",toJson shell)]

def conditions := creationConditions ++ [
  "One standalone declaration after substitution, with no extension installation state. Stock C and INTERNAL language validators and type input functions.",
  "The packaged PostgreSQL 16.15 object files and dependencies resolve under $libdir, with matching module magic, V1 entries, stock internal links and no conflicting preload.",
  "A result OID of zero represents a newly allocated shell named in shellType. No invocation, implementation signature or runtime behavior is certified."]

end SQLean.InitialCatalog.ExtensionRoutine
