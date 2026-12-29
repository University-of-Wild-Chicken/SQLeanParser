import SQLean.InitialCatalog.ControlSettings
import SQLean.InitialCatalog.UnexpandedModule
import SQLean.SystemConfigContract.FileActions

/-! Static file obligations. The auto-configuration writer preserves the
original string after validating the amount in the parameter's native unit.
C function registration requires the literal module, even when the name
looks like a substitution token in a client-side template. -/
namespace SQLean.InitialCatalog.ResourceAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-resource-analysis-v0.1"

def relevant : Advanced.Statement → Bool
  | .systemConfig _ | .routineDeclaration _ => true
  | _ => false

structure Result where
  conditions : List String
  facts : Json
  issue : Option SelectContract.Diagnostic := none

namespace AutoConfig
open SystemConfigContract

/-- Unsigned decimal magnitudes only. Leading zeroes would select the
base-zero reader. Never infer a unit from a mixed-case approximation. -/
def normalize? (s : String) : Option Nat := do
  guard (s.utf8ByteSize ≤ 14)
  let digits := String.ofList (s.toList.takeWhile Char.isDigit)
  let value ← digits.toNat?
  guard (digits == toString value && value ≤ 2147483647)
  let unit := (s.drop digits.length).toString
  guard (!unit.isEmpty)
  ControlSettings.kilobytes unit value 1

def update (key raw : String) (entries : List (String × String)) :=
  entries.filter (fun p => p.1.toLower != key.toLower) ++ [(key,raw)]

theorem lastValue (key raw : String) (entries : List (String × String)) :
    (update key raw entries).getLast? = some (key,raw) := by simp [update]

theorem unrelated (key raw k : String) (entries : List (String × String))
    (h : k.toLower ≠ key.toLower) :
    (update key raw entries).filter (fun p => p.1 == k) = entries.filter (fun p => p.1 == k) := by
  have different : key ≠ k := fun eq => h (by rw [eq])
  simp only [update,List.filter_append,List.filter_cons,List.filter_nil,List.filter_filter]
  simp [different]
  apply List.filter_congr
  intro x _
  by_cases same : x.1 = k <;> simp [same,h]

def analyze? (cmd : SystemConfig) : Option Result := do
  let .set [key] (some [.text raw]) := cmd | none
  guard (key.toLower == "work_mem" && TableNamespace.idOK key)
  let kB ← normalize? raw
  let someParam ← FileActions.parameters? cmd
  let [p] := someParam | none
  guard (p.name == key.toLower && p.fileAllowed && p.mayAlter && p.domain == .integer 64 2147483647)
  let normalized := SystemConfig.set [key] (some [.text (toString kB)])
  let s : State := ⟨true,someParam,[]⟩
  guard (wellFormed s)
  let outcome := transition s .idle normalized
  let common := [("parameter",toJson key),("original",toJson raw),("kilobytes",toJson kB),
    ("sessionChanged",toJson false)]
  match outcome,ControlSettings.workMem false kB with
  | .ok next,.ok display =>
    guard (next.entries == [(key,toString kB)])
    return ⟨FileActions.conditions,Json.mkObj (common ++ [("displayOnReload",toJson display),
      ("removeCaseInsensitive",toJson key),("append",toJson (update key raw []))]),none⟩
  | .error .value,.error "22023" =>
    return ⟨FileActions.conditions,Json.mkObj common,
      some ⟨"postgresql.22023","work_mem is outside its allowed range after unit conversion"⟩⟩
  | _,_ => none
end AutoConfig

namespace Module
open LanguageRoutineContract

private def c : Language := ⟨"c",13,false,true,2247,0⟩

def conditions := [
  "PostgreSQL 16.15 as the bootstrap superuser, with default search path and dynamic_library_path and a newly allocated empty temporary namespace. No client, psql or extension substitution is performed.",
  "The stock module directory and backend working directory contain no basename with a percent sign, including with the platform suffix. There is no preloaded match, interfering hook, or concurrent change."]

def environment? (d : RoutineDeclaration) : Option State := do
  guard (!d.replace && d.schema == some "pg_temp" && ConversionContract.nameOk d.name &&
    d.languages == ["c"] && d.sources.length == 1 && !d.hasInlineBody &&
    d.typeColumns.isEmpty && d.writtenTypes.isEmpty && d.defaults.isEmpty &&
    d.arguments.length ≤ 100 && d.arguments.all (fun a =>
      a.mode == .input && a.name.isNone && [TypeName.text,.int,.bool].contains a.type.name &&
      a.type.modifiers.isEmpty) && d.result == .voidFunction &&
    d.clauses.all fun
      | .language _ | .source _ | .property (.strict _) => true
      | _ => false)
  let some src := d.source | none
  guard (src.first.contains '%' && src.first.utf8ByteSize ≤ 63 &&
    src.first.toList.all (fun ch => ch.isAlphanum || ch == '%' || ch == '_') &&
    src.second.all ConversionContract.nameOk)
  let stock ← initialRoutineState [d.name]
  return {stock with
    schemas := "pg_temp" :: stock.schemas, createSchemas := ["pg_temp"], temporarySchema := some "pg_temp"
    languages := c :: stock.languages, closedLanguages := "c" :: stock.closedLanguages
    absentLibraries := [src.first]}

structure Refutation (d : RoutineDeclaration) where
  state : State
  bound : environment? d = some state
  diagnostic : SelectContract.Diagnostic
  rejected : LanguageRoutineContract.check (some state) d [] 1024 = .error (.invalid diagnostic)
  code : diagnostic.code = "postgresql.58P01"

theorem Refutation.excludes {d} (p : Refutation d) (ok) :
    LanguageRoutineContract.check (some p.state) d [] 1024 ≠ .ok ok := by
  rw [p.rejected]
  nofun

def reject? (d : RoutineDeclaration) : Option (Refutation d) := do
  match bound : environment? d with
  | none => none
  | some s =>
    match checked : LanguageRoutineContract.check (some s) d [] 1024 with
    | .error (.invalid issue) =>
      if code : issue.code = "postgresql.58P01" then
        return ⟨s,bound,issue,checked,code⟩
      none
    | _ => none

def analyze? (d : RoutineDeclaration) : Option Result := do
  let p ← reject? d
  let some src := d.source | none
  let (args,result,_) ← (signature p.state d).toOption
  let (symbol,file) ← (bodyStrings c d.name d.source).toOption
  guard (file == some src.first)
  return ⟨conditions,Json.mkObj [("stage","c-validator"),("validatorOid",toJson 2247),
    ("schema","pg_temp"),("name",toJson d.name),("symbol",toJson symbol),("file",toJson src.first),
    ("inputOids",toJson args),("resultOid",toJson result)],some p.diagnostic⟩
end Module

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  match reason,stmt with
  | "alter_system.catalog",.systemConfig cmd => AutoConfig.analyze? cmd
  | "language_routine.catalog",.routineDeclaration d => Module.analyze? d
  | _,_ => none

end SQLean.InitialCatalog.ResourceAnalysis
