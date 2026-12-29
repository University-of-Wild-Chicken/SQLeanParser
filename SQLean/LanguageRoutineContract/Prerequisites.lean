import SQLean.LanguageRoutineContract.Checker
import SQLean.PostgresScript.AstJson

namespace SQLean.LanguageRoutineContract.Prerequisites
open Advanced
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

abbrev Request := RoutineDeclaration ⊕ List DoOption

def requested : Request → Bool
  | .inl r => !r.hasInlineBody && r.source.isNone
  | .inr _ => true

def Impossible : Request → Prop
  | .inl r => ∀ s sqlBody, ¬ Nonempty (Registered s r sqlBody)
  | .inr opts => ∀ s p c caller, ¬ Nonempty (Anonymous s opts (TypedBlock p c caller))

structure Exclusion (cmd : Request) where
  code : String
  message : String
  scope : String
  impossible : Impossible cmd

theorem noSource {r : RoutineDeclaration} (absent : r.source = none) :
    Impossible (.inl r) := by
  rintro s predicate ⟨cert⟩
  have source := cert.certificate.strings
  simp [absent,bodyStrings] at source

theorem noTypedBlock {opts text error} (single : doBodies opts = [text])
    (failed : Advanced.parsePLBlock text = .error error) :
    Impossible (.inr opts) := by
  rintro s p c caller ⟨cert⟩
  have same := cert.single.symm.trans single
  injection same with eq
  obtain ⟨b,parsed,_⟩ := cert.typedBody
  rw [eq,failed] at parsed
  contradiction

/-- A non-PL/pgSQL extension can implement its own inline syntax.
Only an implicit or explicit PL/pgSQL dispatch uses the missing-block
exclusion. An alias still needs an actual handler identity. -/
def exclude? : (cmd : Request) → Option (Exclusion cmd)
  | .inl r => do
    guard (!r.hasInlineBody)
    if h : r.source = none then
      some ⟨"language_routine.body","A function or procedure requires a body",
        "all-language-registrations",noSource h⟩
    else none
  | .inr opts => do
    guard (doLanguages opts == [] || doLanguages opts == ["plpgsql"])
    match h : doBodies opts with
    | [text] =>
      guard (missingPLBlock text)
      match parsed : Advanced.parsePLBlock text with
      | .error _ => some ⟨"language_routine.block","PL/pgSQL requires a block",
          "builtin-plpgsql-inline",noTypedBlock h parsed⟩
      | .ok _ => none
    | _ => none

def conditions := [
  "The catalog closes the requested routine and language names, creation privileges and handler identities. Namespace, declaration option and role checks can fail before body validation.",
  "The PL/pgSQL inline exclusion assumes PostgreSQL's built-in implementation. Other installed languages may have their own syntax and require an independent handler contract."]

def report (cmd : Request) : Json :=
  let (fields,needs) : List (String × Json) × List String := match cmd with
    | .inl r =>
      ([("operation","register"),("definition",toJson r),("effectiveLanguage",toJson (effectiveLanguage r)),
        ("hasSource",toJson r.source.isSome),("inlineBody",toJson r.hasInlineBody)],
       ["creation-schema","declaration-options","language-usage","result-type","body-source","validator"])
    | .inr opts =>
      ([("operation","do"),("options",toJson opts),("effectiveLanguage",toJson ((doLanguages opts).head?.getD "plpgsql"))],
       ["language-usage","installed-inline-handler","language-specific-body"])
  Json.mkObj ([("kind",toJson "language-routine-prerequisites"),("conditions",toJson conditions),
    ("obligations",toJson ("languageRoutineState" :: needs)),
    ("obstruction",toJson ((exclude? cmd).map (·.code)))] ++ fields)

end SQLean.LanguageRoutineContract.Prerequisites
