import SQLean.SearchDefinitionContract.Checker
import SQLean.PostgresScript.AstJson

namespace SQLean.SearchDefinitionContract.Prerequisites
open Advanced
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

def blocked (k : SearchDefinitionKind) (key : Name) :=
  match k with
  | .parser | .template => (methodSignature k key).isNone
  | .dictionary => key != "template"
  | .configuration => key != "parser" && key != "copy"

theorem noContent {k key} (bad : blocked k key = true) (s : State) (name : List Name)
    (o : Option DefinitionValue) (row : Row) :
    content s ⟨k,name,[⟨key,o⟩]⟩ row =
      .error (.sql (if k == .dictionary then "42P17" else "42601")) := by
  cases k <;> simp [blocked] at bad
  all_goals simp [content,methods,method,bad] <;> rfl

theorem noRegistration {k key} (bad : blocked k key = true) (name : List Name)
    (o : Option DefinitionValue) (state : Option State) :
    ¬ Nonempty (Certificate state ⟨k,name,[⟨key,o⟩]⟩) := by
  rintro ⟨cert⟩
  have step := cert.step
  cases ns : CollationDefinitionContract.creation cert.before.names name <;>
    cases su : cert.before.names.superuser <;>
    cases flag : [.parser,.template].contains k <;>
    simp [apply,ns,flag,su,need,BaseTypeContract.need,noContent bad] at step <;> contradiction

structure Exclusion (cmd : SearchDefinition) where
  code : String
  message : String
  impossible : ∀ state, ¬ Nonempty (Certificate state cmd)

/-- A single unsupported key can be ruled out before choosing a
namespace. Keep the catalog-dependent first diagnostic separate. -/
def exclude? : (cmd : SearchDefinition) → Option (Exclusion cmd)
  | ⟨k,path,[⟨key,value⟩]⟩ => do
    guard (BaseTypeContract.exact key && key == key.toLower)
    if h : blocked k key then
      if k == .dictionary then
        some ⟨"create_text_search.template","A dictionary requires a template",noRegistration h path value⟩
      else
        some ⟨"create_text_search.option","The option is unavailable for this text search object",
          noRegistration h path value⟩
    else none
  | _ => none

def conditions := [
  "Parser and template creation require superuser status. Namespace existence and CREATE privileges are checked before the definition. These conditions can change the first SQLSTATE.",
  "The supplied text search objects, function signatures, dictionary files and initialization methods are complete for the referenced names. Concurrent DDL, extension scripts and event triggers are external."]

def report (cmd : SearchDefinition) : Json :=
  let needs := match cmd.kind with
    | .parser => ["superuser","parser-methods"]
    | .template => ["superuser","template-methods"]
    | .dictionary => ["dictionary-template","template-options","initialization"]
    | .configuration => ["parser-or-copy","configuration-mappings"]
  Json.mkObj [("kind","search-definition-prerequisites"),("command",toJson cmd),
    ("conditions",toJson conditions),("obstruction",toJson ((exclude? cmd).map (·.code))),
    ("obligations",toJson (["searchDefinitionState","creation-namespace","target-identity"] ++ needs))]

end SQLean.SearchDefinitionContract.Prerequisites
