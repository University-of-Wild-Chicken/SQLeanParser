import SQLean.InitialCatalog.Creation
import SQLean.LanguageRoutineContract.Json
import SQLean.IndexContract.Lookup

/-! External-language registration, conditional on a projected set of
type, language, and link facts. Never execute an external routine. -/
namespace SQLean.LanguageRoutineContract.ExternalActions
open Advanced InitialCatalog
open Lean (Json toJson)

def conditions := [
  "Registration in public by the bootstrap superuser on PostgreSQL 16.15 with the stock type and routine inventory, no earlier user objects and check_function_bodies enabled. The declaration is a fresh insertion.",
  "Only stock languages are installed. Internal symbols and loader observations refer to the pinned server package. The result covers pg_proc registration and any required shell return type. Invocation, ABI compatibility and effects of library initialization are outside the contract."]

inductive Outcome (s : State) (d : RoutineDeclaration) where
  | installed (registration : Registered (some s) d)
      (checked : check (some s) d [] 1024 = .ok registration)
  | refused (issue : SelectContract.Diagnostic)
      (checked : check (some s) d [] 1024 = .error (.invalid issue))

structure Checked (source : String) (d : RoutineDeclaration) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  state : State
  bound : externalCreation? d = some state
  outcome : Outcome state d

theorem unique_registration (ok : check (some s) d [] 1024 = .ok a)
    (other : check (some s) d [] 1024 = .ok b) : a = b :=
  Except.ok.inj (ok.symm.trans other)

theorem refusal_excludes (bad : check (some s) d [] 1024 = .error (.invalid issue))
    (ok : check (some s) d [] 1024 = .ok reg) : False := by
  rw [bad] at ok
  contradiction

/-- The link recorded by a successful check is the declaration's source
under the selected language, including PostgreSQL's default symbol name. -/
theorem registered_source (r : Registered (some s) d) :
    bodyStrings r.certificate.lang d.name d.source =
      .ok (r.certificate.row.source,r.certificate.row.binary) :=
  r.certificate.strings

def check? (source : String) (d : RoutineDeclaration) : Option (Checked source d) := do
  guard (d.languages.all (["c","internal","plperl","plperlu","plpython3u","plsample"].contains ·))
  if h : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match bound : externalCreation? d with
      | none => none
      | some s =>
        -- Array shell creation differs between source revisions and the
        -- pinned binary. Keep its existing release-specific report separate.
        if (shellResult? s d).isSome then
          match d.result with
          | .scalar t | .setOf t => guard (!t.name.isArray)
          | _ => none
        match ok : check (some s) d [] 1024 with
        | .ok r => return ⟨h,empty,s,bound,.installed r ok⟩
        | .error (.invalid issue) => return ⟨h,empty,s,bound,.refused issue ok⟩
        | _ => none
    | _ => none
  else none

def Checked.issue (c : Checked source d) : Option SelectContract.Diagnostic :=
  match c.outcome with | .installed .. => none | .refused diag _ => some diag

def Checked.json (c : Checked source d) : Json :=
  let row := match c.outcome with
    | .refused .. => Json.null
    | .installed r _ =>
      let output := r.certificate.row.reportJson
      match shellResult? c.state d with
      | none => output
      | some shell => output.setObjVal! "result" (Json.mkObj [
          ("schema","public"),("name",toJson shell),("defined",false),("allocation","fresh-shell")])
  Json.mkObj [("kind",toJson "external-registration"),("language",toJson (effectiveLanguage d)),
    ("routine",toJson d.name),("checkFunctionBodies",toJson c.state.checkFunctionBodies),
    ("languageOid",toJson ((findLanguage c.state ((effectiveLanguage d).getD "")).toOption.map (·.oid))),
    ("libraries",toJson c.state.libraries),("internalSymbols",toJson c.state.internalSymbols),
    ("registration",row)]

end SQLean.LanguageRoutineContract.ExternalActions
