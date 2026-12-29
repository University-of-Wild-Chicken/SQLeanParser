import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.ParameterNames
import SQLean.SessionGucContract.Spec
import SQLean.GucContract.Checker
import Lean.Data.Json

namespace SQLean.SessionGucContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Value
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for Role
deriving instance FromJson, ToJson for LocaleFact
deriving instance FromJson, ToJson for HookCatalog
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "sessionSettings" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected session settings fields"
  for e in s.entries do
    if e.vartype == "extension-string" then
      unless InitialCatalog.ParameterNames.registered? e.name == some false || GucContract.customName e.name do
        throw "A hook-free extension string needs a custom or non-stock name"
  return some s

/-- Recognize a first scalar-input failure only for the ordinary PostgreSQL
user string setting. The supplied profile does not imply that a missing
setting uses this hook. Reuse the stock encoding and interval decoders. -/
def inputError? (s : State) (cmd : GucCommand) : Option String := do
  let (n,code) ← match cmd with
    | .special _ (.names (some v)) => do
      guard (TableNamespace.idOK v && v.toList.all (fun c => c.toNat < 128) && (PostgresEncoding.resolve v).isNone)
      pure ("client_encoding","22023")
    | .special _ (.timeZone (.interval v leading fields none)) => do
      let overflow ← InitialCatalog.EarlyUtility.intervalOverflow? v leading fields
      pure ("timezone", if overflow then "22015" else "22007")
    | _ => none
  let e ← s.entries.find? (fun e => e.name.toLower == n)
  guard (e.context == "user" && e.vartype == "string" && !e.listQuote && !e.listInput)
  return code

structure InputFailure (s : State) (cmd : GucCommand) (code : String) : Prop where
  input : legal s = true
  prior : transition s cmd .supplied = .error .outside
  scalar : inputError? s cmd = some code

theorem InputFailure.excludes (bad : InputFailure s cmd code) (c : Certificate s cmd) : False := by
  have h := bad.prior
  rw [c.step] at h
  contradiction

theorem InputFailure.unique (a : InputFailure s cmd code) (b : InputFailure s cmd other) : code = other :=
  Option.some.inj (a.scalar.symm.trans b.scalar)

private def InputFailure.diagnostic (_ : InputFailure s cmd code) : Failure :=
  invalid ("postgresql." ++ code) "PostgreSQL session setting input failed"

def check (s : State) (cmd : GucCommand) (fuel : Nat := 1024) (site : Site := .supplied) :
    Except Failure (Certificate s cmd site) := do
  if fuel == 0 then throw exhausted
  if wf : legal s = true then
    match h : transition s cmd site with
    | .ok result =>
      if hw : legal result.state = true then return ⟨result,wf,h,hw⟩
      else throw (unsupported "guc.successor" "Missing or inconsistent session state after SET")
    | .error .outside =>
      if hs : site = .supplied then
        match hinput : inputError? s cmd with
        | none => pure ()
        | some code =>
          let bad : InputFailure s cmd code := ⟨wf,hs ▸ h,hinput⟩
          throw bad.diagnostic
      throw (unsupported "guc.scope" "This command requires additional setting metadata or a PostgreSQL check hook")
    | .error (.sql code) => throw (invalid ("postgresql." ++ code) "PostgreSQL session setting precondition failed")
  else throw (invalid "guc.catalog" "Inconsistent session settings or role registry")

def Certificate.descriptor (c : Certificate s cmd site) : List SelectContract.OutputColumn :=
  c.output.columns.map fun (n,nullable) => ⟨n,⟨.text,nullable⟩,some .databaseDefault⟩

end SQLean.SessionGucContract
