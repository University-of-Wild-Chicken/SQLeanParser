import Lean.Data.Json
import SQLean.SecurityLabelContract.Spec
import SQLean.SelectContract.ExpressionChecker
namespace SQLean.SecurityLabelContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Address
deriving instance FromJson, ToJson for Object
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "securityLabelState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected security label state fields"
  return some s

private def failure : Error → Failure
  | .sql "42601" => invalid "postgresql.42601" "Invalid column reference or type modifier"
  | .sql code => invalid ("postgresql." ++ code) "Invalid object identifier"
  | .provider => invalid "postgresql.22023" "Label provider is missing or ambiguous"
  | .kind => invalid "postgresql.42809" "Security labels cannot be applied to this kind of object"
  | .privilege => invalid "postgresql.42501" "Insufficient privilege to assign this label"
  | .invalidName => invalid "postgresql.42602" "Invalid provider label"
  | .outside => unsupported "security_label.scope" "Additional catalog or provider-specific labeling rules are required"

def catalogConditions := [
  "PostgreSQL 16.15 with normal type and object lookup.",
  "Provider selection precedes target lookup. The target exclusion does not fix the first SQLSTATE."]

def Obstruction.tag : Obstruction → String
  | .objectKind => "object-kind"
  | .columnPath => "column-path"
  | .arrayDomain => "array-domain"
  | .oid _ => "oid-input"

private def targetCatalog : LabelTarget → String
  | .named k _ => catalogOf k
  | .largeObject .. | .writtenLargeObject .. => "pg_largeobject"
  | .writtenRoutine .. | .routine .. => "pg_proc"
  | .writtenType .. | .typeName .. => "pg_type"

def requirements (cmd : SecurityLabel) : Json :=
  let reason := obstruction cmd.target
  Json.mkObj [
    ("kind",toJson "security-label-prerequisites"), ("stage",toJson "catalog-check"),
    ("resolution",toJson (if reason.isSome then "catalog-independent-refutation" else "provider-lookup")),
    ("status",toJson (if reason.isSome then "invalid" else "unsupported")),
    ("catalog",toJson (targetCatalog cmd.target)), ("provider",toJson cmd.provider),
    ("selection",toJson (if cmd.provider.isSome then "named" else "sole-provider")),
    ("label",toJson cmd.label), ("obstruction",toJson (reason.map Obstruction.tag)),
    ("conditions",toJson catalogConditions),
    ("obligations",Json.arr #[Json.mkObj [("field",toJson "securityLabelState"),
      ("type",toJson "SecurityLabelContract.State")]])]

inductive CatalogDecision (cmd : SecurityLabel) where
  | blocked (reason : Obstruction) (proof : ∀ state, ¬ Nonempty (Certificate state cmd))
  | pending (openCase : obstruction cmd.target = none)

def catalogDecision (cmd : SecurityLabel) : CatalogDecision cmd :=
  match h : obstruction cmd.target with
  | some reason => .blocked reason (no_certificate_of_obstruction h)
  | none => .pending h

def check (state : Option State) (cmd : SecurityLabel) (fuel : Nat)
    (explicitSnapshot : Bool := true) : Except Failure (Certificate state cmd) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none =>
    if !explicitSnapshot then throw (unsupported "security_label.catalog" "Supply the loaded providers and object addresses")
    match catalogDecision cmd with
    | .blocked reason _ =>
      throw (invalid "security_label.target" ("Invalid SECURITY LABEL target (" ++ reason.tag ++ ")"))
    | .pending _ => throw (unsupported "security_label.catalog" "Supply the loaded providers and object addresses")
  | some s =>
    if wf : legal s = true then
      match h : applyLabel s cmd with
      | .error e => throw (failure e)
      | .ok (a,rows) =>
        if out : legal {s with labels := rows} = true then return ⟨s,a,rows,hs,wf,h,out⟩
        else throw (invalid "security_label.catalog" "Inconsistent resulting labels")
    else throw (invalid "security_label.catalog" "Inconsistent object or provider inventory")
end SQLean.SecurityLabelContract
