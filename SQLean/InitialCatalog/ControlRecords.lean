import SQLean.InitialCatalog.StandaloneUtility
import SQLean.RecordContract

/-!
Resolve a deferred row predicate under the initial operator and type
inventory. Recover the typed operands with RecordContract. The generated
report must agree with its first failure or its whole Boolean descriptor,
including the alias, nullability and absence of collation.
-/
namespace SQLean.InitialCatalog.ControlRecords
open Advanced
open Lean (Json toJson)

inductive Predicate where
  | membership
  | bounds
  | distinct
  deriving BEq

def Predicate.reason : Predicate → String
  | .membership | .bounds => "record_comparison"
  | .distinct => "distinct_composite"

def Predicate.label : Predicate → String
  | .membership => "membership"
  | .bounds => "bounds"
  | .distinct => "distinct"

private def predicate (stmt : Advanced.Statement) : Option Predicate := do
  let .query q := stmt | none
  let .select s := q.body | none
  let [.expression e _] := s.items | none
  match e with
  | .inList .. | .unary .not (.inList ..) => return .membership
  | .between .. => return .bounds
  | .distinctFrom .. => return .distinct
  | _ => none

/-- A typed record NULL calls for ordinary record equality. Identity
casts on row constructors can instead retain the per-field comparison. -/
private def derive (k : Predicate) (stmt : Advanced.Statement) :
    Option {r // RecordContract.StatementValid stmt r} :=
  let primary := if k == .distinct then RecordContract.statement? stmt else none
  primary <|> RecordContract.closedStatement? stmt

private def comparable (k : Predicate) : RecordContract.Result → Bool
  | .projected [col] => col.type.base == .bool && col.collation.isNone &&
      (k != .distinct || !col.type.nullable)
  | .rejected _ => true
  | _ => false

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  kind : Predicate
  shape : predicate stmt = some kind
  pending : kind.reason = reason
  result : RecordContract.Result
  proof : RecordContract.StatementValid stmt result
  selected : (derive kind stmt).map Subtype.val = some result
  comparison : comparable kind result = true

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema reason stmt) := do
  guard (reason == "record_comparison" || reason == "distinct_composite")
  if compact : StandaloneUtility.accepts schema then
    match shape : predicate stmt with
    | none => none
    | some k =>
      if pending : k.reason = reason then
        match selected : derive k stmt with
        | none => none
        | some ⟨r,proof⟩ =>
          if output : comparable k r then
            return ⟨compact,k,shape,pending,r,proof,by simp [selected],output⟩
          none
      else none
  else none

variable {schema reason : String} {stmt : Advanced.Statement}

theorem Certificate.unique {s r} (a : Certificate schema reason stmt)
    (b : Certificate s r stmt) : reason = r ∧ a.result = b.result := by
  have same := Option.some.inj (a.shape.symm.trans b.shape)
  exact ⟨a.pending.symm.trans (same ▸ b.pending),Option.some.inj
    (a.selected.symm.trans (by rw [same]; exact b.selected))⟩

def Certificate.matchesReport (c : Certificate schema reason stmt) (doc : Json) : Bool := Id.run do
  let .ok status := doc.getObjValAs? String "status" | return false
  let .ok tier := doc.getObjValAs? String "assurance" | return false
  let .ok conditions := doc.getObjVal? "externalConditions" >>= Json.getArr? | return false
  unless !conditions.isEmpty && ["declarative","executable"].contains tier &&
    (doc.getObjValAs? String "profile").toOption == some RecordContract.profileName do return false
  match c.result with
  | .rejected code =>
    return status == (if tier == "executable" then "rejected" else "invalid") &&
      (doc.getObjVal? "diagnostic" >>= (·.getObjValAs? String "code")).toOption == some ("postgresql." ++ code) &&
      (doc.getObjVal? "outputColumns").toOption.isNone
  | .projected [col] =>
    let column := Json.mkObj [("name",toJson col.name),("type",toJson "bool"),("nullable",toJson col.type.nullable)]
    return status == (if tier == "executable" then "checked" else "valid") &&
      (doc.getObjValAs? Bool "catalogUnchanged").toOption == some true &&
      (doc.getObjVal? "outputColumns").toOption == some (.arr #[column]) &&
      (doc.getObjVal? "outputCollations").toOption == some (.arr #[.null]) &&
      (doc.getObjVal? "diagnostic").toOption.isNone
  | _ => return false

def Certificate.json (c : Certificate schema reason stmt) : Json :=
  let code : Option String := match c.result with
    | .rejected state => some state
    | _ => none
  Json.mkObj [("rule",toJson c.kind.label),("sqlstate",toJson code)]

end SQLean.InitialCatalog.ControlRecords
