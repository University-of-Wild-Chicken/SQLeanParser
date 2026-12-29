import SQLean.InitialCatalog.Access
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.StandaloneUtility

/-! Address resolution in the stock inventory. A type or cast comment can
be an insertion, replacement, deletion or no-op on one pg_description key.
Without a provider, SECURITY LABEL fails before resolving its target. -/
namespace SQLean.InitialCatalog.AddressLookup
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .catalogObject _ | .objectOwner _ | .securityLabel _ => true
  | _ => false

/-- The failure does not require any assumptions about the target object,
existing labels or the caller's privileges. -/
theorem no_provider (s : SecurityLabelContract.State) (cmd : SecurityLabel)
    (empty : s.providers = []) :
    SecurityLabelContract.applyLabel s cmd = .error .provider := by
  have miss : SecurityLabelContract.provider s cmd.provider = .error .provider := by
    unfold SecurityLabelContract.provider
    rw [empty]
    cases cmd.provider <;> rfl
  unfold SecurityLabelContract.applyLabel
  rw [miss]
  rfl

/-- Once the bootstrap extension and its owner are known, membership
uses the same target address as COMMENT. No description is changed.
The extension owns no stock base type or array. PostgreSQL records one
direct dependency on the requested type even for an array companion. -/
def membership (stmt : Advanced.Statement) : Option (Except String SecurityLabelContract.Address) := do
  let .catalogObject (cmd@(.extensionMember "plpgsql" add target)) := stmt | none
  guard ((CatalogObjectContract.actionError cmd).isNone)
  let probe := Advanced.Statement.catalogObject (.comment target none)
  if let some (.error code) := Objects.evaluate probe then return .error code
  if let some (.error code) := Descriptions.evaluate probe then return .error code
  if let some (.addMember _ addr) := Objects.change stmt then return .ok addr
  let .typeName false (.named ref) := target | none
  let base ← Objects.endpoint (.named {ref with setOf := false, arrayKeyword := false, bounds := []})
  let some (.ok change) := Descriptions.evaluate probe | none
  guard (change.address.oid == base.oid || base.arrayOid == some change.address.oid)
  return if add then .ok change.address else .error "55000"

inductive Result (stmt : Advanced.Statement) where
  | member (outcome : Definitions.Decision (membership stmt))
  | description (outcome : Definitions.Decision (Descriptions.evaluate stmt))
  | lookup (code : String) (failure : Objects.evaluate stmt = some (.error code))
  | ownership (code : String) (failure : Access.evaluate stmt = .error (.sql code))
  | provider (cmd : SecurityLabel) (shape : stmt = .securityLabel cmd)
      (failure : ∀ s : SecurityLabelContract.State, s.providers = [] →
        SecurityLabelContract.applyLabel s cmd = .error .provider)

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  result : Result stmt

private def resolve (reason : String) (stmt : Advanced.Statement) : Option (Result stmt) := do
  match h : stmt with
  | .securityLabel cmd =>
    guard (reason == "security_label.catalog")
    return .provider cmd h (fun s e => no_provider s cmd e)
  | .objectOwner _ =>
    guard (reason == "object_owner.catalog")
    if let some (.reject code proof) := Access.decide? stmt then
      return .ownership code proof
  | .catalogObject _ =>
    guard (reason == "object_address.catalog")
    if let some c := Definitions.decide? (membership stmt) then
      return .member c
    if let some c := Definitions.decide? (Descriptions.evaluate stmt) then
      return .description c
  | _ => none
  let .reject code proof ← Definitions.decide? (Objects.evaluate stmt) | none
  return .lookup code proof

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  if h : StandaloneUtility.accepts schema then return ⟨h,← resolve reason stmt⟩
  none

def Certificate.issue (c : Certificate schema stmt) : Option String :=
  match c.result with
  | .member (.accept ..) | .description (.accept ..) => none
  | .member (.reject code _) => some code
  | .description (.reject code _) | .lookup code _ | .ownership code _ => some code
  | .provider .. => some "22023"

def Certificate.unchanged (c : Certificate schema stmt) : Bool :=
  match c.result with
  | .description (.accept change _) => change.before == change.after
  | _ => false

def Certificate.conditions (c : Certificate schema stmt) : List String :=
  match c.result with
  | .member _ => Objects.conditionsFor stmt ++ [
      "The bootstrap owner owns extension plpgsql (OID 13662). Only its initial language and three support functions belong to it. The selected stock base types, arrays and abs overloads have no ACL or initial-privilege rows."]
  | .description _ => Descriptions.conditionsFor stmt
  | .lookup .. => Objects.conditionsFor stmt
  | .ownership .. => Access.conditionsFor stmt
  | .provider .. => ["PostgreSQL 16.15 with no security label providers loaded in this backend. Provider selection precedes target lookup."]

def Certificate.json (c : Certificate schema stmt) : Json :=
  let fields := match c.result with
    | .member (.accept a _) => [("kind",toJson "membership"),("catalog",toJson a.catalog),
        ("oid",toJson a.oid),("subId",toJson a.subId),("extensionOid",toJson 13662)]
    | .member (.reject ..) => [("kind",toJson "membership")]
    | .description (.accept d _) => [("kind",toJson "description"),
        ("catalog",toJson d.address.catalog),("oid",toJson d.address.oid),
        ("subId",toJson d.address.subId),("before",toJson d.before),("after",toJson d.after)]
    | .description (.reject ..) => [("kind",toJson "description")]
    | .lookup .. => [("kind",toJson "object")]
    | .ownership .. => [("kind",toJson "ownership")]
    | .provider cmd .. => [("kind",toJson "provider"),("requested",toJson cmd.provider),
        ("loaded",Json.arr #[])]
  Json.mkObj (("sqlstate",toJson c.issue) :: fields)

end SQLean.InitialCatalog.AddressLookup
