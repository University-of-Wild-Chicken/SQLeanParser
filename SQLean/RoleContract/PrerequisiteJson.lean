import SQLean.RoleContract.Prerequisites
import Lean.Data.Json

namespace SQLean.RoleContract.Prerequisites
open Advanced
open Lean (Json toJson)

private def reference : SchemaRole → Json
  | .named n => Json.mkObj [("kind","named"),("name",toJson n)]
  | .currentRole => Json.mkObj [("kind","current-role")]
  | .currentUser => Json.mkObj [("kind","current-user")]
  | .sessionUser => Json.mkObj [("kind","session-user")]
  | .publicRole => Json.mkObj [("kind","public")]

private def question (field form label : String) (target : SchemaRole) : Json :=
  Json.mkObj [("field",toJson field),("type",toJson form),("predicate",toJson label),
    ("role",reference target)]

private def factJson : Fact → Json
  | .existsRole r => question "schemaState.roles" "string[]" "contains" r
  | .self r => question "schemaState.currentUser" "string" "is-current-user" r
  | .superuser r => question "roleCatalog.entries" "RoleContract.Entry[]" "superuser" r
  | .canDrop => question "roleCatalog.entries" "RoleContract.Entry[]" "superuser-or-createrole" .currentUser

private def required (field form : String) : Json :=
  Json.mkObj [("field",toJson field),("type",toJson form)]

private def inputs (need : Requirement) : List Json :=
  let base := [required "schemaState" "SchemaContract.Context",required "roleCatalog" "RoleContract.Catalog"]
  base ++ match need with
  | .attributes | .rename => [required "roleCatalog.entries" "RoleContract.Entry[]"]
  | .create => [required "roleCatalog.entries" "RoleContract.Entry[]",
      required "roleCatalog.selfGrant" "boolean[2]"]
  | .drop | .membership => [required "roleCatalog.memberships" "RoleContract.MembershipGraph"]
  | .settings => [required "roleCatalog.settings" "RoleContract.Settings"]

private def phase : Requirement → String
  | .attributes => "attributes"
  | .membership => "membership"
  | .settings => "settings"
  | .drop => "drop"
  | .create => "create"
  | .rename => "rename"

private def tree : Plan → Json
  | .unchanged => Json.mkObj [("result","unchanged")]
  | .reject code => Json.mkObj [("result","reject"),("sqlstate",toJson code)]
  | .remaining need => Json.mkObj [("result","role-check"),("operation",toJson (phase need)),
      ("inputs",toJson (inputs need))]
  | .branch f a b => Json.mkObj [("test",factJson f),("whenTrue",tree a),("whenFalse",tree b)]

private def needs : Plan → List Json
  | .unchanged | .reject _ => []
  | .remaining need => inputs need
  | .branch f a b => factJson f :: (needs a ++ needs b)

def detail : String → String
  | "42704" => "A referenced role does not exist"
  | "0LP01" => "Column lists are not permitted in role membership commands"
  | "22023" => "Invalid role command parameter"
  | "42601" => "Conflicting or redundant role attributes"
  | "42939" => "PostgreSQL reserves role names beginning with pg_"
  | "25006" => "ALTER ROLE cannot execute in a read-only transaction"
  | "42501" => "Insufficient privilege for the requested role change"
  | _ => "A role prerequisite failed"

def conditions := [
  "When supplied, schemaState lists every role and identifies the current and session users. Role entries describe effective PostgreSQL 16 attributes.",
  "Commands are standalone. Catalog hooks, concurrent changes and physical row updates are outside the projected role state."]

def Contract.report (c : Contract i cmd) : Json :=
  Json.mkObj [("kind","role-resolution"),("stage","role-catalog"),
    ("conditions",toJson conditions),("obligations",toJson (needs c.residual).eraseDups),
    ("resolution",tree c.residual)]

end SQLean.RoleContract.Prerequisites
