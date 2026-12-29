import SQLean.InitialCatalog.ControlAddresses
import SQLean.AdvancedParser

namespace SQLean.Tests.ControlAddresses
open InitialCatalog.ControlAddresses

private def outcome (sql : String) (reason := "rename.catalog") (schema := "{\"tables\":[]}") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? schema reason stmt | return "outside"
  if let some d := c.issue then return d.code
  if c.unchanged then return "skipped"
  match c.proof with
  | .rename _ _ _ cat id fresh _ cert _ =>
    if cert.after.objects.any (fun row => row.catalog == cat && row.oid == id && row.name == fresh) then
      return cat ++ "." ++ toString id
    return "wrong successor"
  | _ => return "other"

private def rename := "ALTER FUNCTION pg_catalog.hashvarlena(internal) RENAME TO fresh"
#guard outcome rename == "pg_proc.456"
#guard outcome (rename.replace "hashvarlena" "varchar_support") == "pg_proc.3097"
#guard outcome (rename.replace "fresh" "length") == "outside"
#guard outcome (rename.replace "internal" "int") != "pg_proc.456"
#guard outcome "ALTER LANGUAGE plpgsql RENAME TO fresh" == "pg_language.13666"
#guard outcome "ALTER LANGUAGE plpgsql RENAME TO sql" == "outside"
#guard outcome "ALTER TABLE IF EXISTS app.t RENAME TO t" == "skipped"
#guard outcome "ALTER TABLE IF EXISTS other_db.app.t RENAME TO fresh" == "postgresql.0A000"
#guard outcome "ALTER TABLE IF EXISTS pg_catalog.pg_class RENAME TO fresh" == "outside"
#guard outcome "ALTER FUNCTION missing.fresh(missing) SET SCHEMA missing"
  "alter_object.state" == "postgresql.42704"
#guard outcome "ALTER EXTENSION plpgsql ADD OPERATOR FAMILY missing.fresh USING heap"
  "object_address.catalog" == "postgresql.55000"
#guard outcome "ALTER EXTENSION plpgsql SET SCHEMA missing" "schema_move.catalog" == "postgresql.3F000"
#guard outcome "ALTER EXTENSION plpgsql SET SCHEMA public" "schema_move.catalog" == "outside"
#guard outcome rename "schema_move.catalog" == "outside"
#guard outcome rename "rename.catalog" "{\"tables\":[],\"renameState\":{}}" == "outside"

end SQLean.Tests.ControlAddresses
