import SQLean.PLpgSQL.SchemaEntry
import SQLean.PLpgSQL.SignatureActions

namespace Tests.SchemaEntry
open SQLean SQLean.PLpgSQL SQLean.PLpgSQL.SchemaEntry

private def outcome (source : String) : Option String := do
  let ⟨_,c⟩ ← certify? source
  return c.issue.getD "00000"

-- The separate compact registration uses an ordinary actor. Check that
-- the same declaration and block survive both catalog projections.
private def paired (source code : String) : Bool := Id.run do
  let some ⟨r,c⟩ := certify? source | return false
  let some ⟨other,i,.accept ok⟩ := SignatureActions.check? "{\"tables\":[]}" source r | return false
  let row := ok.cert.registration.certificate.row
  let installed := c.registration.installed
  return c.issue.getD "00000" == code && other == r &&
    i.baseline.diagnostic.code == "postgresql.3F000" && i.layout.target == c.registration.schema &&
    i.layout.names.isEmpty && ok.cert.block == installed.block &&
    row.toIdentity == installed.registration.certificate.row.toIdentity &&
    row.result == installed.registration.certificate.row.result &&
    outcome (Advanced.renderPostgres (.routine r)) == some code

private def silent := "CREATE FUNCTION audit_log.finish() RETURNS trigger AS " ++
  "$$ BEGIN IF TG_OP = 'UPDATE' THEN NULL; ELSE NULL; END IF; END; $$ LANGUAGE plpgsql;"

#guard paired silent "2F005"
#guard (outcome (silent.replace "THEN NULL" "THEN RETURN NEW")).isNone
#guard (outcome (silent.replace "RETURNS trigger" "RETURNS event_trigger")).isNone
#guard ["sqlean_test","pg_test","pg_temp","public","information_schema"].all fun n =>
  (outcome (silent.replace "audit_log" n)).isNone

private def patchRow := "CREATE OR REPLACE FUNCTION \"Team Space\".annotate() RETURNS trigger AS " ++
  "$$ BEGIN NEW.note = NEW.note || 'λ'; RETURN NEW; END; $$ LANGUAGE plpgsql;"

#guard paired patchRow "00000"
#guard (outcome (patchRow.replace "NEW.note ||" "NEW.other ||")).isNone
#guard (outcome (patchRow.replace "RETURN NEW" "RETURN OLD")).isNone
#guard (outcome (patchRow.replace "note" "ctid")).isNone
#guard (outcome (patchRow.replace "LANGUAGE plpgsql" "LANGUAGE plpgsql STRICT")).isNone

-- λ uses two bytes. Exercise the varlena boundary without allocating a GB.
example : fitsText 1073741817 (some "λ") := by unfold fitsText; decide
example : ¬ fitsText 1073741818 (some "λ") := by unfold fitsText; decide
example : fitsText 1073741818 none := by trivial
example : ¬ fitsText 0 (some "\u0000") := by unfold fitsText; decide

private def conflict := "CREATE FUNCTION app_data.prepare_item(i int) RETURNS int AS " ++
  "$$ BEGIN CREATE EXTENSION seg VERSION '1.2'; RETURN i; END; $$ LANGUAGE plpgsql;"

#guard paired conflict "42710"
#guard outcome (conflict.replace "seg VERSION '1.2'" "hstore VERSION '1.8'") == some "42710"
#guard (outcome (conflict.replace "EXTENSION seg" "EXTENSION IF NOT EXISTS seg")).isNone
#guard (outcome (conflict.replace "seg" "\"bad--name\"")).isNone
#guard (outcome (conflict.replace "BEGIN CREATE" "BEGIN NULL; CREATE")).isNone
#guard (outcome (conflict.replace "i int" "i text")).isNone

private def keyword (write read : String) :=
  "CREATE FUNCTION team_test.log_ins() RETURNS trigger AS $$ BEGIN NEW." ++ write ++
    " = NEW." ++ read ++ " || 'x'; RETURN NEW; END; $$ LANGUAGE plpgsql;"
-- The relation descriptor and AST agree in both spellings. Only the
-- canonical body supplies a quoted occurrence of the reserved word.
private def bare (source : String) : Bool := Id.run do
  let some ⟨r,c⟩ := certify? source | return false
  let .unbound site := c.action | return false
  return c.issue == some "42703" && c.reason == "plpgsql_field_assignment" &&
    !fieldDatum c.registration.installed.registration.certificate.row.source site.field &&
    outcome (Advanced.renderPostgres (.routine r)) == some "00000"

#guard ["begin","by","declare","execute","foreach","if","loop","strict","while"].all
  (fun n => bare (keyword n n))
#guard bare (keyword "STRICT" "strict /* NEW.\"strict\" */")
#guard bare ((keyword "strict" "strict").replace "'x'" "'NEW.\"strict\"'")
#guard bare (keyword "strict" "strict -- NEW.\"strict\"\n")
#guard paired (keyword "\"strict\"" "\"strict\"") "00000"
#guard paired (keyword "strict" "\"strict\"") "00000"
#guard paired (keyword "\"strict\"" "strict") "00000"

end Tests.SchemaEntry
