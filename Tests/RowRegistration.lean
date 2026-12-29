import SQLean.PLpgSQL.RowRegistration

namespace SQLean.Tests.RowRegistration
open PLpgSQL.RowRegistration
open Lean (Json toJson)

private def certified (schema sql : String) : String := Id.run do
  let .ok (.routine r) := Advanced.parse sql | return "parse"
  let some report := check? schema sql r | return "outside"
  let .ok desc := report.json.getObjVal? "descriptor" | return "descriptor"
  let .ok kind := desc.getObjValAs? String "kind" | return "kind"
  let .ok name := desc.getObjValAs? String "name" | return "name"
  return kind ++ "/" ++ name

private def scan := "CREATE FUNCTION other_conflict() RETURNS SETOF other_result LANGUAGE plpgsql AS $$DECLARE item record; left_key bigint := 7; BEGIN FOR item IN SELECT left_key,right_key FROM other_result LOOP RETURN NEXT item; END LOOP; END;$$"
private def quotient := "create function rate(s measurement) returns int4 as $$\nbegin if s is null then return null; else return s.distance / s.duration;\nend if; end$$ language plpgsql"
private def pair := "CREATE FUNCTION other_pair() RETURNS pair_result LANGUAGE plpgsql AS $$BEGIN RETURN (9, 'λ'::varchar); END;$$"

private def sourceTable := r#"{"tables":[{"name":"other_result","schema":"public","exposeUnqualified":true,"columns":[{"name":"left_key","type":"bigint"},{"name":"right_key","type":"bigint"}]}],"routineInvocationArguments":[]}"#
private def positive := r#"{"tables":[],"routineInvocationArguments":[[12,3]],"plpgsqlCompositeTypes":[{"name":"measurement","schema":"public","exposeUnqualified":true,"columns":[{"name":"distance","type":"integer"},{"name":"duration","type":"integer"}]}]}"#
private def zero := r#"{"tables":[],"routineInvocationArguments":[[12,0]],"plpgsqlCompositeTypes":[{"name":"measurement","schema":"public","exposeUnqualified":true,"columns":[{"name":"distance","type":"integer"},{"name":"duration","type":"integer"}]}]}"#
private def returned := r#"{"tables":[],"routineInvocationArguments":[],"plpgsqlCompositeTypes":[{"name":"pair_result","schema":"public","exposeUnqualified":true,"columns":[{"name":"x","type":"integer"},{"name":"y","type":"varchar"}]}]}"#

#guard certified sourceTable scan == "table/other_result"
#guard certified positive quotient == "composite/measurement"
#guard certified zero quotient == "composite/measurement"
#guard certified returned pair == "composite/pair_result"
#guard certified (returned.replace "pair_result" "different") pair == "outside"
#guard certified (positive.replace "measurement" "missing") quotient == "outside"
#guard certified (positive.replace "[12,3]" "[12]") quotient == "outside"
#guard certified (positive.replace "[12,3]" "[false,3]") quotient == "outside"
#guard certified (returned.replace "public" "private") pair == "outside"
#guard certified (returned.replace "true" "false") pair == "outside"
#guard certified (returned.replace "varchar" "unknown_type") pair == "outside"
#guard certified (sourceTable.replace "right_key" "left_key") scan == "outside"
#guard certified (sourceTable.replace "left_key" "ctid") scan == "outside"
#guard certified (sourceTable.replace "other_result" "pg_class") scan == "outside"
#guard certified (positive.replace "true" "true,\"extra\":true") quotient == "outside"
#guard certified (returned.replace "integer" "integer\",\"nullable\":true,\"extra\":\"x") pair == "outside"
#guard certified (positive.replace "12,3" "13,0") quotient == "composite/measurement"
#guard certified (returned.replace "pair_result" "custom_pair") (pair.replace "pair_result" "custom_pair") == "composite/custom_pair"

end SQLean.Tests.RowRegistration
