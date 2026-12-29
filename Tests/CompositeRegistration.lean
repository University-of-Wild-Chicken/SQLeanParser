import SQLean.PLpgSQL.CompositeRegistration

namespace SQLean.Tests.CompositeRegistration
open PLpgSQL.CompositeRegistration

private def division := "CREATE FUNCTION speed(s measures) RETURNS int4 AS $$BEGIN IF s IS NULL THEN RETURN NULL; ELSE RETURN s.total / s.count; END IF; END$$ LANGUAGE plpgsql"
private def narrowing := division.replace "s.total / s.count" "s.total"
private def transition := "CREATE OR REPLACE FUNCTION plus_one(s measures, n int) RETURNS measures AS $$DECLARE fresh measures; BEGIN RAISE NOTICE 'adding %', n; IF s IS NULL THEN IF n IS NOT NULL THEN fresh.total := n; fresh.count := 1; RETURN fresh; END IF; RETURN NULL; ELSIF n IS NOT NULL THEN s.total := s.total+n; s.count := s.count+1; RETURN s; END IF; RETURN NULL; END$$ LANGUAGE plpgsql"
private def compare := "CREATE FUNCTION positive(measures) RETURNS bool AS $$BEGIN RAISE NOTICE 'input = %', row_to_json($1); RETURN $1.total > 0; END$$ LANGUAGE plpgsql IMMUTABLE"

private def input := r#"{"tables":[],"plpgsqlCompositeTypes":[{"schema":"public","name":"measures","exposeUnqualified":true,"columns":[{"name":"count","type":"integer"},{"name":"total","type":"smallint"}]}],"routineInvocationArguments":[[0,7]],"routineInvocationNulls":[false]}"#
private def table := input.replace r#""tables":[],"plpgsqlCompositeTypes""# "\"tables\""
private def extended := input.replace r#""columns":["# r#""columns":[{"name":"note","type":"text"},{"name":"flag","type":"boolean"},"#
private def many := (extended.replace "[[0,7]]" "[[\"test\",true,0,32767],1]").replace "[false]" "[false,false]"

private def result (env sql : String) : String := Id.run do
  let .ok (.routine r) := Advanced.parse sql | return "parse"
  let some c := check? env sql r | return "outside"
  let .ok op := c.json.getObjValAs? String "operation" | return "malformed"
  return op

#guard result input division == "divide"
#guard result (table.replace "[0,7]" "[1,3]") narrowing == "narrow"
#guard result table compare == "compare"
#guard result many transition == "accumulate"
#guard result ((input.replace "[[0,7]]" "[null]").replace "[false]" "[true]") division == "divide"
#guard result (input.replace "[0,7]" "[null,null]") division == "divide"
#guard result (input.replace "[false]" "[true]") division == "outside"
#guard result (input.replace "[0,7]" "[1,32768]") division == "outside"
#guard result (input.replace "smallint" "numeric") division == "outside"
#guard result (input.replace "integer" "boolean") division == "outside"
#guard result (input.replace "total" "other") division == "outside"
#guard result (input.replace "count" "total") division == "outside"
#guard result (input.replace "measures" "different") division == "outside"
#guard result (input.replace "public" "app") division == "outside"
#guard result (input.replace "true" "false") division == "outside"
#guard result (input.replace "true" "true,\"extra\":0") division == "outside"
#guard result (input.replace "[false]" "[false],\"extra\":1") division == "outside"
#guard result (input.replace "smallint" "smallint\",\"default\":\"0") division == "outside"
#guard result (input.replace "routineInvocationNulls" "alternate") division == "outside"
#guard result (many.replace "true,0" "0,0") transition == "outside"

end SQLean.Tests.CompositeRegistration
