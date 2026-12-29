import SQLean.InitialCatalog.ContextCommands

namespace SQLean.Tests.ContextCommands
open InitialCatalog.ContextCommands

private def outcome (reason sql : String) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? reason stmt | return "outside"
  if let some d := c.issue then return d.code
  match c.proof with
  | .table _ _ _ step _ =>
    let [s] := step.result.storage.stored | return "wrong table"
    let [seq] := s.properties.sequences | return "wrong sequence"
    return s.id.1 ++ "." ++ seq.name
  | .inferred _ _ proof =>
    let [entry] := proof.checked.after | return "wrong registry"
    if !c.unchanged then return "catalog changed"
    return proof.type.toSql ++ ":" ++ toString entry.output.length
  | _ => return "other"

#guard outcome "copy.catalog" "COPY (SELECT *) TO STDOUT" == "postgresql.42601"
#guard outcome "copy.catalog" "COPY (SELECT 1) TO STDOUT" == "outside"
#guard outcome "copy.catalog" "COPY (SELECT *) TO '/tmp/unused'" == "outside"
#guard outcome "environment_type" "CREATE TABLE IF NOT EXISTS t(i serial)" == "public.t_i_seq"
#guard outcome "environment_type" "CREATE TABLE pg_class(i serial)" == "public.pg_class_i_seq"
#guard outcome "environment_type" "CREATE TABLE a.b(i serial)" == "outside"
#guard outcome "environment_type" "CREATE TABLE t(i int)" == "outside"
#guard outcome "having" "CREATE VIEW public.other AS SELECT absent() HAVING DEFAULT" == "postgresql.42883"
#guard outcome "having" "CREATE VIEW v AS SELECT now() HAVING DEFAULT" == "outside"
#guard outcome "execute_into.coverage" "EXPLAIN ANALYZE CREATE TABLE w AS EXECUTE p(1/0)" == "postgresql.26000"
#guard outcome "execute_into.coverage" "EXPLAIN CREATE TABLE w AS EXECUTE p(1/0)" == "postgresql.26000"
#guard outcome "execute_into.coverage" "EXPLAIN CREATE TABLE missing.w AS EXECUTE p(1)" == "outside"
#guard outcome "prepare_inference" "PREPARE hole AS SELECT $2::int" == "postgresql.42P18"
#guard outcome "prepare_inference" "PREPARE probe AS SELECT $1::int, $1::text" == "INTEGER:2"
#guard outcome "prepare_inference" "PREPARE probe AS SELECT $1::int, $2::text" == "outside"
#guard outcome "prepare_inference" "PREPARE probe AS SELECT $1 + 2" == "outside"
#guard outcome "copy.catalog" "PREPARE probe AS SELECT $1::int" == "outside"

end SQLean.Tests.ContextCommands
