import SQLean.PLpgSQL.FreshRegistration

namespace SQLean.Tests.PLRegistration
open PLpgSQL.FreshRegistration

private def env := "{\"tables\":[],\"tableNamespace\":{\"creationSchema\":\"public\",\"namespaces\":[\"public\",\"pg_temp\"],\"searchPath\":[\"public\"],\"createSchemas\":[\"public\",\"pg_temp\"],\"relations\":[],\"types\":[]},\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]}}"
private def sql := "CREATE FUNCTION f(a int) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN a; END'"

private def observed (ctx text : String) : Option String := do
  let .ok (.routine r) := Advanced.parse text | none
  let ⟨_,_,outcome⟩ ← check? ctx text r
  match outcome with
  | .accept a => return a.cert.registration.certificate.row.schema
  | .reject b => return b.diagnostic.code

#guard observed env sql == some "public"
#guard observed env (sql.replace "FUNCTION f" "FUNCTION pg_temp.f") == some "pg_temp"
#guard observed env (sql.replace "a int" "a absent_t") == some "postgresql.42704"
#guard observed env (sql.replace "RETURNS int" "RETURNS void") == some "postgresql.42804"
#guard (observed "{\"tables\":[]}" sql).isNone
#guard observed (env.replace "\"createSchemas\":[\"public\",\"pg_temp\"]" "\"createSchemas\":[]") sql ==
  some "postgresql.42501"
#guard (observed (env.replace "\"tables\":[]" "\"tables\":[],\"other\":true") sql).isNone
#guard (observed (env.replace "\"types\":[]" "\"types\":[[\"public\",\"foo\"]]") sql).isNone

end SQLean.Tests.PLRegistration
