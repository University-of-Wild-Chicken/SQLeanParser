import SQLean.InitialCatalog.StandaloneRoutines

namespace SQLean.Tests.StandaloneRoutines
open InitialCatalog.StandaloneRoutines

private def status (sql : String) (reason := "language_routine.catalog") : Option String := do
  let stmt ← (Advanced.parse sql).toOption
  let cert ← check? sql reason stmt
  return (cert.issue.map (·.code)).getD cert.outcome.rule

private def ext (arg path symbol : String) (result := "text") :=
  "CREATE FUNCTION probe(" ++ arg ++ ") RETURNS " ++ result ++ " LANGUAGE c AS '" ++ path ++ "','" ++ symbol ++ "'"

#guard status (ext "text" "$libdir/unlisted_module" "other") = some "postgresql.58P01"
#guard status (ext "missing_type" "$libdir/unlisted_module" "other") = some "postgresql.42704"
#guard status (ext "text" "$libdir/fuzzystrmatch" "unlisted_symbol") = some "postgresql.42883"
#guard status (ext "text" "$libdir/fuzzystrmatch" "unknown_export") = none
#guard status (ext "text" "$libdir/an_unobserved_module" "dmetaphone") = none
#guard status (ext "text" "$libdir/fuzzystrmatch" "dmetaphone" "pg_catalog.probe_shell") = some "catalog-shell"
#guard status (ext "text" "$libdir/fuzzystrmatch" "unknown" "pg_catalog.probe_shell") = none
#guard status (ext "pg_catalog.probe_shell" "$libdir/fuzzystrmatch" "dmetaphone" "pg_catalog.probe_shell") = none
#guard status (ext "text" "$libdir/fuzzystrmatch" "dmetaphone" "pg_catalog.text") = none
#guard status "CREATE FUNCTION probe(text) RETURNS text LANGUAGE internal AS 'unlisted_symbol'" = some "postgresql.42883"
#guard status "CREATE FUNCTION probe(int) RETURNS int LANGUAGE internal AS 'int4abs'" = some "registration"
#guard status "CREATE FUNCTION probe(text) RETURNS absent_item[] LANGUAGE internal AS 'int4eq'" = some "array-shell"

private def loopBody (target : String) :=
  "CREATE FUNCTION probe() RETURNS void LANGUAGE plpgsql AS $$BEGIN LOOP CONTINUE " ++ target ++ "; END LOOP; END$$"

#guard status (loopBody "absent") "plpgsql.creation_catalog" = some "postgresql.42601"
#guard status (loopBody "probe") "plpgsql.creation_catalog" = none
#guard status (loopBody "absent") = none
#guard status "DO $$BEGIN ALTER TABLE items ADD PRIMARY KEY (i); END$$" "plpgsql_constraint" = some "postgresql.42P01"
#guard status "DO $$BEGIN ALTER TABLE pg_catalog.pg_type ADD PRIMARY KEY (i); END$$" "plpgsql_constraint" = none
#guard status "DO $$BEGIN CREATE EXTENSION IF NOT EXISTS plpgsql; END$$" "extension.catalog" = some "first-utility"

end SQLean.Tests.StandaloneRoutines
