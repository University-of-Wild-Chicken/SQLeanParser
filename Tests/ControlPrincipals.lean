import SQLean.AdvancedParser
import SQLean.InitialCatalog.ControlPrincipals

namespace Tests.ControlPrincipals
open SQLean SQLean.Advanced SQLean.InitialCatalog.ControlPrincipals

private def review (reason sql : String) : Option Outcome := do
  let stmt ← (Advanced.parse sql).toOption
  guard (relevant stmt)
  return (← check? reason stmt).outcome

private def state (reason sql : String) : Option String :=
  (review reason sql).map Outcome.code

private def roleAfter (sql : String) : Option RoleContract.State := do
  let .changed _ after ← review "role.catalog" sql | none
  return after

#guard (roleAfter "ALTER ROLE ALL RESET enable_hashjoin").any
  (· == InitialCatalog.roleState)
#guard (roleAfter "ALTER ROLE CURRENT_USER SET TimeZone FROM CURRENT").any
  (fun after => after.roles.settings.any fun s =>
    s.rows == [⟨some "sqlean_test",none,[("TimeZone","UTC")]⟩])
#guard (roleAfter "CREATE ROLE fresh PASSWORD 'example' LOGIN CONNECTION LIMIT 4 VALID UNTIL '2032-02-29T04:05:06Z'").any
  (fun after => (after.lookup "fresh").any fun r =>
    r.flags.contains .login && !r.passwordFree && r.connectionLimit == some 4 &&
    r.validUntil == some (some "2032-02-29 04:05:06+00"))
#guard (roleAfter "CREATE USER fresh SYSID 32 SYSID 33 ENCRYPTED PASSWORD '' VALID UNTIL 'infinity'").any
  (fun after => (after.lookup "fresh").any fun r =>
    r.flags.contains .login && r.passwordFree && r.validUntil == some (some "infinity"))
#guard state "role.catalog" "CREATE USER fresh PASSWORD NULL PASSWORD 'example'" == some "42601"
#guard state "role.catalog" "ALTER GROUP r_free RENAME TO pg_reserved" == some "42704"
#guard state "role.catalog" "CREATE ROLE r PASSWORD 'SCRAM-SHA-256$unknown'" == none
#guard state "role.catalog" "ALTER ROLE CURRENT_USER SET search_path FROM CURRENT" == none
#guard state "foreign.catalog" "CREATE FOREIGN DATA WRAPPER w VALIDATOR absent.v HANDLER missing" == some "3F000"
#guard state "foreign.catalog" "CREATE FOREIGN DATA WRAPPER w NO HANDLER HANDLER absent.f" == some "42601"
#guard state "foreign.catalog" "CREATE FOREIGN DATA WRAPPER w NO VALIDATOR HANDLER absent_handler" == some "42883"
#guard state "foreign.catalog" "CREATE FOREIGN DATA WRAPPER w HANDLER pg_catalog.abs" == none
#guard state "foreign_table.catalog" "CREATE FOREIGN TABLE f () INHERITS (present, public.gone) SERVER s0" == some "42P01"
#guard state "foreign_table.catalog" "CREATE FOREIGN TABLE f () INHERITS (pg_class, public.gone) SERVER s0" == none
#guard state "foreign_table.catalog" "CREATE FOREIGN TABLE f (LIKE t) SERVER s" == some "0A000"
#guard state "database_reference" "TABLE ONLY postgres.no_schema.child" == some "42P01"
#guard state "database_reference" "TABLE \"Postgres\".public.missing" == some "0A000"
#guard state "database_reference" "TABLE postgres.pg_catalog.pg_class" == none
#guard state "database.inventory" "ALTER DATABASE absent CONNECTION LIMIT -2147483648" == some "42601"
#guard state "database.inventory" "ALTER DATABASE absent CONNECTION LIMIT 2147483647" == none
#guard state "extended_privilege.catalog" "GRANT ALL ON PARAMETER work_mem TO bob GRANTED BY carol" == some "42704"
#guard state "extended_privilege.catalog" "GRANT EXECUTE ON ROUTINE f(int) TO PUBLIC WITH GRANT OPTION" == some "42883"
#guard state "schema.environment" "CREATE SCHEMA AUTHORIZATION CURRENT_USER CREATE INDEX ON sqlean_test.tab(id)" == some "42P01"
#guard state "schema.environment" "CREATE SCHEMA s CREATE INDEX ON other.tab(id)" == none
#guard state "role.catalog" "CREATE SCHEMA s CREATE INDEX ON s.tab(id)" == none

end Tests.ControlPrincipals
