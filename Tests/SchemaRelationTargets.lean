import SQLean.AdvancedParser
import SQLean.SchemaExclusions
import SQLean.SchemaRelationTargets

namespace SQLean.Tests.SchemaRelationTargets
open Advanced

example (bad : SchemaExclusions.issue c [] = some reason) :
    ¬ Nonempty (SchemaContract.Certificate env c) :=
  SchemaExclusions.noHeader bad

example (bad : SchemaExclusions.issue c es = some reason) :
    ¬ Nonempty (SchemaElementContract.Certificate p env scope c es layout) :=
  SchemaExclusions.noElements bad

example (bad : SchemaExclusions.issue c es = some reason) :
    ¬ Nonempty (SchemaOuterChildren.Certificate p source env c es) :=
  SchemaExclusions.noOuter bad

private def blocked (sql : String) : Option SchemaExclusions.Reason := do
  let .ok cmd := Advanced.parse sql | none
  match cmd with
  | .createSchema c => SchemaExclusions.issue c []
  | .schemaElements c es => SchemaExclusions.issue c es
  | _ => none

#guard blocked "CREATE SCHEMA IF NOT EXISTS pg_catalog" == some .header
#guard blocked "CREATE SCHEMA IF NOT EXISTS s AUTHORIZATION PUBLIC" == some .header
#guard SchemaExclusions.issue ⟨false,.authorization (.named "none")⟩ [] == some .header
#guard blocked "CREATE SCHEMA \"PG_s\"" == none
#guard blocked "CREATE SCHEMA AUTHORIZATION a CREATE TABLE b.t(i int)" == some .namespace
#guard SchemaExclusions.issue ⟨false,.authorization (.named "none")⟩ [] == some .header
#guard blocked "CREATE SCHEMA s CREATE TRIGGER tr BEFORE UPDATE ON s.t EXECUTE PROCEDURE f()" == some .standalone
#guard blocked "CREATE SCHEMA s CREATE TEMP VIEW v AS SELECT 1" == some .standalone
#guard blocked "CREATE SCHEMA s CREATE INDEX ON t(i) CREATE TABLE t(i int)" == none

private def alterSkip (sql : String) : Option Bool := do
  let .ok (.alterObject c) := Advanced.parse sql | none
  let _ ← SQLean.SchemaRelationTargets.Alter.check? "{\"tables\":[]}" c
  return AlterObjectContract.skipOK c

#guard alterSkip "ALTER TABLE t SET SCHEMA missing" == some false
#guard alterSkip "ALTER TRIGGER tr ON t DEPENDS ON EXTENSION plpgsql" == some false
#guard alterSkip "ALTER VIEW IF EXISTS t SET SCHEMA missing" == some true
#guard alterSkip "ALTER TABLE IF EXISTS s.t SET SCHEMA missing" == none
#guard alterSkip "ALTER TABLE pg_class SET SCHEMA s" == none
#guard alterSkip "ALTER FUNCTION f() SET SCHEMA s" == none

private def foreignCode (sql : String) (env : String := "{\"tables\":[]}") : Option String := do
  let .ok (.foreignTable c) := Advanced.parse sql | none
  return (← SQLean.SchemaRelationTargets.Foreign.check? env c).code

#guard foreignCode "CREATE FOREIGN TABLE f () INHERITS (pg_class, s.t) SERVER srv" ==
  some "foreign_table.missing_parent"
#guard foreignCode "CREATE FOREIGN TABLE IF NOT EXISTS f PARTITION OF t DEFAULT SERVER srv" ==
  some "foreign_table.missing_parent"
#guard foreignCode "CREATE FOREIGN TABLE IF NOT EXISTS f (LIKE t) SERVER srv" ==
  some "foreign_table.definition"
#guard foreignCode "CREATE FOREIGN TABLE IF NOT EXISTS f (LIKE t) SERVER srv"
  "{\"tables\":[{\"name\":\"f\",\"columns\":[{\"name\":\"i\",\"type\":\"int\"}]}]}" == none
#guard foreignCode "CREATE FOREIGN TABLE f (i int) SERVER srv" == none

end SQLean.Tests.SchemaRelationTargets
