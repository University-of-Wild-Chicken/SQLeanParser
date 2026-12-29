import SQLean.InitialCatalog.InstalledSql

namespace SQLean.Tests.InstalledSql
open InitialCatalog.InstalledSql
open LanguageRoutineContract (ProcRow)

private def row? (sql : String) : Option ProcRow := do
  let .ok (.routine r) := Advanced.parse sql | none
  (← check? r).row?

private def rejected (sql code : String) : Bool := Id.run do
  let .ok (.routine r) := Advanced.parse sql | return false
  let some c := check? r | return false
  return c.issue == some code && c.row?.isNone

private def deferred (sql : String) : Bool :=
  match Advanced.parse sql with
  | .ok (.routine r) => (check? r).isNone
  | _ => false

#guard (row? "CREATE FUNCTION public.wal_delta(pg_lsn,pg_lsn) RETURNS numeric LANGUAGE SQL IMMUTABLE STRICT COST 2 RETURN $1-$2;").any fun p =>
  p.schema == "public" && p.name == "wal_delta" && p.args == [3220,3220] &&
  p.result == 1700 && p.cost == 2 && p.strict && p.volatility == "i" && p.source == ""
#guard (row? "CREATE FUNCTION public.project(pg_attribute,pg_type) RETURNS oid LANGUAGE SQL RETURN CASE WHEN $2.typtype='d' THEN $2.typbasetype ELSE $1.atttypid END;").any fun p =>
  p.args == [75,71] && p.result == 26 && !p.setResult && p.owner == "sqlean_test"
#guard (row? "CREATE OR REPLACE FUNCTION public.tokens(regconfig,text,OUT k int,OUT t text) RETURNS SETOF record LANGUAGE SQL BEGIN ATOMIC SELECT * FROM ts_parse((SELECT cfgparser FROM pg_ts_config WHERE oid=$1),$2) AS x; END;").any fun p =>
  p.setResult && p.args == [3734,25] && p.result == 2249 &&
  p.parameterLayout == some ⟨[3734,25,23,25],["i","i","o","o"],0⟩ &&
  p.argumentNames == some ["","","k","t"]
#guard rejected "CREATE FUNCTION bad_inet(inet,inet) RETURNS inet LANGUAGE SQL RETURN $1+$2;" "42883"
#guard rejected "CREATE FUNCTION bad_oid(pg_type) RETURNS oid LANGUAGE SQL RETURN $1.no_field;" "42703"
#guard rejected "CREATE FUNCTION bad_arity(oid) RETURNS text LANGUAGE SQL BEGIN ATOMIC SELECT description FROM pg_description WHERE objoid=$2; END;" "42P02"
#guard deferred "CREATE FUNCTION pg_catalog.reserved_slot(oid) RETURNS text LANGUAGE SQL BEGIN ATOMIC SELECT description FROM pg_description WHERE objoid=$1; END;"
#guard deferred "CREATE FUNCTION outside_path(pg_type) RETURNS oid LANGUAGE SQL AS 'SELECT $1.typbasetype';"
#guard deferred "CREATE FUNCTION unresolved(oid) RETURNS text LANGUAGE SQL BEGIN ATOMIC SELECT description FROM user_table WHERE objoid=$1; END;"
#guard deferred "CREATE FUNCTION incompatible(pg_type) RETURNS text LANGUAGE SQL RETURN $1.typbasetype;"

end SQLean.Tests.InstalledSql
