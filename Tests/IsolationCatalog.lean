import SQLean.InitialCatalog.IsolationCatalog
import SQLean.PLpgSQL.IsolationBlock
import SQLean.PLpgSQL.IsolationDynamic

namespace SQLean.Tests.IsolationCatalog
open Advanced InitialCatalog

private def check (sql : String) : Bool := Id.run do
  match Advanced.parse sql with
  | .ok (.query q) => return (IsolationCatalog.missing? q).isSome
  | .ok (.createTable t) => return (IsolationCatalog.generated? t).isSome
  | .ok (.doBlock _) => return (PLpgSQL.IsolationBlock.check? sql).isSome
  | .ok stmt => return (MaterializationRegistration.check stmt).isSome
  | _ => return false

#guard check "select relhasindex from pg_class where oid = 'missing_table'::regclass for share"
#guard !check "select relhasindex from pg_class where oid = '1259'::regclass for share"
#guard !check "select relhasindex from pg_class where oid = 'pg_class'::regclass for update"
#guard check "create table ledger(k text primary key,v numeric not null,w numeric generated always as (v * 3) stored)"
#guard !check "create table ledger(k text primary key,v numeric not null,w numeric generated always as (w * 3) stored)"
#guard !check "create table ledger(k text primary key,v numeric not null,w numeric generated always as (v * 2147483648) stored)"
#guard check "create table series as select generate_series(2,6)::int as n"
#guard check "create table vals as select i as id, 'abc'::name as tag from generate_series(1,12) i"
#guard !check "create table series as select generate_series(2,6)::bigint as n"
#guard !check "create table vals as select i as id, 'abc'::name as id from generate_series(1,12) i"

#guard check "DO $$ BEGIN REVOKE SELECT ON absent FROM PUBLIC; EXCEPTION WHEN others THEN RAISE WARNING '%', regexp_replace(sqlerrm, '[0-9]+', 'x'); END $$"
#guard !check "DO $$ BEGIN REVOKE SELECT ON pg_class FROM PUBLIC; EXCEPTION WHEN others THEN RAISE WARNING '%', regexp_replace(sqlerrm, '[0-9]+', 'x'); END $$"
#guard check "DO $$ BEGIN IF EXISTS (SELECT FROM pg_tablespace WHERE spcname='absent') THEN ALTER TABLESPACE absent RENAME TO newer; END IF; END $$"
#guard !check "DO $$ BEGIN IF EXISTS (SELECT FROM pg_tablespace WHERE spcname='pg_default') THEN ALTER TABLESPACE pg_default RENAME TO newer; END IF; END $$"
#guard check "DO $$ BEGIN EXECUTE 'CREATE TABLE t(x int) PARTITION BY RANGE(x) TABLESPACE absent'; EXCEPTION WHEN undefined_object THEN RAISE NOTICE 'gone'; END $$"
#guard !check "DO $$ BEGIN EXECUTE 'CREATE TABLE t(x int) PARTITION BY RANGE(x) TABLESPACE absent'; EXCEPTION WHEN undefined_table THEN RAISE NOTICE 'gone'; END $$"

open PLpgSQL.IsolationDynamic
#guard (comparison? .numeric ">").isSome
#guard (comparison? .text "<>").isSome
#guard !(comparison? .text "||").isSome
#guard !(comparison? .int "= 0; SELECT").isSome
#guard !(comparison? (.array .int) "=").isSome
#guard (explanation? planCatalog planSql).isSome
#guard !(explanation? [] planSql).isSome
#guard !(explanation? [] "EXPLAIN SELECT 1").isSome
#guard (discard? [] "SELECT 1 AS a, 2 AS b").isSome
#guard !(discard? [] "SELECT 1 FROM absent").isSome
#guard !(discard? [] "SELECT 1; SELECT 2").isSome

end SQLean.Tests.IsolationCatalog
