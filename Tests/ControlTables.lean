import SQLean.AdvancedParser
import SQLean.InitialCatalog.ControlTables
import SQLean.InitialCatalog.ControlQueries

namespace SQLean.Tests.ControlTables
open InitialCatalog

private def table (sql : String) : String := Id.run do
  let .ok (.createTable c) := Advanced.parse sql | return "parse"
  let some r := ControlTables.check? c | return "outside"
  return r.result.code.getD r.result.rule

#guard table "CREATE TABLE fresh (LIKE another_schema.t INCLUDING ALL)" == "3F000"
#guard table "CREATE TABLE fresh (LIKE pg_catalog.pg_class)" == "outside"
#guard table "CREATE TABLE fresh (LIKE pg_temp.some_table)" == "outside"
#guard table "CREATE TABLE a (i int DEFAULT 9) WITH (fillfactor=3)" == "22023"
#guard table "CREATE TABLE a (i int DEFAULT 9) WITH (fillfactor=90)" == "outside"
#guard table "CREATE TABLE x (i int DEFAULT 1) PARTITION BY HASH(i nonexisting_class)" == "42704"
#guard table "CREATE TABLE x (i int DEFAULT 1) PARTITION BY HASH(i int4_ops)" == "outside"
#guard table "CREATE TABLE x (i int, b int GENERATED ALWAYS AS (i(x)) STORED) PARTITION BY RANGE ((i(x)))" ==
  "field-projection"
#guard table "CREATE TABLE x (i int, b int GENERATED ALWAYS AS (i(x)) STORED) PARTITION BY RANGE ((b(x)))" ==
  "outside"
#guard table "CREATE TABLE s (i int STORAGE PLAIN, label text STORAGE EXTENDED)" == "attribute-storage"
#guard table "CREATE TABLE s (i int STORAGE EXTENDED, label text STORAGE PLAIN)" == "outside"
#guard table "CREATE TABLE n (i int, j int, UNIQUE(i,j), UNIQUE(j,i), FOREIGN KEY(j,i) REFERENCES n(i,j))" ==
  "ordered-reference"
#guard table "CREATE TABLE t (i int CHECK (tableoid IS NOT NULL))" == "tableoid-check"
#guard table "CREATE TABLE t (i int CONSTRAINT u CHECK (i > 0), j int CONSTRAINT u UNIQUE)" == "42710"

private def query (sql : String) (reason := "query_materialization.coverage") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some r := ControlQueries.check? reason stmt | return "outside"
  return r.stage.code.getD r.stage.label

#guard query "EXPLAIN CREATE TABLE demo ON COMMIT DROP AS SELECT" == "plan-only"
#guard query "EXPLAIN ANALYZE CREATE TABLE demo ON COMMIT DROP AS SELECT" == "42P16"
#guard query "EXPLAIN ANALYZE CREATE TEMP TABLE demo ON COMMIT DROP AS SELECT" == "outside"
#guard query "EXPLAIN ANALYZE CREATE TABLE demo WITH (unrecognized) AS SELECT" == "22023"
#guard query "EXPLAIN CREATE TABLE demo WITH (bad_option) AS SELECT 1/0" == "outside"
#guard query "CREATE TABLE t AS WITH q(a) AS (SELECT) SELECT ORDER BY DEFAULT" "materialization.catalog" == "42P10"
#guard query "CREATE TABLE t AS WITH q(a) AS (SELECT), q AS (SELECT) SELECT" "materialization.catalog" == "42712"
#guard query "REINDEX (TABLESPACE nowhere, FORMAT) INDEX missing" "index_maintenance.state" == "42601"
#guard query "REINDEX (TABLESPACE nowhere) INDEX missing" "index_maintenance.state" == "outside"
#guard query "CREATE INDEX idx ON pg_class(nonexistent)" "index_environment" == "42501"

end SQLean.Tests.ControlTables
