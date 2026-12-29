import SQLean.AdvancedParser
import SQLean.InitialCatalog.TableAnalysis

namespace SQLean.Tests.TableAnalysis
open InitialCatalog.TableAnalysis

private def table (sql : String) (reason := "ddl_shape") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some r := check? reason stmt | return "outside"
  match r.decision.verdict with
  | .reject code _ => return code
  | .create e => return s!"{r.decision.rule}/{e.columns.length}/{e.primary.toList.length}"

-- Inheritance links to the parent, LIKE just copies the live fields.
#guard table "CREATE TABLE child () INHERITS (pg_class)" == "inherit-catalog/33/0"
#guard table "CREATE TABLE child () INHERITS (pg_catalog.pg_class)" == "inherit-catalog/33/0"
#guard table "CREATE TEMP TABLE child (LIKE pg_class)" == "like-catalog/33/0"
#guard table "CREATE TABLE c (LIKE pg_catalog.pg_namespace)" == "like-catalog/4/0"
#guard table "CREATE TABLE c (LIKE public.pg_class)" == "outside"
#guard table "CREATE TABLE c (LIKE pg_class INCLUDING INDEXES)" == "outside"
#guard table "CREATE TABLE c (LIKE pg_stat_activity)" == "outside"
#guard table "CREATE TABLE c (y int) INHERITS (pg_class)" == "outside"
#guard table "CREATE TABLE c () INHERITS (pg_class, pg_namespace)" == "outside"

-- The target namespace is resolved before any column can be installed.
#guard table "CREATE TABLE app.pg_class(custom bigint NOT NULL)" == "3F000"
#guard table "CREATE TABLE app.pg_class(relname bigint)" == "3F000"
#guard table "CREATE TEMP TABLE pg_description(x int)" == "temporary-shadow/1/0"
#guard table "CREATE TEMP TABLE pg_description(i int)" == "temporary-shadow/1/0"
#guard table "CREATE TEMP TABLE pg_description(i int DEFAULT 1)" == "outside"
#guard table "CREATE TEMP TABLE fresh(x int, x int)" == "42701"
#guard table "CREATE TABLE narrow(s varchar(3) COLLATE public.short_sort NOT NULL)" == "42704"
#guard table "CREATE TABLE narrow(s varchar(3) COLLATE pg_catalog.\"C\")" == "outside"
#guard table "CREATE TABLE narrow(s varchar(0) COLLATE public.short_sort)" == "outside"

-- Redundant keys merge into the primary index, without a second name.
#guard table "CREATE TABLE t(a int, UNIQUE(missing))" == "42703"
#guard table "CREATE TABLE t(a int PRIMARY KEY, UNIQUE(a))" == "coalesced-key/1/1"
#guard table "CREATE TABLE t(a int PRIMARY KEY, b bigint, UNIQUE(a))" == "coalesced-key/2/1"
#guard table "CREATE TABLE t(a int PRIMARY KEY, b bigint, UNIQUE(b))" == "outside"
#guard table "CREATE TABLE t(a int PRIMARY KEY, UNIQUE(a) DEFERRABLE)" == "outside"
#guard table "CREATE TABLE t(a int PRIMARY KEY, UNIQUE(a))" "ddl_namespace" == "outside"
#guard table "CREATE TABLE e(i int, EXCLUDE USING btree(i WITH <>))" == "42809"
#guard table "CREATE TABLE e(i int, CONSTRAINT e EXCLUDE (i WITH =))" == "42P07"
#guard table "CREATE TABLE e(i int, CONSTRAINT e EXCLUDE USING gist(i WITH =))" == "outside"
#guard table "CREATE TABLE e(i int, CONSTRAINT f EXCLUDE (i WITH =))" == "outside"

-- Referring to a missing session namespace is distinct from trying to
-- install an FK trigger on an existing protected catalog.
#guard table "CREATE TABLE child(x int REFERENCES pg_temp.base(a))" == "3F000"
#guard table "CREATE TABLE child(x int REFERENCES pg_catalog.pg_class(oid))" == "42501"
#guard table "CREATE TABLE child(x int REFERENCES pg_namespace(oid))" == "42501"
#guard table "CREATE TABLE child(x int REFERENCES public.pg_class(oid))" == "outside"
#guard table "CREATE TEMP TABLE child(x int REFERENCES pg_temp.base(a))" == "outside"

end SQLean.Tests.TableAnalysis
