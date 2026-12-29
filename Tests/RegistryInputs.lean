import SQLean.AdvancedParser
import SQLean.InitialCatalog.QueryAnalysis

namespace SQLean.Tests.RegistryInputs
open InitialCatalog.RegistryInputs

private def outcome (sql : String) : String × List (String × Nat) := Id.run do
  let .ok (.query q) := Advanced.parse sql | return ("parse",[])
  match evaluate q with
  | none => return ("outside",[])
  | some (.error state) => return (state,[])
  | some (.ok fields) => return ("00000",fields)

-- Constants of unknown type undergo registry input during transformation.
-- Explicit TEXT conversion builds a runtime cast instead.
#guard outcome "SELECT 'missing_table'::regclass" == ("42P01",[])
#guard outcome "SELECT 'missing_table'::text::regclass" == ("00000",[("regclass",2205)])
#guard outcome "SELECT 'PG_CLASS'::pg_catalog.regclass" == ("00000",[("regclass",2205)])
#guard outcome "SELECT '\"PG_CLASS\"'::regclass" == ("42P01",[])
#guard outcome "SELECT 'pg_temp.t'::regclass" == ("42P01",[])
#guard outcome "SELECT 'otherdb.public.t'::regclass" == ("0A000",[])
#guard outcome "SELECT 't'::regclass[]" == ("22P02",[])
#guard outcome "SELECT '{t}'::regclass[]" == ("outside",[])
#guard outcome "SELECT pg_my_temp_schema(), 'pg_class'::regclass::oid" ==
  ("00000",[("pg_my_temp_schema",26),("oid",26)])
#guard outcome "SELECT pg_catalog.pg_relation_filenode('pg_catalog.pg_class_oid_index'::regclass)" ==
  ("00000",[("pg_relation_filenode",26)])

-- Type, relation, argument and function paths have different first errors.
#guard outcome "SELECT NULL::pg_class, NULL::xml AS payload" == ("00000",[("pg_class",83),("payload",142)])
#guard outcome "SELECT NULL::pg_temp.cell" == ("3F000",[])
#guard outcome "SELECT 'absent.status'::regtype::oid" == ("3F000",[])
#guard outcome "SELECT 'public.status'::regtype::oid" == ("42704",[])
#guard outcome "SELECT 'void'::regtype::oid, 'refcursor'::regtype::oid" ==
  ("00000",[("oid",26),("oid",26)])
-- SQL type aliases are unqualified productions. An identifier in quotes
-- keeps its case, even when it spells an alias or a keyword.
#guard outcome "SELECT 'integer'::regtype, 'INT'::regtype, 'refcursor'::regtype" ==
  ("00000",[("regtype",2206),("regtype",2206),("regtype",2206)])
#guard outcome "SELECT 'pg_catalog.int8'::regtype AS probe" == ("00000",[("probe",2206)])
#guard outcome "SELECT 'public.bool'::regtype" == ("42704",[])
#guard outcome "SELECT 'app.widget'::regtype" == ("3F000",[])
#guard outcome "SELECT '\"invalid\"'::regtype" == ("42704",[])
#guard outcome "SELECT '\"invalid\"'::regtype::oid" == ("42704",[])
#guard outcome "SELECT '\"integer\"'::regtype" == ("42704",[])
#guard outcome "SELECT 'pg_catalog.integer'::regtype" == ("42704",[])
#guard outcome "SELECT '\"pg_catalog\".\"int4\"'::regtype" == ("00000",[("regtype",2206)])
#guard outcome "SELECT '\"PG_CATALOG\".int4'::regtype" == ("3F000",[])
#guard outcome "SELECT 'postgres.pg_catalog.INT4'::regtype" == ("00000",[("regtype",2206)])
#guard outcome "SELECT 'other.pg_catalog.int4'::regtype" == ("0A000",[])
#guard outcome "SELECT '\"int4'::regtype" == ("outside",[])
#guard outcome "SELECT 'integer.foo'::regtype" == ("42601",[])
#guard outcome "SELECT 'any'::regtype" == ("42601",[])
#guard outcome "SELECT '\"any\"'::regtype" == ("00000",[("regtype",2206)])
#guard outcome "SELECT 'pg_catalog.select'::regtype" == ("42704",[])
#guard outcome "SELECT 'numeric(9,2)'::regtype" == ("outside",[])

-- Array rank does not create multiple catalog edges. A named array and
-- a pseudo-type without a companion both fail when another edge is needed.
#guard outcome "SELECT 'integer[]'::regtype, 'double precision [4][]'::regtype" ==
  ("00000",[("regtype",2206),("regtype",2206)])
#guard outcome "SELECT 'character varying ARRAY[1]'::regtype" == ("00000",[("regtype",2206)])
#guard outcome "SELECT 'information_schema.tables[]'::regtype" == ("00000",[("regtype",2206)])
#guard outcome "SELECT 'void[]'::regtype" == ("42704",[])
#guard outcome "SELECT '_int4[]'::regtype" == ("42704",[])
#guard outcome "SELECT 'integer ARRAY[]'::regtype" == ("outside",[])
#guard outcome "SELECT 'integer[bad]'::regtype" == ("outside",[])
#guard outcome "SELECT '4294967295'::regtype, '-'::regtype" == ("00000",[("regtype",2206),("regtype",2206)])
#guard outcome "SELECT '4294967296'::regtype" == ("22003",[])
#guard outcome "SELECT '09'::regtype" == ("outside",[])
#guard outcome "SELECT 'app.widget'::text::regtype" == ("00000",[("regtype",2206)])
#guard outcome "SELECT 'lower(\"text\")'::regprocedure" == ("00000",[("regprocedure",2202)])
#guard outcome "SELECT 'lower(\"TEXT\")'::regprocedure" == ("42704",[])

-- Earlier applicable rules keep priority. The new registry obligation
-- supplies a selected certificate when the scalar checker deferred.
private def registryRule (reason sql : String) : Bool := Id.run do
  let .ok (.query q) := Advanced.parse sql | return false
  let some c := InitialCatalog.QueryAnalysis.check? reason q | return false
  return decide (c.rule = .registry)

#guard registryRule "literal_input" "SELECT 'integer[]'::regtype"
#guard registryRule "type_catalog_missing" "SELECT '\"invalid\"'::regtype::oid"
#guard !registryRule "other" "SELECT 'integer'::regtype"

#guard outcome "SELECT 'public.no_fn(unknown_arg)'::regprocedure" == ("42704",[])
#guard outcome "SELECT 'public.no_fn(integer)'::regprocedure" == ("42883",[])
#guard outcome "SELECT 'lower(text)'::regprocedure" == ("00000",[("regprocedure",2202)])
#guard outcome "SELECT 'lower(integer)'::regprocedure" == ("outside",[])
#guard outcome "SELECT '*(numeric,numeric)'::regoperator::oid, 'age(xid)'::regprocedure::oid" ==
  ("00000",[("oid",26),("oid",26)])
#guard outcome "SELECT 'int8(integer)'::regprocedure::oid=481 AND 'textin(cstring)'::regprocedure::oid=46" ==
  ("00000",[("?column?",16)])
#guard outcome "SELECT makeaclitem('absent\"user'::regrole,'sqlean_test'::regrole,'SELECT',true)" ==
  ("42704",[])
#guard outcome "SELECT public.some_func(NULL::cidr)" == ("42883",[])
#guard outcome "SELECT relname(NULL::pg_class)" == ("outside",[])
#guard outcome "SELECT no_func('x'::pg_catalog.text)" == ("42883",[])

-- Analyze unreachable branches, target lists and CTEs in parse order.
#guard outcome "SELECT CASE WHEN false THEN NULL::absent_type END" == ("42704",[])
#guard outcome "SELECT 1 WHERE false AND 't'::regclass IS NULL" == ("42P01",[])
#guard outcome "SELECT 1 WHERE 1 AND NULL::missing_type IS NULL" == ("outside",[])
#guard outcome "SELECT 't'::regclass::absent_type" == ("42704",[])
#guard outcome "SELECT 't'::regclass, NULL::absent_type" == ("42P01",[])
#guard outcome "VALUES (1), ('t'::regclass::int)" == ("42P01",[])
#guard outcome "WITH t AS (SELECT 1) SELECT 't'::regclass" == ("42P01",[])
#guard outcome "WITH cell AS (SELECT 1) SELECT NULL::cell" == ("42704",[])
#guard outcome "WITH t AS (SELECT NULL::absent_type) SELECT 't'::regclass" == ("42704",[])
#guard outcome "SELECT 't'::regclass FROM missing_source" == ("outside",[])

#guard outcome "SELECT 'numeric(int4)'::regprocedure::oid, 'regexp_replace(text,text,text)'::regprocedure::oid" ==
  ("00000",[("oid",26),("oid",26)])
#guard outcome "SELECT 'length(text)'::regprocedure::oid=1317 AND 'pg_advisory_lock(bigint)'::regprocedure::oid=2880 AND 'pg_advisory_lock(integer,integer)'::regprocedure::oid=2886" ==
  ("00000",[("?column?",16)])
#guard outcome "SELECT pg_function_is_visible('public.unnest(anyarray)'::regprocedure)" ==
  ("42883",[])
#guard outcome "SELECT 'make_tuple_indirect(no_such_type)'::regprocedure::oid::bigint" ==
  ("42704",[])

end SQLean.Tests.RegistryInputs
