import SQLean.InitialCatalog.ControlDefinitions
import SQLean.AdvancedParser

namespace SQLean.Tests.ControlDefinitions
open InitialCatalog.ControlDefinitions

private def decision (reason sql : String) (input := "{\"tables\":[]}") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := check? input reason stmt | return "outside"
  if let some d := c.issue then return (d.code.dropPrefix "postgresql.").toString
  return if c.unchanged then "skipped" else c.result.rule

private def domain (q : String) := decision "domain.catalog" q
private def drop (q : String) := decision "operator_object.catalog" ("DROP " ++ q)
private def range (q : String) := decision "structured_type.coverage" ("CREATE TYPE t AS RANGE (" ++ q ++ ")")

#guard domain "ALTER DOMAIN db.public.x ADD CHECK (DEFAULT)" == "0A000"
#guard domain "ALTER DOMAIN postgres.public.x ADD CHECK (DEFAULT)" == "42704"
#guard domain "ALTER DOMAIN pg_catalog.int4 SET DEFAULT DEFAULT" == "42809"
#guard domain "ALTER DOMAIN information_schema.sql_identifier SET DEFAULT DEFAULT" == "outside"
#guard domain "CREATE DOMAIN smallset AS int[] CHECK (cardinality(VALUE) < 12)" == "domain-expression"
#guard domain "CREATE DOMAIN cardinality AS int[] CHECK (cardinality(VALUE) < 4)" == "outside"
#guard domain "CREATE DOMAIN scalar AS int CHECK (cardinality(VALUE) < 4)" == "outside"
#guard range "subtype = pg_catalog.int2vector" == "range-subtype"
#guard range "subtype = other.int2vector" == "outside"
#guard range "subtype = int2vector, subtype = int4" == "outside"
#guard range "unrecognized_option" == "42601"
#guard range "subtype" == "outside"

#guard decision "base_type.coverage" "CREATE TYPE postgres.public.fresh_shell" == "base-qualification"
#guard decision "base_type.coverage" "CREATE TYPE db.my.n.s" == "42601"
#guard decision "type_definition.catalog" "CREATE TYPE h AS (x int,x int ARRAY)" == "42701"
#guard decision "type_definition.catalog" "CREATE TYPE h AS (x missing,x int ARRAY)" == "outside"
#guard decision "type_definition.catalog" "ALTER TYPE no_ns.h SET (STORAGE = bad)" == "3F000"
#guard decision "type_definition.catalog" "ALTER TYPE not_present DROP ATTRIBUTE ctid" == "42P01"

#guard drop "AGGREGATE IF EXISTS int4um(int)" == "42809"
#guard drop "AGGREGATE IF EXISTS int4um(bigint)" == "outside"
#guard drop "AGGREGATE IF EXISTS app.f(IN arg int),g(bad_type)" == "skipped"
#guard drop "AGGREGATE IF EXISTS app.f(IN arg int)" == "skipped"
#guard drop "OPERATOR IF EXISTS ~(missing,numeric(2000))" == "22023"
#guard drop "OPERATOR IF EXISTS ~(missing,int)" == "2BP01"
#guard drop "OPERATOR IF EXISTS +(no_schema.t,int)" == "2BP01"
#guard drop "OPERATOR IF EXISTS ~(int,missing)" == "outside"
#guard decision "create_text_search.catalog" "CREATE TEXT SEARCH CONFIGURATION q (bad, x=12)" == "42601"
#guard decision "create_text_search.catalog" "CREATE TEXT SEARCH DICTIONARY q (word)" == "42P17"
#guard decision "create_text_search.catalog" "CREATE TEXT SEARCH CONFIGURATION q (parser=app.fn)" == "3F000"
#guard decision "operator_object.catalog" "DROP AGGREGATE IF EXISTS int4um(int)"
  "{\"tables\":[],\"operatorObjectState\":{}}" == "outside"
#guard decision "domain.catalog" "CREATE TYPE t AS RANGE (unknown)" == "outside"

end SQLean.Tests.ControlDefinitions
