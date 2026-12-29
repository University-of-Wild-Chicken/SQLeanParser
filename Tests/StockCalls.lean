import SQLean.SelectContract.StockCallLookup
import SQLean.InitialCatalog.StockCalls
import SQLean.AdvancedParser

namespace SQLean.Tests.StockCalls
open Advanced SelectContract SelectContract.StockCallLookup

private def empty := "{\"tables\":[]}"
private def reg := "{\"tables\":[],\"routineRegistry\":{\"searchPath\":[\"public\"],\"definitions\":[]}}"
private def search := "{\"tables\":[],\"textSearchState\":{\"database\":\"postgres\",\"namespaces\":[\"public\"],\"searchPath\":[\"public\"],\"dictionaries\":[],\"configurations\":[],\"stopLists\":[],\"synonymFiles\":[]}}"
private def xml := "{\"tables\":[],\"typeCatalog\":{\"searchPath\":[\"pg_catalog\",\"public\"],\"closedNamespaces\":[\"pg_catalog\",\"public\"],\"enums\":[],\"relations\":[]},\"xmlOption\":\"content\"}"

private def projected (schema sql : String) : Option (Name × ScalarType) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← (project? schema q).map (·.column) <|> (xml? schema q).map (·.column)
  return (c.name,c.type.base)

private def missing (schema sql : String) : Option Name := do
  let .query q ← (Advanced.parse sql).toOption | none
  if (notation? schema q).isSome then return "order"
  (range? schema q).map (·.name) <|> (search? schema q).map (·.raw)

#guard projected empty "SELECT array_cat(ARRAY[1],ARRAY[[2],[3]]) AS a" == some ("a",.array .int32)
#guard projected empty "SELECT array_replace(ARRAY['a','b'],'a',NULL)" == some ("array_replace",.array .text)
#guard projected empty "SELECT array_replace(ARRAY[1],2,NULL)" == some ("array_replace",.array .int32)
#guard projected empty "SELECT to_json(timestamp 'Infinity')" == some ("to_json",.json)
#guard projected empty "SELECT * FROM array_cat(ARRAY[1],ARRAY[2]) AS f(v)" == some ("v",.array .int32)
#guard (projected empty "SELECT array_cat(ARRAY[1],ARRAY['a'])").isNone
#guard (projected empty "SELECT array_replace(ARRAY[1],'bad',2)").isNone
#guard (projected empty "SELECT to_json('x')").isNone
#guard (projected empty "SELECT public.to_json(1)").isNone
#guard (projected reg "SELECT to_json(date '2001-01-01')").isNone
#guard (projected empty "SELECT to_json(1) LIMIT 1").isNone

#guard missing empty "SELECT * FROM f(x=>1,x=>2)" == some "order"
#guard missing empty "SELECT * FROM f(x:=1,2)" == some "order"
#guard (missing empty "SELECT * FROM f(1,x=>2)").isNone
#guard (missing empty "SELECT * FROM missing_function(1)").isNone
#guard missing reg "SELECT * FROM missing_function(1)" == some "missing_function"
#guard missing reg "SELECT * FROM f(a=>1,b=>2)" == some "f"
#guard missing reg "SELECT * FROM f('hello') AS r(a int,b text)" == some "f"
#guard missing reg "SELECT * FROM (VALUES(1)) v(i), f(i,2)" == some "f"
#guard (missing reg "SELECT * FROM f(ROW(1,2))").isNone
#guard (missing reg "SELECT * FROM generate_series(1,2)").isNone
#guard (missing reg "SELECT * FROM other.f(1)").isNone

#guard missing search "SELECT ts_lexize('missing_dict','a')" == some "missing_dict"
#guard missing search "SELECT to_tsquery('unknown_config','a')" == some "unknown_config"
#guard (missing search "SELECT ts_lexize('english_stem','a')").isNone
#guard (missing search "SELECT ts_lexize('1234','a')").isNone
#guard (missing empty "SELECT ts_lexize('unknown_dict','a')").isNone
#guard projected xml "SELECT xml 'text<a/>' IS DOCUMENT" == some ("?column?",.bool)
#guard projected xml "SELECT xmlroot(xml '<d/>', version no value)" == some ("xmlroot",.catalogAtom .xml)
#guard projected xml "SELECT xpath_exists('//a','<a/>'::xml)" == some ("xpath_exists",.bool)
#guard projected xml "SELECT xmlserialize(content 'x<a/>' AS text)" == some ("xmlserialize",.text)
#guard (projected xml "SELECT xml '<a></b>'").isNone
#guard (projected xml "SELECT 'x'::custom.xml").isNone
#guard (projected empty "SELECT xml 'abc' IS DOCUMENT").isNone

end SQLean.Tests.StockCalls

namespace SQLean.Tests.StockScalarInputs

private def analysis (sql : String) : String := Id.run do
  let .ok (.query q) := Advanced.parse sql | return "parse"
  let some result := InitialCatalog.StockCalls.evaluate q | return "outside"
  match result with
  | .error code => return code
  | .ok fields => return String.intercalate "," (fields.map fun (n,t) => n ++ "=" ++ toString t)

-- Input conversion precedes filtering. A numeric OID is not a lookup.
#guard analysis "SELECT ts_lexize('not_installed',NULL) WHERE false" == "42704"
#guard analysis "SELECT ts_lexize('public.simple','word')" == "42704"
#guard analysis "SELECT ts_lexize('pg_catalog.simple','hello')" == "ts_lexize=1009"
#guard analysis "SELECT ts_lexize('english_stem','hello')" == "ts_lexize=1009"
#guard analysis "SELECT ts_lexize('2345','hello')" == "ts_lexize=1009"
#guard analysis "SELECT nextval('public.pg_class')" == "42P01"
#guard analysis "SELECT setval('pg_temp.k',2)" == "42P01"
#guard analysis "SELECT nextval('pg_type'),pg_catalog.setval('pg_type',2,false)" == "nextval=20,setval=20"
#guard analysis "SELECT setval('4294967295','1')" == "setval=20"
#guard analysis "SELECT nextval('012')" == "outside"
#guard analysis "SELECT nextval('4294967296')" == "outside"
#guard analysis "SELECT public.nextval('pg_class')" == "outside"
#guard analysis "SELECT nextval('missing') FROM missing" == "outside"
#guard analysis "SELECT setval('no_relation','bad_int')" == "42P01"
#guard analysis "SELECT setval('pg_class','bad_int')" == "22P02"
-- A nested argument fails before the outer call can convert its constants.
#guard analysis "SELECT setval('no_relation',ts_lexize('no_dict','x'))" == "42704"
#guard analysis "SELECT lo_create(1),lo_create(2147483648),lo_create(4294967295)" ==
  "lo_create=26,lo_create=26,lo_create=26"

-- The lookup functions take text. Analyze the call without evaluating it.
#guard analysis "SELECT to_regclass('no_relation'),to_regtype('no_type')" ==
  "to_regclass=2205,to_regtype=2206"
#guard analysis "SELECT to_regnamespace('ns') AS n, to_regprocedure('proc()') IS NULL" ==
  "n=4089,?column?=16"
#guard analysis "SELECT pg_has_role('a','b')" == "pg_has_role=16"
#guard analysis "SELECT pg_has_role('a',2,3,4)" == "42883"
#guard analysis "SELECT has_table_privilege('a' COLLATE \"C\",'b','Z')" == "has_table_privilege=16"
#guard analysis "SELECT current_user,has_database_privilege(current_database(),'TEMP')" ==
  "current_user=19,has_database_privilege=16"
#guard analysis "SELECT pg_char_to_encoding(current_setting('client_encoding'))" == "pg_char_to_encoding=23"
#guard analysis "SELECT current_schemas(true)=ARRAY['pg_catalog','public']::name[]" == "?column?=16"
#guard analysis "SELECT pg_my_temp_schema()=0 AND ARRAY['int4'::regtype::oid]=ARRAY[23]::oid[]" ==
  "?column?=16"
#guard analysis "SELECT json_build_object('ok',EXISTS(SELECT FROM pg_extension),'db',current_database())" ==
  "json_build_object=114"
#guard analysis "SELECT to_regprocedure('missing()') IS NULL AND NOT EXISTS (TABLE missing)" == "42P01"
#guard analysis "SELECT has_schema_privilege('public','USAGE') AND (SELECT 1 FROM pg_class)" == "outside"
#guard analysis "SELECT 1, 2" == "outside"

end SQLean.Tests.StockScalarInputs
