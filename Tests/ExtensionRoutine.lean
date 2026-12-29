import SQLean.InitialCatalog.ExtensionRoutine
import SQLean.AdvancedParser

namespace SQLean.Tests.ExtensionRoutine
open InitialCatalog.ExtensionRoutine

private def status (sql : String) : Option (String × Option Name) := do
  let .ok (.routineDeclaration d) := Advanced.parse ("CREATE FUNCTION " ++ sql) | none
  let p ← check? d
  match p.decision with
  | .reject code .. => return (code,none)
  | .accept v => return ("00000",LanguageRoutineContract.shellResult? v.registration.before d)

private def success := some (("00000",none) : String × Option Name)
private def library := " AS '$libdir/fuzzystrmatch', 'dmetaphone' LANGUAGE C"
private def input := " AS '$libdir/hstore', 'hstore_in' LANGUAGE C"

#guard status ("public.phones(text) RETURNS text" ++ library) == success
#guard status ("phones(missing_type) RETURNS text" ++ library) == some ("42704",none)
#guard status ("phones(cstring) RETURNS absent_type" ++ input) == some ("00000",some "absent_type")
#guard status ("phones(absent_type) RETURNS absent_type" ++ input) == some ("42704",none)
#guard status ("phones(text DEFAULT 'ok') RETURNS text" ++ library) == success
#guard status ("phones(bigint DEFAULT NULL) RETURNS text" ++ library) == success
#guard status ("phones(oid DEFAULT 0) RETURNS text" ++ library) == success
#guard status ("phones(int) RETURNS internal" ++ library) == some ("42P13",none)
#guard status "public.format_flag(bool) RETURNS text AS 'booltext' LANGUAGE internal" == success
#guard status "public.format_flag(bool) RETURNS missing_type AS 'booltext' LANGUAGE internal" ==
  some ("00000",some "missing_type")
#guard status "public.format_flag(bool) RETURNS SETOF missing_type AS 'booltext' LANGUAGE internal" ==
  some ("00000",some "missing_type")
#guard status "public.format_flag(bool) RETURNS pg_catalog.missing_type AS 'booltext' LANGUAGE internal" == none
#guard status "public.format_flag(text, OUT arg int) RETURNS missing_type AS 'booltext' LANGUAGE internal" ==
  some ("42P13",none)
#guard status "bad(int4) RETURNS internal AS 'array_agg_transfn' LANGUAGE internal" ==
  some ("42P13",none)
#guard status "stock_accumulate(internal) RETURNS internal AS 'array_agg_transfn' LANGUAGE internal" == success
#guard status ("other.phones(text) RETURNS text" ++ library) == none
#guard status ("pg_catalog.gen_random_uuid() RETURNS uuid" ++ library) == none
#guard status "unknown_link(text) RETURNS text AS '$libdir/fuzzystrmatch','unknown_entry' LANGUAGE C" == none
#guard status "unknown_module(text) RETURNS text AS '$libdir/other','dmetaphone' LANGUAGE C" == none
#guard status "unknown_internal(text) RETURNS text AS 'not_a_builtin' LANGUAGE internal" == none

end SQLean.Tests.ExtensionRoutine
