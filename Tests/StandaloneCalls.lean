import SQLean.InitialCatalog.StandaloneCalls
import SQLean.AdvancedParser

namespace SQLean.Tests.StandaloneCalls
open InitialCatalog.StandaloneCalls

private def compact := "{\"tables\":[]}"

private def infer (code sql : String) (schema : String := compact) : Option (String × String) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← check? schema code q
  let descriptor := match c.result with
    | .failure state _ => state
    | .composite label relation => label ++ ":" ++ relation
    | .projection columns params =>
      String.intercalate "," ((params.map (fun t => if t == .catalogAtom .regclass then "regclass" else "?")) ++ columns.map (·.name))
  return (c.rule,descriptor)

private def numeric := "SELECT +'2' AS computed"

#guard infer "unknown_string_context" numeric == some ("contextual-literals","computed")
#guard infer "unknown_string_context" "SELECT -'2' AS computed" == some ("contextual-literals","42725")
#guard infer "unknown_string_context" "SELECT +'2' ORDER BY +'x'" == some ("contextual-literals","22P02")
#guard infer "unknown_string_context" "SELECT ('2' COLLATE no_such_schema.x) + 1" ==
  some ("contextual-literals","3F000")
#guard infer "collation_database" "SELECT 'a' COLLATE postgres.pg_catalog.\"C\" AS c" ==
  some ("contextual-literals","c")
#guard infer "collation_environment" "SELECT 'a' COLLATE missing_collation" == some ("collation","42704")

#guard infer "unknown_string_context" "SELECT +'1e308' AS n" == some ("contextual-literals","n")
#guard infer "unknown_string_context" "SELECT +'5e-324' AS n" == some ("contextual-literals","n")
#guard infer "unknown_string_context" "SELECT +'1e-324'" == some ("contextual-literals","22003")
#guard infer "unknown_string_context" "SELECT +'1' WHERE missing" == some ("contextual-literals","42703")
#guard infer "unknown_string_context" "SELECT +'1e309' WHERE missing" == some ("contextual-literals","22003")
#guard infer "collation_environment" "SELECT 'x' COLLATE pg_temp.\"C\"" == some ("contextual-literals","3F000")

#guard infer "pg_scalar_operands" "SELECT && ARRAY[1]" == some ("call-context","42883")
#guard infer "pg_scalar_operands" "SELECT (SELECT ?1)" == some ("child-lookup","42883")
#guard infer "table_function_descriptor" "SELECT * FROM missing_function(1 + 2)" == some ("application","42883")
#guard infer "type_catalog_missing" "SELECT '08'::oid, 'bad'::regtype" == some ("overload","22P02")
#guard infer "type_catalog_missing" "SELECT $1::regclass AS key" == some ("registry","regclass,key")
#guard infer "type_catalog_missing" "SELECT 'ABSENT_ROLE'::regrole" == some ("name-lookup","42704")
#guard infer "literal_input" "SELECT '0/15'::inet + 2::float8" == some ("operator","42883")
#guard infer "backend_void_call" "SELECT pg_advisory_xact_lock($1), $1::boolean" ==
  some ("backend-parameters","42846")
#guard infer "jsonb_subscript" "SELECT ('[1,2]'::jsonb)[1] AS j" == some ("subscripts","j")

#guard infer "system_catalog_snapshot" "SELECT c FROM pg_catalog.pg_class AS c" ==
  some ("catalog-composite","c:pg_class")
#guard infer "system_catalog_snapshot" "SELECT (SELECT t.oid,t.typname FROM pg_type t) FROM pg_class" ==
  some ("catalog-projection","42601")
#guard infer "composite_field" "SELECT (ROW('bad',1)).f1::numeric" == some ("query-scope","XX000")

#guard (infer "function_signature" "SELECT current_database(), unsupported_app((SELECT 42))").isNone
#guard (infer "relation_binding" numeric).isNone
#guard (infer "unknown_string_context" numeric "{}").isNone
#guard (infer "unknown_string_context" numeric "{\"tables\":[{\"name\":\"t\",\"columns\":[]}]}").isNone
#guard (infer "unknown_string_context" numeric "{\"tables\":[],\"rawModeVariables\":[\"x\"]}").isNone
#guard (infer "unknown_string_context" numeric "{\"tables\":[],\"collations\":[]}").isNone
#guard (infer "unknown_string_context" numeric "{\"tables\":[],\"functions\":[]}").isNone

end SQLean.Tests.StandaloneCalls
