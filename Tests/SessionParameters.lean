import SQLean.InitialCatalog.SessionParameters
import SQLean.AdvancedParser

namespace SQLean.Tests.SessionParameters
open InitialCatalog.SessionParameters

private def decision (sql : String) (env : SelectContract.ParameterEnv := []) :
    Option (String × List Nat × List Nat) := do
  let .ok (.query q) := Advanced.parse sql | none
  let cert ← check? q env
  match cert.result with
  | .ok desc => return ("00000",desc.types,desc.fields.map (·.typeOid))
  | .error code => return (code,[],[])

private def sample (suffix : String) := decision ("SELECT pg_my_temp_schema(), " ++ suffix)
private def yes (types outputs : List Nat) := some ("00000",types,26::outputs)
private def no (s : String) : Option (String × List Nat × List Nat) := some (s,[],[])

#guard sample "current_schemas($1)" == yes [16] [1003]
#guard sample "pg_catalog.current_setting($2, $1)" == yes [16,25] [25]
#guard sample "has_database_privilege($1,$2,$3)" == yes [19,25,25] [16]
#guard sample "pg_has_role($1,$2,$3)" == yes [19,19,25] [16]
#guard sample "current_schemas($1::bool), $1" == yes [16] [1003,16]
#guard sample "current_schemas($1) = $2" == yes [16,1003] [16]
#guard sample "current_setting($2) WHERE pg_my_temp_schema()=$1 LIMIT $3" == yes [26,25,20] [25]
#guard sample "current_setting($2,$1) OFFSET $3 LIMIT $4" == yes [16,25,20,20] [25]
#guard sample "current_setting($1) WHERE $1 IS NULL" == yes [25] [25]
#guard sample "current_setting($1) LIMIT pg_my_temp_schema()" == yes [25] [25]
#guard sample "current_setting($1) LIMIT $1::int" == yes [25] [25]
#guard sample "current_schemas($2) ORDER BY $1::boolean" == yes [16,16] [1003]
#guard sample "current_schemas($1) ORDER BY FALSE" == no "42601"
#guard sample "current_schemas($1)='bad'" == no "22P02"
#guard sample "current_setting($1,$1)" == no "42P08"
#guard sample "$1, current_schemas($1)" == no "42P08"
#guard sample "current_setting($1), current_schemas($1)" == no "42883"
#guard sample "current_schemas($2)" == no "42P18"
#guard sample "current_schemas($2) ORDER BY 3" == no "42P10"
#guard sample "current_schemas($0)" == no "42P02"
#guard sample "current_schemas($1) LIMIT $1" == no "42804"
#guard sample "current_setting($1) WHERE $1" == no "42804"
#guard sample "current_schemas(true) WHERE $1 IS NULL" == no "42P18"
#guard sample "current_schemas(true) WHERE $1 IS NULL AND $1=0" == no "42P08"
#guard sample "current_schemas($1) WHERE $1=1" == no "42883"
#guard decision "SELECT current_schemas($1)" [⟨1,⟨.text,[]⟩,true⟩] == no "42883"
#guard (decision "SELECT current_schemas($1)" [⟨2,⟨.bool,[]⟩,false⟩]).isNone
#guard (sample "current_schemas($1) FROM pg_class").isNone
#guard (sample "current_schemas(true)").isNone
#guard (sample "nonstock.current_schemas($1)").isNone
#guard (sample "current_schemas($1) ORDER BY 2 USING <").isNone
#guard (decision "SELECT $1").isNone

-- An uncast ARRAY of unknowns defaults to text before the operator is
-- resolved. An explicitly typed constructor constrains the elements.
#guard sample "current_schemas($1) @> ARRAY['pg_catalog'::name]" == yes [16] [16]
#guard sample "current_schemas($1) @> ARRAY['pg_catalog']" == no "42883"
#guard sample "current_schemas($1) <@ ARRAY[current_user,'user']" == yes [16] [16]
#guard sample "current_schemas($1) = ARRAY[current_database()]" == yes [16] [16]
#guard sample "current_schemas($1) && ARRAY['a',NULL]::name[]" == yes [16] [16]
#guard sample "current_schemas($2) <@ $1" == yes [1003,16] [16]
#guard sample "current_schemas($2) <@ $2::name[]" == no "42846"
#guard sample "current_schemas($2) @> ARRAY['a']" == no "42883"
#guard sample "current_schemas(true) @> $2" == no "42P18"
#guard sample "current_schemas($1) @> 'not-an-array'" == no "22P02"
#guard sample "ARRAY[$1,'x']::name[] <@ current_schemas($2)" == yes [19,16] [16]
#guard sample "ARRAY[]::name[] <@ current_schemas($1)" == yes [16] [16]
#guard sample "current_schemas($1) @> ARRAY[]" == no "42P18"
#guard sample "current_schemas($1) @> ARRAY[true,1]" == no "42804"
#guard sample "ARRAY[$1,current_user], ARRAY['x'::text,current_user]" == yes [19] [1003,1009]
#guard sample "ARRAY[$1,true], ARRAY[$2,1], ARRAY[$3,pg_my_temp_schema()]" ==
  yes [16,23,26] [1000,1007,1028]
#guard sample "ARRAY[$1,1::bigint] @> $2" == yes [20,1016] [16]
#guard sample "pg_collation_for(current_schemas($1))" == yes [16] [25]
#guard sample "COLLATION FOR (current_setting($1))" == yes [25] [25]
#guard sample "pg_collation_for($1), current_schemas($1)" == no "42P08"
#guard (sample "other.pg_collation_for(current_schemas($1))").isNone
#guard (sample "current_schemas($1) @> ARRAY[other.lookup()]").isNone

#guard sample "ARRAY[$1]::oid[] @> $2" == yes [26,1028] [16]
#guard sample "ARRAY[ARRAY[$1], ARRAY[$2]]::name[]" == yes [19,19] [1003]
#guard sample "ARRAY[ARRAY[$1], $1]::bigint[]" == no "42846"
#guard sample "ARRAY[ARRAY[1], $1]" == yes [1007] [1007]
#guard sample "ARRAY[ARRAY[1], ARRAY[true]], $1" == no "42846"
#guard sample "ARRAY[$1, ARRAY[1], 1]" == no "42804"
#guard sample "ARRAY[ARRAY[1], ARRAY[$1::bigint]]" == yes [20] [1016]
#guard sample "ARRAY[$1]::text" == yes [25] [25]
#guard sample "ARRAY[$1]::int" == no "42846"
#guard sample "$1 @> current_user" == no "42725"
#guard sample "current_user @> $1" == no "42883"
#guard sample "current_user <@ $1" == no "42725"
#guard sample "$1 && $2" == no "42725"
#guard sample "$1 && current_user" == no "42883"
#guard sample "ARRAY[true]::oid[], $1" == no "42846"
#guard (sample "ARRAY[$1]::private.oid[]").isNone

-- Clause-only session calls still use the full ordered parameter and
-- descriptor judgment. Target defaults follow WHERE, ORDER, OFFSET and LIMIT.
#guard decision "SELECT 1 WHERE current_setting($1)=$2" == some ("00000",[25,25],[23])
#guard decision "SELECT 1 WHERE current_schemas($1) && ARRAY['pg_catalog']::name[]" ==
  some ("00000",[16],[23])
#guard decision "SELECT $1::name WHERE current_schemas(true) @> ARRAY[$1]" ==
  some ("00000",[19],[19])
#guard decision "SELECT $1 WHERE current_database()=$1" == no "42P08"
#guard decision "SELECT 'x' ORDER BY current_setting($1)" == some ("00000",[25],[25])
#guard decision "SELECT 1 LIMIT pg_my_temp_schema() OFFSET $1" == some ("00000",[20],[23])
#guard decision "SELECT 1 OFFSET pg_my_temp_schema() LIMIT $1" == some ("00000",[20],[23])
#guard decision "SELECT 1 WHERE pg_collation_for($1) IS NULL" == no "42P18"
#guard decision "SELECT 1 WHERE current_schemas($1)" == no "42804"
#guard decision "SELECT 1 ORDER BY current_schemas($1) LIMIT $1" == no "42804"
#guard (decision "SELECT 1 FROM pg_type WHERE current_setting($1)=$2").isNone
#guard (decision "SELECT 1 WHERE other.current_setting($1)=$2").isNone
#guard (decision "SELECT 1 WHERE $1").isNone
#guard (decision "SELECT 1 ORDER BY current_schemas($1) USING <").isNone

#guard decision "SELECT $1 = ANY($2)" == some ("00000",[25,1009],[16])
#guard decision "SELECT $1 <> ALL(current_schemas($2))" == some ("00000",[19,16],[16])
#guard decision "SELECT 1 < SOME($1)" == some ("00000",[1007],[16])
#guard decision "SELECT pg_my_temp_schema() = ANY($1)" == some ("00000",[1028],[16])
#guard decision "SELECT $1 = ANY(ARRAY[$1])" == some ("00000",[25],[16])
#guard decision "SELECT $1 = ANY($1)" == no "42P08"
#guard decision "SELECT $1 = ANY($1::int[])" == no "42P08"
#guard decision "SELECT $1::int = ALL($1)" == no "42809"
#guard decision "SELECT ARRAY[1] = ANY($1)" == no "42704"
#guard decision "SELECT 1 = ANY(current_schemas($1))" == no "42883"
#guard decision "SELECT $1::int = ANY('{bad}')" == no "22P02"
#guard decision "SELECT $1::oid[] && $2" == some ("00000",[1028,1028],[16])
#guard decision "SELECT ARRAY[$1]::bigint[] @> $2" == some ("00000",[20,1016],[16])
#guard decision "SELECT ARRAY[$1]::oid[]" == some ("00000",[26],[1028])
#guard decision "SELECT $1 @> $2" == no "42725"
#guard (decision "SELECT $1 = ANY(SELECT 1)").isNone
#guard (decision "SELECT $1 = ANY(private.f())").isNone
#guard (decision "SELECT $1 = ANY($2::private.ty[])").isNone
#guard (decision "SELECT $1 = ANY($2) FROM other_table").isNone

#guard decision "SELECT pg_collation_for(ARRAY[current_user::text])" == some ("00000",[],[25])
#guard decision "SELECT pg_my_temp_schema() = ANY(ARRAY[1::bigint])" == some ("00000",[],[16])
#guard (decision "SELECT current_user").isNone

private def catalogOid (schema : Option String) (isArray : Bool) : Advanced.DataType :=
  let typeName : Advanced.TypeName := .named schema "oid"
  ⟨if isArray then .array typeName else typeName, []⟩

#guard usesOid [26,23] [1]
#guard !usesOid [26,23] [0,2,3]
#guard usesOid [23,1028] [2]
#guard decision "SELECT $1" [⟨1,catalogOid none false,false⟩] == some ("00000",[26],[26])
#guard decision "SELECT $1 @> $2"
    [⟨1,catalogOid (some "pg_catalog") true,true⟩,⟨2,catalogOid none true,false⟩] ==
  some ("00000",[1028,1028],[16])
#guard decision "SELECT $1 = ANY($2)"
    [⟨1,catalogOid (some "pg_catalog") false,false⟩,⟨2,⟨.array .bigInt,[]⟩,true⟩] ==
  some ("00000",[26,1016],[16])
#guard decision "SELECT $1 && $2"
    [⟨1,catalogOid none true,false⟩,⟨2,⟨.array .text,[]⟩,false⟩] == no "42883"
#guard (decision "SELECT $1" [⟨1,catalogOid (some "app") false,false⟩]).isNone
#guard (decision "SELECT $1" [⟨1,⟨.text,[]⟩,true⟩,⟨2,catalogOid none false,false⟩]).isNone

end SQLean.Tests.SessionParameters
