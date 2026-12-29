import SQLean.InitialCatalog.SnowballHandler

namespace SQLean.Tests.SnowballHandler
open Advanced InitialCatalog.SnowballHandler

private def registered? (q : String) : Option LanguageRoutineContract.ProcRow := do
  let .ok (.routineDeclaration d) := Advanced.parse q | none
  return (← check? d).row

private def excluded (q : String) : Bool :=
  match Advanced.parse q with
  | .ok (.routineDeclaration d) => (check? d).isNone
  | _ => false

private def initSQL := "CREATE FUNCTION dsnowball_init(INTERNAL) RETURNS INTERNAL AS '$libdir/dict_snowball', 'dsnowball_init' LANGUAGE C STRICT;"
private def lexizeSQL := "CREATE FUNCTION dsnowball_lexize(INTERNAL, INTERNAL, INTERNAL, INTERNAL) RETURNS INTERNAL AS '$libdir/dict_snowball', 'dsnowball_lexize' LANGUAGE C STRICT;"

#guard registered? initSQL == some (Handler.init.projection "dsnowball_init")
#guard registered? lexizeSQL == some (Handler.lexize.projection "dsnowball_lexize")
#guard registered? "CREATE FUNCTION public.\"New Init\"(pg_catalog.internal) RETURNS pg_catalog.internal STRICT LANGUAGE \"c\" AS '$libdir/dict_snowball', 'dsnowball_init';" ==
  some (Handler.init.projection "New Init")
#guard registered? (lexizeSQL.replace "FUNCTION dsnowball_lexize" "FUNCTION public.word_handler") ==
  some (Handler.lexize.projection "word_handler")

-- A SQL name alone cannot stand in for the actual link name.
#guard excluded (initSQL.replace "'dsnowball_init'" "'dsnowball_lexize'")
#guard excluded (initSQL.replace "'dsnowball_init'" "'DSNOWBALL_INIT'")
#guard excluded (initSQL.replace ", 'dsnowball_init'" "")
#guard excluded (initSQL.replace "$libdir/dict_snowball" "other")
#guard excluded (initSQL.replace "FUNCTION dsnowball" "FUNCTION pg_catalog.dsnowball")
#guard excluded (initSQL.replace "FUNCTION dsnowball" "FUNCTION \"Public\".dsnowball")
#guard excluded (initSQL.replace "CREATE FUNCTION" "CREATE OR REPLACE FUNCTION")
#guard excluded (initSQL.replace "LANGUAGE C" "LANGUAGE \"C\"")
#guard excluded (initSQL.replace "STRICT" "STRICT IMMUTABLE")
#guard excluded (initSQL.replace "STRICT" "CALLED ON NULL INPUT")
#guard excluded (initSQL.replace "(INTERNAL)" "(text)")
#guard excluded (initSQL.replace "RETURNS INTERNAL" "RETURNS SETOF INTERNAL")
#guard excluded (lexizeSQL.replace "INTERNAL, INTERNAL," "INTERNAL,")

end SQLean.Tests.SnowballHandler
