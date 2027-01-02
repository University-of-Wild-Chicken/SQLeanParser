import SQLean.PLpgSQL.Initial

namespace SQLean.Tests.PLFirstFailure
open Advanced PLpgSQL

private def outcome (src : String) : Option String := do
  let stmt ← (Advanced.parse src).toOption
  match ← Initial.decide? stmt "function_signature" with
  | .ok _ => return "00000"
  | .error issue => return issue.code

private def protectedCall (arms : String) :=
  "CREATE FUNCTION test_first() RETURNS int LANGUAGE plpgsql AS $$ " ++
    "BEGIN PERFORM missing(1); RETURN 0; EXCEPTION WHEN " ++ arms ++ "; END $$"

#guard outcome (protectedCall "division_by_zero THEN RETURN 9") == some "postgresql.42883"
#guard outcome (protectedCall "others THEN RAISE") == some "postgresql.42883"
#guard outcome (protectedCall "undefined_function THEN RETURN 1/0; WHEN others THEN RETURN 4") ==
  some "postgresql.22012"
#guard outcome (protectedCall "others THEN PERFORM 1/0; RETURN 7") == some "postgresql.22012"
#guard outcome (protectedCall "others THEN RETURN 4; WHEN undefined_function THEN RETURN 1/0") ==
  some "00000"
#guard (outcome (protectedCall "others THEN RETURN 1/(length(sqlstate)-5)")).isNone

#guard outcome (protectedCall "others THEN RETURN 1/1") == some "00000"
#guard outcome (protectedCall "undefined_function THEN RETURN missing_again(2); WHEN others THEN RETURN 9") ==
  some "postgresql.42883"
#guard outcome (protectedCall "others THEN RAISE EXCEPTION 'failed'") == some "postgresql.P0001"
#guard outcome (protectedCall "others THEN RAISE NOTICE 'here'; RAISE") == some "postgresql.42883"
#guard (outcome (protectedCall "others THEN RETURN test_first(2)")).isNone
#guard (outcome (protectedCall "others THEN RETURN 2147483648/0")).isNone
#guard (outcome (protectedCall "others THEN RAISE EXCEPTION 'failed' USING ERRCODE = '22012'")).isNone
#guard (outcome (protectedCall "others THEN BEGIN RETURN 1/0; EXCEPTION WHEN others THEN RETURN 6; END")).isNone

private def beforeCall (steps arms : String) :=
  "CREATE FUNCTION test_first() RETURNS int LANGUAGE plpgsql AS $$ BEGIN " ++
    steps ++ " EXCEPTION WHEN " ++ arms ++ "; END $$"

private def division := "PERFORM 1/0; PERFORM missing(1); RETURN 0;"
#guard outcome (beforeCall division "undefined_function THEN RAISE") == some "postgresql.22012"
#guard outcome (beforeCall division "division_by_zero THEN RETURN 4") == some "00000"
#guard outcome (beforeCall "RETURN 8; PERFORM missing(1);" "others THEN RAISE") == some "00000"
#guard (outcome (beforeCall "PERFORM 2/1; PERFORM missing(1); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM missing(1/0); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM public.missing(1); RETURN 0;" "others THEN RAISE")).isNone

private def firing (steps : String) :=
  "CREATE FUNCTION tr() RETURNS trigger LANGUAGE plpgsql AS $$ DECLARE a text[]; BEGIN " ++
    steps ++ " RETURN NEW; END;$$"

#guard outcome (firing "a:=array_append(a,new);") == some "postgresql.42883"
#guard outcome (firing "a:=pg_catalog.array_append(a,tg_relid::regclass);") == some "postgresql.42883"
#guard outcome (firing "a:=array_append(a,new::text);") == some "00000"
#guard outcome (firing "IF tg_op='INSERT' THEN RETURN NEW; END IF; a:=array_append(a,old);") ==
  some "00000"
#guard (outcome (firing "a:=array_append(a,unknown_arg); a:=array_append(a,old);")).isNone

private def bad := "a:=array_append(a,new);"
#guard outcome (firing ("PERFORM 1/0; " ++ bad)) == some "postgresql.22012"
#guard outcome (firing ("IF tg_op='INSERT' THEN PERFORM 1/0; END IF; " ++ bad)) ==
  some "postgresql.22012"
#guard outcome (firing ("IF false THEN PERFORM 1/0; END IF; " ++ bad)) == some "postgresql.42883"
#guard outcome (firing (bad ++ " PERFORM 1/0;")) == some "postgresql.42883"
#guard (outcome (firing ("PERFORM 2/1; " ++ bad))).isNone
#guard (outcome (firing ("IF new.i=1 THEN " ++ bad ++ " END IF;"))).isNone

private def extra (declaration steps : String) :=
  (firing steps).replace "a text[];" ("a text[]; " ++ declaration)

#guard outcome (extra "b text[];" "a:=array_append(b,new);") == some "postgresql.42883"
#guard outcome (extra "b text;" "b:=array_append(a,new);") == some "postgresql.42883"
#guard (outcome (extra "b text[];" "a:=array_append(b,new::text);")).isNone
#guard (outcome (extra "b text;" "a:=array_append(b,new);")).isNone
#guard (outcome (extra "tg_op text;" ("IF tg_op='INSERT' THEN " ++ bad ++ " END IF;"))).isNone

end SQLean.Tests.PLFirstFailure
