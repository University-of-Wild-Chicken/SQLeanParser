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
#guard outcome (protectedCall "others THEN RETURN 1/(length(sqlstate)-5)") == some "postgresql.22012"
#guard (outcome (protectedCall "others THEN RETURN 1/(length(sqlstate)-4)")).isNone
#guard (outcome (protectedCall "others THEN RETURN 1/(length(sqlstate)-6)")).isNone
#guard (outcome (protectedCall "others THEN RETURN 1/(length(sqlerrm)-5)")).isNone

#guard outcome (protectedCall "others THEN RETURN 1/1") == some "00000"
#guard outcome (protectedCall "undefined_function THEN RETURN missing_again(2); WHEN others THEN RETURN 9") ==
  some "postgresql.42883"
#guard outcome (protectedCall "others THEN RAISE EXCEPTION 'failed'") == some "postgresql.P0001"
#guard outcome (protectedCall "others THEN RAISE NOTICE 'here'; RAISE") == some "postgresql.42883"
#guard (outcome (protectedCall "others THEN RETURN test_first(2)")).isNone
#guard outcome (protectedCall "others THEN RETURN 2147483648/0") == some "postgresql.22012"
#guard outcome (protectedCall "others THEN RETURN 9223372036854775807/0") == some "postgresql.22012"
#guard (outcome (protectedCall "others THEN RETURN 9223372036854775808/0")).isNone
#guard (outcome (protectedCall "others THEN RAISE EXCEPTION 'failed' USING ERRCODE = '22012'")).isNone

private def nested (arms : String) :=
  protectedCall ("others THEN BEGIN RETURN 1/0; EXCEPTION WHEN " ++ arms ++ "; END")

#guard outcome (nested "division_by_zero THEN RETURN 6") == some "00000"
#guard outcome (nested "others THEN RETURN 6") == some "00000"
#guard outcome (nested "undefined_function THEN RAISE; WHEN SQLSTATE '22000' THEN RETURN 6") == some "00000"
#guard (outcome (nested "undefined_function THEN RETURN 6")).isNone
#guard (outcome (nested "division_by_zero THEN RAISE; WHEN others THEN RETURN 6")).isNone
#guard (outcome (nested "others THEN RETURN 2147483648")).isNone

private def beforeCall (steps arms : String) :=
  "CREATE FUNCTION test_first() RETURNS int LANGUAGE plpgsql AS $$ BEGIN " ++
    steps ++ " EXCEPTION WHEN " ++ arms ++ "; END $$"

private def division := "PERFORM 1/0; PERFORM missing(1); RETURN 0;"
#guard outcome (beforeCall division "undefined_function THEN RAISE") == some "postgresql.22012"
#guard outcome (beforeCall division "division_by_zero THEN RETURN 4") == some "00000"
#guard outcome (beforeCall "RETURN 8; PERFORM missing(1);" "others THEN RAISE") == some "00000"
#guard (outcome (beforeCall "PERFORM 2/1; PERFORM missing(1); RETURN 0;" "others THEN RAISE")).isNone
#guard outcome (beforeCall "PERFORM missing(1/0); RETURN 0;" "others THEN RAISE") == some "postgresql.42883"
#guard outcome (beforeCall "PERFORM public.missing(1); RETURN 0;" "others THEN RAISE") == some "postgresql.42883"
#guard (outcome (beforeCall "PERFORM missing(2147483648/0); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM abs(1/0); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM int4(1/0); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM test_first(1/0); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM public.test_first(1); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM other.missing(1); RETURN 0;" "others THEN RAISE")).isNone
#guard (outcome (beforeCall "PERFORM missing(1/0); RETURN 0;" "division_by_zero THEN RAISE")).isNone

private def enclosing (inner outer : String) :=
  beforeCall ("BEGIN PERFORM missing(1); RETURN 0; EXCEPTION WHEN " ++ inner ++ "; END;") outer

#guard outcome (enclosing "others THEN RAISE" "others THEN RETURN 3") == some "00000"
#guard outcome (enclosing "SQLSTATE '42000' THEN RAISE" "undefined_function THEN RETURN 3") == some "00000"
#guard (outcome (enclosing "others THEN RAISE" "division_by_zero THEN RETURN 3")).isNone
#guard (outcome (enclosing "others THEN RETURN 1; WHEN undefined_function THEN RAISE"
    "others THEN RETURN 3")).isNone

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
#guard outcome (firing ("IF new.i=2 THEN " ++ bad ++ " END IF;")) == some "postgresql.42883"
#guard outcome (firing ("IF new.i<>2 THEN " ++ bad ++ " END IF;")) == some "00000"
#guard (outcome (firing ("IF new.i=2147483648 THEN " ++ bad ++ " END IF;"))).isNone
#guard (outcome (firing ("IF new.other=2 THEN " ++ bad ++ " END IF;"))).isNone
#guard (outcome (firing ("IF old.i=2 THEN " ++ bad ++ " END IF;"))).isNone
#guard outcome (firing ("IF new.i=1 THEN " ++ bad ++ " END IF;")) == some "00000"

private def extra (declaration steps : String) :=
  (firing steps).replace "a text[];" ("a text[]; " ++ declaration)

#guard outcome (extra "b text[];" "a:=array_append(b,new);") == some "postgresql.42883"
#guard outcome (extra "b text;" "b:=array_append(a,new);") == some "postgresql.42883"
#guard (outcome (extra "b text[];" "a:=array_append(b,new::text);")).isNone
#guard (outcome (extra "b text;" "a:=array_append(b,new);")).isNone

private def testOp := "IF tg_op='INSERT' THEN " ++ bad ++ " END IF;"
private def localCast := "a:=array_append(a,tg_relid::regclass);"
#guard outcome (extra "tg_op text;" testOp) == some "00000"
#guard outcome (extra "tg_relid text;" localCast) == some "postgresql.42883"
#guard (outcome (extra "tg_op text := 'INSERT';" testOp)).isNone
#guard (outcome (extra "tg_relid text := 'not_there';" localCast)).isNone
#guard (outcome (extra "tg_op text;" ("tg_op:='INSERT'; " ++ testOp))).isNone
#guard (outcome (extra "tg_op text; tg_relid text;" testOp)).isNone
#guard (outcome (extra "tg_op text;" (testOp ++ bad))).isNone

private def missingField := "a:=array_append(a,new.no_such_field);"
private def missingAppend := "a:=public.array_append(a,new);"
#guard outcome (firing missingAppend) == some "postgresql.42883"
#guard outcome (firing "a:=other.array_append(a,old);") == some "postgresql.3F000"
#guard outcome (firing "a:=array_append(a,public.format('%s',new));") == some "postgresql.42883"
#guard outcome (firing "a:=array_append(a,tg_relid::public.regclass);") == some "postgresql.42704"
#guard outcome (firing "a:=array_append(a,new::public.text);") == some "postgresql.42704"
#guard outcome (firing (missingField ++ " PERFORM 1/0;")) == some "postgresql.42703"
#guard outcome (firing ("PERFORM 1/0; " ++ missingField)) == some "postgresql.22012"
#guard outcome (firing ("RETURN NEW; " ++ missingField)) == some "00000"
#guard outcome (firing ("IF tg_op='DELETE' THEN " ++ missingField ++ " END IF;")) == some "00000"
#guard outcome (firing ("IF new.i=1 THEN " ++ missingField ++ " END IF;")) == some "00000"
#guard (outcome (firing "a:=array_append(a,new.i);")).isNone
#guard (outcome (firing "a:=array_append(a,new.ctid);")).isNone
#guard (outcome (firing "a:=array_append(a,new::public.probe);")).isNone
#guard (outcome (firing "a:=information_schema.array_append(a,new);")).isNone
#guard (outcome (firing "a:=pg_temp.array_append(a,new);")).isNone
#guard (outcome (firing "a:=other.array_append(a,new.no_such_field);")).isNone
#guard (outcome (extra "no_such_field text;" missingField)).isNone
#guard (outcome (extra "new text;" missingField)).isNone
#guard (outcome ((firing missingAppend).replace "tr()" "array_append()")).isNone

end SQLean.Tests.PLFirstFailure
