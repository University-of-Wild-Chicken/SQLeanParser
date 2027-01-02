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

private def firing (steps : String) :=
  "CREATE FUNCTION tr() RETURNS trigger LANGUAGE plpgsql AS $$ DECLARE a text[]; BEGIN " ++
    steps ++ " RETURN NEW; END;$$"

#guard outcome (firing "a:=array_append(a,new);") == some "postgresql.42883"
#guard outcome (firing "a:=pg_catalog.array_append(a,tg_relid::regclass);") == some "postgresql.42883"
#guard outcome (firing "a:=array_append(a,new::text);") == some "00000"
#guard outcome (firing "IF tg_op='INSERT' THEN RETURN NEW; END IF; a:=array_append(a,old);") ==
  some "00000"
#guard (outcome (firing "a:=array_append(a,unknown_arg); a:=array_append(a,old);")).isNone

end SQLean.Tests.PLFirstFailure
