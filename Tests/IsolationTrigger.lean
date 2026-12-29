import SQLean.PLpgSQL.IsolationTrigger

namespace SQLean.Tests.IsolationTrigger
open PLpgSQL.IsolationTrigger

private def entries (sql : String) : Nat := Id.run do
  let .ok (.routine r) := Advanced.parse sql | return 99
  let some c := check? sql r | return 0
  return c.plan.sites.length

private def logging := "CREATE FUNCTION log_row() RETURNS trigger LANGUAGE plpgsql AS $$
  BEGIN OLD.b := OLD.b || ' changed'; INSERT INTO triglog SELECT OLD.*; RETURN OLD; END $$"

private def notify := "CREATE FUNCTION show_row() RETURNS trigger LANGUAGE plpgsql AS $$
  DECLARE n text; o text; ret record;
  BEGIN
    IF tg_op = 'INSERT' THEN n := NEW; o := NULL; ret := NEW;
    ELSIF tg_op = 'DELETE' THEN n := NULL; o := OLD; ret := OLD;
    ELSE n := NEW; o := OLD; ret := NEW; END IF;
    IF tg_when = 'AFTER' THEN ret := NULL; END IF;
    RAISE NOTICE '% % % % % %', tg_name, tg_when, tg_level, tg_op, o, n;
    RETURN ret;
  END $$"

#guard entries notify == 6
#guard entries (notify.replace "o := NULL" "o := OLD") == 0
#guard entries (notify.replace "ret := OLD" "ret := NEW") == 0
#guard entries (notify.replace "AFTER" "BEFORE") == 0
#guard entries (notify.replace "o text" "o int") == 0
#guard entries logging == 1
#guard entries (logging.replace "OLD.b" "OLD.a") == 0
#guard entries (logging.replace "OLD.*" "NEW.*") == 0
#guard entries (logging.replace "triglog" "other_log") == 0
#guard entries (logging.replace "RETURN OLD" "RETURN NEW") == 0
#guard entries (logging.replace "trigger" "event_trigger") == 0

end SQLean.Tests.IsolationTrigger
