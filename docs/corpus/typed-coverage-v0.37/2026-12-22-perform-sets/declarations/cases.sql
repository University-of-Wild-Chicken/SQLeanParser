-- row-basic
DO $q$ DECLARE r probe_source%ROWTYPE; BEGIN r.id := 5; ASSERT r.id = 5; END; $q$;
-- row-qualified
DO $q$ DECLARE r public.probe_source%ROWTYPE; BEGIN r.tag := 'label'; ASSERT r.tag = 'label'; END; $q$;
-- row-default-null
DO $q$ DECLARE r pg_type%ROWTYPE DEFAULT NULL; BEGIN ASSERT r.oid IS NULL; END; $q$;
-- row-constant-null
DO $q$ DECLARE r CONSTANT pg_catalog.pg_class%ROWTYPE := NULL; BEGIN ASSERT r.oid IS NULL; END; $q$;
-- row-assignment
DO $q$ DECLARE r probe_source%ROWTYPE := ROW(7, 'seven'); BEGIN ASSERT r.id = 7; END; $q$;
-- row-default-qualified
DO $q$ DECLARE r public.probe_source%ROWTYPE DEFAULT ROW(8, 'eight'); BEGIN ASSERT r.tag = 'eight'; END; $q$;
-- row-equal
DO $q$ DECLARE r probe_source%ROWTYPE = ROW(9, 'nine'); BEGIN ASSERT r.id = 9; END; $q$;
-- row-not-null
DO $q$ DECLARE r probe_source%ROWTYPE NOT NULL := ROW(10, 'ten'); BEGIN ASSERT r.id = 10; END; $q$;
-- row-constant
DO $q$ DECLARE r CONSTANT probe_source%ROWTYPE := ROW(11, 'eleven'); BEGIN ASSERT r.tag = 'eleven'; END; $q$;
-- row-modifiers
DO $q$ DECLARE r CONSTANT public.probe_source%ROWTYPE NOT NULL DEFAULT ROW(12, 'twelve'); BEGIN ASSERT r.id = 12; END; $q$;
-- cursor-basic
DO $q$ DECLARE n integer; c CURSOR(arg integer) FOR VALUES (arg); BEGIN OPEN c(17); FETCH c INTO n; CLOSE c; ASSERT n = 17; END; $q$;
-- cursor-local-type
DO $q$ DECLARE n probe_source.id%TYPE; c CURSOR(arg integer) FOR VALUES (arg); BEGIN OPEN c(18); FETCH c INTO n; CLOSE c; ASSERT n = 18; END; $q$;
-- cursor-argument-local
DO $q$ DECLARE n integer; c CURSOR(arg n%TYPE) FOR VALUES (arg); BEGIN OPEN c(19); FETCH c INTO n; CLOSE c; ASSERT n = 19; END; $q$;
-- cursor-argument-column
DO $q$ DECLARE n integer; c NO SCROLL CURSOR(arg probe_source.id%TYPE) FOR VALUES (arg); BEGIN OPEN c(20); FETCH c INTO n; CLOSE c; ASSERT n = 20; END; $q$;
-- cursor-argument-qualified
DO $q$ DECLARE s text; c SCROLL CURSOR(arg public.probe_source.tag%TYPE) FOR VALUES (arg); BEGIN OPEN c('tag'); FETCH c INTO s; CLOSE c; ASSERT s = 'tag'; END; $q$;
-- cursor-argument-catalog
DO $q$ DECLARE n oid; c CURSOR(arg pg_catalog.pg_class.oid%TYPE) FOR VALUES (arg); BEGIN OPEN c(21); FETCH c INTO n; CLOSE c; ASSERT n = 21; END; $q$;
-- cursor-argument-two
DO $q$ DECLARE n integer; s text; c CURSOR(a n%TYPE, b probe_source.tag%TYPE) FOR VALUES (a,b); BEGIN OPEN c(22,'seen'); FETCH c INTO n,s; CLOSE c; ASSERT n = 22 AND s = 'seen'; END; $q$;
-- cursor-argument-row
DO $q$ DECLARE n integer; v probe_source%ROWTYPE; c CURSOR(arg probe_source%ROWTYPE) FOR SELECT arg.id; BEGIN v.id := 23; OPEN c(v); FETCH c INTO n; CLOSE c; ASSERT n = 23; END; $q$;
-- cursor-argument-row-qualified
DO $q$ DECLARE s text; v probe_source%ROWTYPE; c CURSOR(arg public.probe_source%ROWTYPE) IS SELECT arg.tag; BEGIN v.tag := 'kept'; OPEN c(v); FETCH c INTO s; CLOSE c; ASSERT s = 'kept'; END; $q$;
-- cursor-argument-loop
DO $q$ DECLARE n integer := 0; c CURSOR(arg n%TYPE) FOR SELECT arg AS x; BEGIN FOR rec IN c(24) LOOP n := rec.x; END LOOP; ASSERT n = 24; END; $q$;
