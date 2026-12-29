-- row-column
DO $$ DECLARE r probe_source%ROWTYPE; BEGIN r.id := 1; ASSERT r.id = 1; END $$;
-- row-column-qualified
DO $$ DECLARE r public.probe_source%ROWTYPE; BEGIN r.tag := 'one'; ASSERT r.tag = 'one'; END $$;
-- array-scalar
DO $$ DECLARE a int[]; BEGIN a[2] := 3; ASSERT a[2] = 3; END $$;
-- array-slice
DO $$ DECLARE a int[]; BEGIN a[1:2] := ARRAY[4,5]; ASSERT a[2] = 5; END $$;
-- array-row
DO $$ DECLARE a probe_source[]; BEGIN a[1] := ROW(6, 'six'); ASSERT a[1].id = 6; END $$;
-- array-row-qualified
DO $$ DECLARE a public.probe_source[]; BEGIN a[1] := ROW(7, 'seven'); ASSERT a[1].tag = 'seven'; END $$;
-- array-row-value
DO $$ DECLARE a probe_source[]; x probe_source%ROWTYPE; BEGIN x.id := 8; a[1] := x; ASSERT a[1].id = 8; END $$;
-- array-row-value-qualified
DO $$ DECLARE a public.probe_source[]; x public.probe_source%ROWTYPE; BEGIN x.tag := 'nine'; a[1] := x; ASSERT a[1].tag = 'nine'; END $$;
-- field-integer
DO $$ DECLARE a probe_source[]; BEGIN a[1].id := 10; ASSERT a[1].id = 10; END $$;
-- field-text
DO $$ DECLARE a probe_source[]; BEGIN a[1].tag := 'eleven'; ASSERT a[1].tag = 'eleven'; END $$;
-- field-qualified
DO $$ DECLARE a public.probe_source[]; BEGIN a[1].id := 12; ASSERT a[1].id = 12; END $$;
-- field-equals
DO $$ DECLARE a public.probe_source[]; BEGIN a[1].tag = 'thirteen'; ASSERT a[1].tag = 'thirteen'; END $$;
-- field-quoted
DO $$ DECLARE "A" public.probe_source[]; BEGIN "A"[1]."id" := 14; ASSERT "A"[1]."id" = 14; END $$;
-- field-offset
DO $$ DECLARE a probe_source[]; i int := 1; BEGIN a[i + 1].id := 15; ASSERT a[2].id = 15; END $$;
-- field-zero
DO $$ DECLARE a probe_source[]; BEGIN a[0].id := 16; ASSERT a[0].id = 16; END $$;
-- field-negative
DO $$ DECLARE a probe_source[]; BEGIN a[-1].id := 17; ASSERT a[-1].id = 17; END $$;
-- field-pair
DO $$ DECLARE a probe_source[]; BEGIN a[1].id := 18; a[1].tag := 'kept'; ASSERT a[1].id = 18 AND a[1].tag = 'kept'; END $$;
-- field-replace
DO $$ DECLARE a probe_source[]; BEGIN a[1] := ROW(0,'kept'); a[1].id := 19; ASSERT a[1].id = 19 AND a[1].tag = 'kept'; END $$;
-- field-null
DO $$ DECLARE a probe_source[]; BEGIN a[1] := ROW(0,'kept'); a[1].id := NULL; ASSERT a[1].id IS NULL AND a[1].tag = 'kept'; END $$;
-- field-loop
DO $$ DECLARE a probe_source[]; BEGIN FOR i IN 1..2 LOOP a[i].id := i; END LOOP; ASSERT a[1].id = 1 AND a[2].id = 2; END $$;
