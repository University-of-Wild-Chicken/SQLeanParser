# PL/pgSQL record loops over mutations

PostgreSQL 16.15 executed **all 54 statements** in this targeted sample. The candidate produced a typed AST for 42. The 12 remaining misses all occur when a record loop reads a mutation that writes composite fields and array elements.

| Context | PostgreSQL 16.15 | Prior typed | Candidate typed |
| --- | ---: | ---: | ---: |
| Standalone SQL | 18/18 | 18/18 | 18/18 |
| PL/pgSQL `RETURN QUERY` | 18/18 | 2/18 | 18/18 |
| PL/pgSQL `FOR r IN … LOOP` | 18/18 | 6/18 | 6/18 |
| Total | 54/54 | 26/54 | 42/54 |

The 18 sources include a read and eight writes, each used directly and inside a CTE. Each of `UPDATE` and `INSERT … ON CONFLICT DO UPDATE` uses four assignment forms. Whole columns pass in all three candidate contexts. Separate field assignments, grouped targets with a row constructor, and grouped targets with a subquery all fail in the loop context, both directly and through a CTE. Both loop read controls pass. This selected matrix measures typed syntax only. It gives no estimate of overall grammar coverage or static validity.

## Example

Case 15 uses a private schema with `CREATE TYPE cell AS (x int)`, `CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])` and one initial row with only `id = 1` supplied.

```sql
CREATE FUNCTION loop_probe() RETURNS TABLE (vx int,vy int) LANGUAGE plpgsql AS $$ DECLARE r record; BEGIN FOR r IN UPDATE dst SET c.x=2, a[1].x=3 RETURNING (c).x AS x,(a[1]).x AS y LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP; END $$
```

PostgreSQL creates the function, and `SELECT * FROM loop_probe()` returns exactly `(2,3)`. Both binaries exit 3 with `typed-unavailable` and `in PL/pgSQL routine body: 1:51: expected =`. The candidate parses the same source as standalone SQL and under `RETURN QUERY`.

## Replay

Run from a project checkout with Python, psycopg 3, and local PostgreSQL 16.15 binaries. Set `PROBE` to this directory and supply the two CLI executables and the PostgreSQL bin directory.

```sh
python3 -B "$PROBE/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output results.json
sha256sum results.json
```

The probe invokes `--postgres-typed` with default parsing and verifies AST equality and canonical stability on replay. All 26 previously typed ASTs and their canonical SQL stayed identical. The probe pins the source and both canonical vectors before starting the disposable socket-only cluster. A non-superuser runs each case in a rollback transaction. The probe invokes each function, checks the output row, checks stored values and array bounds, then verifies restoration of the initial row and removal of the function. All 54 originals and all 68 canonical executions across both binaries passed.

| Artifact | SHA-256 |
| --- | --- |
| Prior executable | `0f4f1617dd371c0a3e83251508eefa85d47e8041743649d72657820422b9fce4` |
| Candidate executable | `30cb70df0792582e410b31be6597b81e5c0819eebe1b4cf610ad5f9c10045215` |
| probe.py | `1aede4c7fb40dc5fe12ecc1167d7c4ea13949b4ec9abcef67aaa731c18a1973c` |
| JSON report with these executables | `dfbe4abce870af89f9ef13defc80685fb1e15f4a7eec52bea3aa49c68b864f4a` |
