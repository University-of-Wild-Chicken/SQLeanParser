# Block-qualified PL/pgSQL loops

PostgreSQL 16.15 created and invoked all 24 functions in this
[comparison](results.json). The candidate parsed 16 typed bodies, up
from eight. All eight remaining failures involve a block label in a
FOR header. Both patterns also occur with a simple SELECT.

Each row below tests four SQL sources. The sources are a SELECT, a
whole-column UPDATE, an UPDATE assigning two fields from a subquery
and an INSERT with ON CONFLICT updating the same fields. Each pair
changes only the presence of the `src.` qualifier. The block label
`<<src>>` stays in both spellings.

| PL/pgSQL use | Native success | Prior typed | Candidate typed |
| --- | ---: | ---: | ---: |
| `FOR r IN cur` | 4 | 2 | 4 |
| `FOR r IN src.cur` | 4 | 0 | 0 |
| OPEN, FETCH and CLOSE with `cur` | 4 | 2 | 4 |
| OPEN, FETCH and CLOSE with `src.cur` | 4 | 2 | 4 |
| `FOR r.x,r.y IN` | 4 | 2 | 4 |
| `FOR src.r.x,src.r.y IN` | 4 | 0 | 0 |
| Total | 24 | 8 | 16 |

## Reproducing the failures

Case 2 exercises a declared cursor. The candidate reports
`typed-unavailable` with `expected ..` at body column 92.

```sql
CREATE FUNCTION next_probe() RETURNS TABLE (vx int,vy int) LANGUAGE plpgsql AS $$ <<src>> DECLARE cur CURSOR FOR SELECT 2 AS x,3 AS y; BEGIN <<emit_loop>> FOR r IN src.cur LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP emit_loop; END src $$
```

Case 6 qualifies both destination fields. The candidate reports
`typed-unavailable` with `expected in` at body column 86.

```sql
CREATE FUNCTION next_probe() RETURNS TABLE (vx int,vy int) LANGUAGE plpgsql AS $$ <<src>> DECLARE r record; BEGIN SELECT 0 AS x,0 AS y INTO r; <<emit_loop>> FOR src.r.x,src.r.y IN SELECT 2 AS x,3 AS y LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP emit_loop; END src $$
```

Each function runs in a separate rollback transaction. In each case
`SELECT * FROM next_probe()` returns exactly one row, `(2, 3)`.

## Scope and replay

Both binaries accept all 24 outer CREATE FUNCTION statements with
`--postgres-grammar`. That grammar reads the quoted body as a string.
The probe also checks the four embedded SQL commands separately. Both
binaries accept all four with the raw grammar and with `--postgres-typed`.
The table counts typed function bodies and makes no claim about
static validity or overall coverage.

The [probe](probe.py) verifies the pinned inputs and parser results
before starting a disposable PostgreSQL 16.15 cluster. A non-superuser
runs the 24 sources and all 24 available canonical replays across the
two binaries. Checks cover returned rows, stored fields, array bounds,
rollback and exact AST equality after rendering. All eight previously
typed cases preserve their ASTs and canonical SQL.

Run in a checkout with Python, psycopg 3 and local PostgreSQL 16.15
binaries. Set `PROBE` to this directory. The report records both
executable hashes and names the candidate `first`.

```sh
python3 -B "$PROBE/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output replay.json
cmp "$PROBE/results.json" replay.json
```
