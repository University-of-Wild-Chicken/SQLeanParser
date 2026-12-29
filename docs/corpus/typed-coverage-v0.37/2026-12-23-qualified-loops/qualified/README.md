# Qualified loop replay on PostgreSQL 16.15

The [probe](probe.py) repeats every function from the
[previous comparison](../../2026-12-23-record-loops/next/results.json)
in the same order. Each original row below covers SELECT, whole-column
UPDATE, grouped field UPDATE and INSERT with ON CONFLICT updating fields.

| Function group | Native calls | Prior typed | Candidate typed |
| --- | ---: | ---: | ---: |
| `FOR r IN cur` | 4 | 4 | 4 |
| `FOR r IN src.cur` | 4 | 0 | 4 |
| OPEN, FETCH and CLOSE with `cur` | 4 | 4 | 4 |
| OPEN, FETCH and CLOSE with `src.cur` | 4 | 4 | 4 |
| `FOR r.x,r.y IN` | 4 | 4 | 4 |
| `FOR src.r.x,src.r.y IN` | 4 | 0 | 4 |
| Additional controls | 16 | 6 | 16 |
| Total | 40 | 22 | 40 |

The additional controls cover cursor arguments, quoted identifiers
with embedded dots, inner declarations that shadow outer names, mixed
destinations, FOREACH and a numeric range. Cases 29 and 30 use the
same nested cursor declarations. Reading `cur` yields `(8, 9)` while
reading `src.cur` yields `(2, 3)`. In cases 34 through 36, writing the
inner record leaves the outer fields at `(0, 0)`. Writing the outer
record changes them to `(2, 3)` while the inner fields stay at `(8, 9)`.

The raw grammar recognizes the CREATE FUNCTION envelope for all 40
sources in both binaries. The typed comparison checks the embedded
PL/pgSQL tree. Each successful parse must reproduce the exact AST
and canonical spelling. Every prior typed success must also match
the candidate. These counts describe this particular syntax sample
and do not measure static validity.

## Running the comparison

Use Python with psycopg 3 in a project checkout. Set `PROBE` to this
directory, `PRIOR` and `FIRST` to the respective CLI binaries, and
`PG_BIN` to the PostgreSQL 16.15 binary directory.

```sh
python3 -B "$PROBE/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output replay.json
cmp "$PROBE/results.json" replay.json
```

The [report](results.json) records the binary hashes and uses `first`
for the candidate. The probe checks the previous report digest and
pins source SQL, canonical output, AST digests and diagnostics before
starting an isolated server. The non-superuser test role creates and
invokes each function inside a rollback transaction. The probe checks
the returned row, stored fields, array bounds and restoration of the
original table and function namespace for all 40 originals and all
62 canonical executions across both builds.
