# PL/pgSQL destinations in nested blocks

The [probe](probe.py) crosses ten statement templates with four destinations
in a fixed order. Inner declarations shadow an integer and a record from
the outer block labeled `src`. Each function returns `v`, `src.v`, `r.x`
and `src.r.x`, initially `(20, 10, 21, 11)`. This makes a write to the
wrong scope observable. All 40 original functions create and run on
PostgreSQL 16.15.

| Check | Prior | Candidate |
| --- | ---: | ---: |
| Raw CREATE FUNCTION grammar | 40 | 40 |
| Typed function with identical AST on canonical reparse | 33 | 35 |
| Canonical invocation reproduces values and stored rows | 31 | 33 |

All three shorter destinations pass every check. For `src.r.x`,
assignment works in both builds. Dynamic FOR and FOREACH now pass
(cases 36 and 40). Both builds reject SELECT INTO, EXECUTE INTO,
FETCH INTO, GET CURRENT DIAGNOSTICS and GET STACKED DIAGNOSTICS
(cases 8, 12, 16, 28 and 32).

Cases 20 and 24 expose a separate error in both builds. In the UPDATE
case, `RETURNING val INTO STRICT src.r.x` renders as
`RETURNING "val"."x" INTO STRICT "src"."r"`. The same shift occurs in
the SELECT over a data-modifying CTE. PostgreSQL accepts both rendered
definitions but invocation fails with `42P01`. The original calls
return `(20, 10, 21, 105)` and `(20, 10, 21, 106)`.

These are [observations](results.json) about this matrix only.
The comparison scores syntax and replay separately from static validity.

## Replay

Run from a project checkout with Python and psycopg 3. Set `PROBE` to this
directory and `PG_BIN` to the PostgreSQL 16.15 binary directory.

```sh
python3 -B "$PROBE/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output replay.json
cmp "$PROBE/results.json" replay.json
```

The script pins source fixtures and ordered parser reports before
execution. Each original and each typed rendering runs as a non-superuser
in an isolated cluster. The script verifies rollback after every call.
Exact file comparison requires the recorded binaries.
