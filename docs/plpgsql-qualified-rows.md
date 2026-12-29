# PL/pgSQL cursor and FOR body checks

A block qualifier identifies a declaration. The order of the FOR or
FETCH destinations identifies which SQL column supplies each value.
The [typed syntax](plpgsql-qualified-loops.md) preserves both facts
for the [body checker](../SQLean/PLQualifiedRows/Checker.lean).

Consider this example with the [table and composite snapshot](plpgsql-mutation-rows.md)
for `dst(id int PRIMARY KEY, c cell, a cell[])` and `cell(x int)`.

```sql
CREATE FUNCTION next_probe() RETURNS TABLE (vx int,vy int)
LANGUAGE plpgsql AS $$
<<src>>
DECLARE r record;
BEGIN
  SELECT 0 AS x,0 AS y INTO r;
  <<emit_loop>>
  FOR src.r.y,src.r.x IN
    UPDATE dst SET (c.x,a[1].x)=(SELECT 2,3)
    RETURNING (c).x AS x,(a[1]).x AS y
  LOOP
    vx := r.x;
    vy := r.y;
    RETURN NEXT;
  END LOOP emit_loop;
END src
$$;
```

With one row in `dst`, PostgreSQL returns **(3, 2)**. The first SQL
column goes into `r.y`, which later supplies `vy`. The loop label
`emit_loop` does not declare `r`. Both references point back to `src`.

The `--postgres-typed` report exposes these steps in
`static.bodyAssurance.qualifiedRows`.

| Field | Value |
| --- | --- |
| `block` and `loop` | `"src"` and `"emit_loop"` |
| `references` | `[["src","r"],["src","r"]]` |
| `destination.initialized` | `["x","y"]` |
| `sourceColumns` | `["x","y"]` |
| `slots` | `["y","x"]` |
| `outputs` | `[["vx","x"],["vy","y"]]` |

A direct `--assurance contract` or `--assurance checked` report places
the body first and keeps `creationAssurance` separate. In the typed
script, creation stays deferred with `plpgsql.creation_catalog` because
the supplied snapshot omits installation state.

## Scope of the proofs

The [specification](../SQLean/PLQualifiedRows/Spec.lean) covers
zero-argument functions with integer table outputs. Each path ends in
`RETURN NEXT`. The checker supports these sources and destinations.

* FOR can deliver columns into scalar variables, fields of one
  initialized record, or a mixture of both. Each field target refers
  to its declaration, optionally through the enclosing block label.
* A cursor FOR loop binds a fresh implicit record. For two same-named
  cursors in nested blocks, a qualified reference selects the outer
  declaration and an unqualified reference selects the inner one. Both
  table-free queries are checked.
* A bound cursor can be opened directly. A mutable `refcursor` can open
  a supplied query with `OPEN FOR`. The explicit sequence must fetch the
  next row, close the same cursor and return the output variables.
* A table-free SELECT can deliver integer literals. A bound cursor FOR
  can take a single positional or `:=` named integer literal. References
  to the formal in a simple arithmetic projection become a typed
  parameter. Both the actual and the query have
  [SELECT derivations](../SQLean/SelectContract/Spec.lean).
* UPDATE and INSERT with a conflict update reuse the
  [write proof](../SQLean/PLMutationRows/Spec.lean), including the
  assignment paths and conflict arbiter. A single data-modifying CTE
  can expose its results through a simple projection using the
  [record-loop rules](plpgsql-loop-rows.md).

`Certificate.qualified` establishes declaration and block agreement
for each qualified reference. `Certificate.supplied` associates every
declared output with a destination and the source column at that position.
The descriptor comes from an integer SELECT or write derivation.
`Source.determined` proves that two derivations for the same input
expose the same ordered names, including repeated anonymous columns. `Refutation.excludes` rules out a certificate for a missing
required table, an absent record field or a direct command without a
row result.

These judgments use the effective table inventory and explicit named
composite descriptors. They assume ordinary writable tables, built-in
operators and casts, the standard `refcursor` type, immediate conflict
keys, appropriate privileges and default variable conflict handling.
They cover a fresh cursor with default or NO SCROLL behavior.
An incomplete composite or key description can leave a write deferred.
The checks make no guarantee about arithmetic overflow, data constraints,
triggers, row counts or successful invocation.

## PostgreSQL 16.15 comparison

The [gate](../scripts/check_plpgsql_qualified_rows_cli.py) checks 24
[block-qualified and unqualified forms](corpus/typed-coverage-v0.37/2026-12-23-record-loops/next/results.json)
and 24 [additional loop and cursor forms](corpus/typed-coverage-v0.37/2026-12-23-record-loops/loops/results.json).
Each group covers one SELECT, two UPDATE shapes and an upsert across
six contexts. The same 48 source statements appear in every row.

| Catalog | Parser | Untyped | Deferred body | Valid body | Invalid body |
| --- | --- | ---: | ---: | ---: | ---: |
| Matched table, key and composite | Prior | 8 | 40 | 0 | 0 |
| Matched table, key and composite | Current | 0 | 0 | 48 | 0 |
| Empty table list | Prior | 8 | 20 | 10 | 10 |
| Empty table list | Current | 0 | 0 | 12 | 36 |

An empty table list yields 25 `postgresql.42P01` results and 11 ordinary
`relation_binding` failures. In a schema without the table, all 36
write functions install and then fail on invocation with 42P01.

The gate also invokes each write with an existing, **empty** table.
UPDATE delivers no iterations to FOR. A single FETCH at end of input
sets both outputs to null and the following RETURN NEXT emits one row.
An upsert inserts its key and returns two null fields without running
the conflict action. These outcomes share the same static descriptors.

The additional controls are separate from the 48-statement comparison.

| Controls | Matched-catalog result |
| --- | --- |
| 16 [adjacent forms](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/qualified/probe.py) | 10 valid and 6 deferred |
| 9 reversed destination lists | 9 valid, all returning (3, 2) |
| 6 missing field reads and 3 missing field targets | 9 invalid, native 42703 on entry |
| 12 UPDATE sources without RETURNING | 12 invalid, native 42P11 on invocation |

The six matched-catalog deferrals cover three nested record scopes,
two array FOREACH loops and one integer range loop. Their native
results are checked. A separate, simpler environment can already
decide two of these through the general PL/pgSQL checker.

The gate pins the source list, full typed replies and historical parse
misses. It compares canonical replay and both assurance modes. It runs
the reviewed functions on a private server with an ordinary role,
reads the table and composite metadata from that server, verifies
returned and stored values, and rolls back every invocation.

```bash
python3 scripts/check_plpgsql_qualified_rows_cli.py --local-bin /path/to/postgresql/16/bin
```
