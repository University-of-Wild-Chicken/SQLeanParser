# PL/pgSQL loops and cursors over writes

A record loop can consume rows from a write. This function updates a
composite field and an array element in a single assignment, then yields
the two values from each returned row.

```sql
CREATE TYPE cell AS (x int);
CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[]);
INSERT INTO dst(id) VALUES (1);

CREATE FUNCTION loop_probe() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
DECLARE
  r record;
BEGIN
  FOR r IN
    UPDATE dst SET (c.x, a[1].x) = (SELECT 2, 3)
    RETURNING (c).x AS x, (a[1]).x AS y
  LOOP
    vx := r.x;
    vy := r.y;
    RETURN NEXT;
  END LOOP;
END
$$;

SELECT * FROM loop_probe();
```

The call returns one row, `(2, 3)`. A data-modifying CTE can also supply
the loop. In the following replacement for the loop header, the INSERT
takes the conflict path because the row with `id = 1` already exists.

```sql
FOR r IN
  WITH changed(u,v) AS (
    INSERT INTO dst(id) VALUES (1)
    ON CONFLICT(id) DO UPDATE SET c.x = 2, a[1].x = 3
    RETURNING (c).x, (a[1]).x
  )
  SELECT u AS x, v AS y FROM changed
LOOP
```

## Representation and checks

The [parser](../SQLean/AdvancedParser.lean) keeps the existing compact
query and command nodes whenever they consume the complete source. For
extended mutations it parses the SQL up to the loop or cursor terminator
with the same PostgreSQL grammar and `parseMutationTree` entry point used
for standalone mutations. Quoted identifiers, literals, parentheses and
subscripts are respected. The parser recognizes a leading `MERGE INTO`
while preserving a cursor or range variable named `merge`.

[`PLRowSource.mutationRows`](../SQLean/AdvancedSyntax.lean) stores the
complete SQL tree. The containing loop or cursor retains the destinations,
labels, cursor options and subsequent statements. The
[renderer](../SQLean/AdvancedPretty.lean) uses the same SQL serializer
for each of these positions. [Lean tests](../Tests/PLLoopForms.lean)
check the tree against standalone SQL, cover anchored cursor arguments
and exercise malformed inputs and compact forms.

The [definition checker](../SQLean/PostgresScript/PLDefinition.lean)
can recover the original SQL operand for simple loop targets, OPEN FOR
and cursor declarations. It checks raw syntax and destination scope.
The [body contract](plpgsql-loop-rows.md) separately checks whether
the written command can supply a matching row descriptor in the given
catalog. A function can compile successfully and still fail when called.

## PostgreSQL 16.15 replay

The [probe](corpus/typed-coverage-v0.37/2026-12-23-record-loops/loops/probe.py)
includes every statement from the
[previous comparison](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/loops/results.json).
The first 54 cases use the same 18 SQL sources in three contexts. The
next 24 use four of those sources in six more contexts. The final two
functions deliberately use commands without a result descriptor.

| Population | Inputs | Previous typed | Current typed | Native outcome |
| --- | ---: | ---: | ---: | --- |
| Standalone SQL | 18 | 18 | 18 | Returned rows |
| RETURN QUERY | 18 | 18 | 18 | Returned rows |
| Record FOR | 18 | 6 | 18 | Returned rows |
| Scalar and field FOR targets | 8 | 4 | 8 | Returned rows |
| OPEN FOR and label-qualified OPEN | 8 | 4 | 8 | Returned rows |
| Declared cursor with FETCH or FOR | 8 | 4 | 8 | Returned rows |
| Non-returning UPDATE and MERGE | 2 | 0 | 2 | Created, then raised 42P11 on invocation |

The replay pins source and canonical SQL before starting a private
PostgreSQL cluster. All 78 productive cases return exactly `(2, 3)`.
The checks verify written values, array bounds, unchanged read controls,
invocation errors and rollback under a non-superuser role. All 80 typed
cases retain the same AST when parsed again from canonical SQL, and
all 54 previous successes keep their AST and rendering. These counts
refer only to this syntax sample. They do not measure static coverage.

```sh
python3 scripts/check_plpgsql_loop_forms_cli.py --local-bin /usr/lib/postgresql/16/bin
```
