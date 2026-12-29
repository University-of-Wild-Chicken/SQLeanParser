# PL/pgSQL record loops over mutation results

A PL/pgSQL record takes its field names from the row delivered by the
query. A CTE can give the columns new names, and the final SELECT can
change those names again. The [loop parser](plpgsql-loop-forms.md)
preserves these steps. The [body checker](../SQLean/PLLoopRows/Checker.lean)
uses them to check each field read before `RETURN NEXT`.
See [cursor and FOR body checks](plpgsql-qualified-rows.md) for
qualified references, field targets and OPEN, FETCH and CLOSE.

For example, use the [table and composite snapshot](plpgsql-mutation-rows.md)
for `dst(id int PRIMARY KEY, c cell, a cell[])` and `cell(x int)`.

```sql
CREATE FUNCTION loop_probe() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
DECLARE r record;
BEGIN
  FOR r IN
    WITH changed(u,v) AS (
      UPDATE dst SET (c.x,a[1].x) = ROW(2,3)
      RETURNING (c).x AS x,(a[1]).x AS y
    )
    SELECT v AS x,u AS y FROM changed
  LOOP
    vx := r.x;
    vy := r.y;
    RETURN NEXT;
  END LOOP;
END
$$;
```

The first output comes from the **second** returned column. On a
one-row table PostgreSQL returns `(3,2)` for this function. The
`--postgres-typed` report records the verified steps in
`static.bodyAssurance.loopRows`.

| Field | Value |
| --- | --- |
| `returned` | `["x","y"]` |
| `aliases` | `["u","v"]` |
| `projection` | `[["v","x"],["u","y"]]` |
| `recordFields` | `["x","y"]` |
| `assignments` | `[{"field":"x","output":"vx"},{"field":"y","output":"vy"}]` |

The outer creation verdict remains deferred under this snapshot.
Direct `--assurance contract` and `--assurance checked` make the body
primary and keep `creationAssurance` separate.

## What is proved

The [specification](../SQLean/PLLoopRows/Spec.lean) reuses the
[mutation body derivation](../SQLean/PLMutationRows/Spec.lean) for the
write, conflict key, assignment paths and RETURNING columns. A direct
UPDATE or INSERT with conflict update can deliver rows itself or
through one nonrecursive CTE with a complete, distinct alias list.
The final projection can rename, repeat, reorder or omit source
columns, provided the resulting field names are distinct.

The function takes no arguments and returns a table of integers. Its
single record variable receives each row. Every output variable must be
assigned exactly once from a field of that record, in any order, before
`RETURN NEXT`. `Source.determined` proves uniqueness of the descriptor.
`Certificate.supplied` proves that every declared output has an
assignment from an integer field of that descriptor. `Refutation.excludes`
rules out such a certificate when the required user relation is missing,
an accessed field is absent or the direct mutation cannot return rows.

The checks assume the effective table inventory is complete, ordinary
writable tables, sufficient privileges, default variable conflict handling
and explicit visibility and descriptors for named composites. An unknown
upsert key, an omitted composite, ambiguous record labels, coercion or
partially assigned outputs can leave the body deferred. The result
does not predict triggers, constraint success, stored values or the
number of loop iterations.

In particular, `postgresql.42703` reports a field requirement for a
delivered row. When the mutation changes zero rows, PostgreSQL may
never execute that read. The comparison below checks both outcomes.

A subscript preserves the last field name in a path. The shared
[RETURNING rules](../SQLean/CopyContract/FieldSpec.lean) follow every
field selection, including one just before a subscript. For a column
`v` of type `item(n int[])`, the inferred label of `(v).n[1]` is `n`.
Writing `(v).n[1] AS v` instead makes `v` available on the loop record.

## PostgreSQL 16.15 comparison

The [gate](../scripts/check_plpgsql_loop_rows_cli.py) takes the 32
writes using `FOR` or `RETURN QUERY` from the
[frozen loop probe](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/loops/results.json).
These cross UPDATE and upsert, four target shapes, direct and CTE
sources, and two destinations. Each row in the table uses the same 32
source statements.

| Supplied snapshot | Parser | Untyped | Deferred body | Valid body | Invalid body |
| --- | --- | ---: | ---: | ---: | ---: |
| Matched table, key and composite | Prior | 12 | 12 | 8 | 0 |
| Matched table, key and composite | Current | 0 | 0 | 32 | 0 |
| Empty table list | Prior | 12 | 10 | 0 | 10 |
| Empty table list | Current | 0 | 0 | 0 | 32 |

The matched results include 16 record loops and 16 `RETURN QUERY`
bodies. Eight of the latter now support explicit labels on the
in-order CTE projection. With no tables the checker identifies 30
missing targets and preserves two existing `relation_binding` errors.
On the server all 32 functions can be created with the target outside
the search path, then fail on invocation with SQLSTATE 42P01.

The 26 additional controls include four valid projections or variable
renamings, 17 missing field reads (42703 on entry), two commands with no
result (42P11 on invocation), and three deliberately deferred cases.
Eight missing-field UPDATE controls also run against an empty table.
Those calls succeed with zero rows. Three further controls for the
nested subscript above compare the native result name, a successful
read of `r.n`, an invalid read of `r.v` and a successful read of `r.v`
after adding the explicit label. The controls are separate from the
32-statement comparison.

The gate pins source and canonical SQL and the public typed trees,
checks both assurance modes, and reads the snapshot from a private
server. Each source and canonical invocation runs as an ordinary role
inside a rolled-back transaction. Successful calls check both the
returned row and the stored fields, including array bounds.

```bash
python3 scripts/check_plpgsql_loop_rows_cli.py --local-bin /path/to/postgresql/16/bin
```
