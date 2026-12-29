# Block labels in PL/pgSQL loop headers

A block label selects a declaration when an inner block reuses its
name. In this function, `src.cur` identifies the outer cursor. The
function returns `(2, 3)`. Changing the loop header to `FOR r IN cur`
selects the inner cursor and returns `(8, 9)`.

```sql
CREATE FUNCTION next_probe() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
<<src>>
DECLARE
  cur CURSOR FOR SELECT 2 AS x, 3 AS y;
BEGIN
  DECLARE
    cur CURSOR FOR SELECT 8 AS x, 9 AS y;
  BEGIN
    FOR r IN src.cur LOOP
      vx := r.x;
      vy := r.y;
      RETURN NEXT;
    END LOOP;
  END;
END src
$$;
```

The destination can also refer to an outer record. In
`FOR src.r.x, src.r.y IN SELECT 2, 3 LOOP`, the two assignments
update the fields of `r` declared by the block labeled `src`.
An inner record with the same name keeps its previous values.

## Typed representation

The [syntax](../SQLean/AdvancedSyntax.lean) separates the loop label,
which controls EXIT and CONTINUE, from the block name used to find
a declaration. Three constructors preserve the written paths.

- `forQualifiedCursor` retains the implicit record, block name, cursor
  name and positional or named arguments.
- `forQualifiedRows` retains the entire target list, including scalar
  and two-part targets mixed with three-part fields. Its `PLRowSource`
  holds the same [typed SQL operand](plpgsql-loop-forms.md) as an
  ordinary record loop.
- `forQualifiedEach` retains the same target structure, the slice
  count and the array expression.

The [parser](../SQLean/AdvancedParser.lean) keeps the existing compact
constructors for unqualified cursor references and target lists with
no three-part fields. A two-part target may name a record field or a
block-qualified variable. The typed tree preserves both names until
binding. The [renderer](../SQLean/AdvancedPretty.lean) quotes each name
separately. Thus `"src.cur"` remains one identifier, while `"src"."cur"`
remains two. A range such as `src.lo .. src.hi` remains a numeric FOR.

The [flow proof](../SQLean/PLpgSQL/Flow.lean) covers zero iterations,
loop exits and repeated iterations. [Lean tests](../Tests/PLQualifiedLoops.lean)
check that qualification preserves the control-flow rules and that
a grouped UPDATE or an ON CONFLICT source retains its SQL tree.
The [body contract](plpgsql-qualified-rows.md) checks supported bindings
and descriptors separately. A typed header alone cannot establish
which declarations are visible or whether the SQL source can execute.

## Replay

The [PostgreSQL 16.15 comparison](corpus/typed-coverage-v0.37/2026-12-23-qualified-loops/qualified/README.md)
covers 24 original and 16 additional functions. Typed coverage rises
from 16 to 24 on the original set and from 6 to 16 on the added set.
All 22 prior successes keep their AST and canonical SQL. The checks
compare source and rendered behavior under actual declaration shadowing.

```sh
python3 scripts/check_plpgsql_qualified_loops_cli.py --local-bin /usr/lib/postgresql/16/bin
```
