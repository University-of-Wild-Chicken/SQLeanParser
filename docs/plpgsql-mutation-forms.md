# Mutation results in PL/pgSQL

PostgreSQL can pass the rows produced by a write to a function result or
to local variables. For example, given `CREATE TYPE cell AS (x int)` and
`CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])`, this function
returns the two fields written by the UPDATE.

```sql
CREATE FUNCTION mutation_probe() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
BEGIN
  RETURN QUERY UPDATE dst
    SET (c.x, a[1].x) = (SELECT 2, 3)
    RETURNING (c).x, (a[1]).x;
END
$$;
```

A modifying CTE can instead supply a SELECT. Here the INSERT introduces
the target table and the last INTO names two PL/pgSQL destinations. The
two uses of INTO remain distinct even if the destination appears before
FROM.

```sql
DO $$
DECLARE
  vx int;
  vy int;
BEGIN
  WITH changed(u,v) AS (
    INSERT INTO dst(id) VALUES (1)
    ON CONFLICT(id) DO UPDATE SET c.x=2, a[1].x=3
    RETURNING (c).x, (a[1]).x
  )
  SELECT u,v FROM changed INTO STRICT vx,vy;
END
$$;
```

## Typed representation

The [parser](../SQLean/AdvancedParser.lean) tries the existing compact
nodes first. An extended statement stores its complete SQL `MutationTree`,
the procedural `PLDestination` and the following program in
[`PLProgram.mutationRows`](../SQLean/AdvancedSyntax.lean). A write in a
CTE retains its own RETURNING expressions. The outer SELECT retains its
source and the CTE's aliases. Direct UPDATE and DELETE statements already
represented by [written assignments](plpgsql-written-assignments.md)
keep their original nodes.

The parser finds the procedural destination at SQL nesting depth zero.
It skips parentheses, array subscripts, quoted identifiers, literals and
the SQL introducer in INSERT INTO or MERGE INTO. A second procedural
destination is rejected. The [renderer](../SQLean/AdvancedPretty.lean)
puts a static INTO after the complete command. RETURN QUERY keeps the SQL
operand intact. Dynamic RETURN QUERY EXECUTE and ordinary read queries
retain their own constructors.

The [definition checker](../SQLean/PostgresScript/PLDefinition.lean)
checks the original SQL after removing just the procedural destination.
The [control-flow rules](../SQLean/PLpgSQL/Flow.lean) continue through
the following statements after RETURN QUERY appends rows.
[Lean tests](../Tests/PLMutationForms.lean) compare the parsed command
against the standalone SQL tree, check destination placement and exercise
the control-flow equivalence. Resolving the write, field types and local
variables requires a separate [static body judgment](plpgsql-mutation-rows.md).

## Bounded syntax replay

The [replay](corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/combined/probe.py)
uses the same 108 SQL texts as the
[previous checkpoint](corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/combined/results.json).
Each context contains eight direct writes, eight writes through CTEs and
two read controls. The writes vary the target assignment across whole
columns, separate fields, grouped ROW and grouped SELECT forms.

| Context | Previous typed | Current typed |
| --- | ---: | ---: |
| Standalone SQL | 18 | 18 |
| SQL function with BEGIN ATOMIC | 18 | 18 |
| SQL function with quoted body | 18 | 18 |
| PL/pgSQL function with RETURN QUERY | 2 | 18 |
| PL/pgSQL function with INTO STRICT | 7 | 18 |
| PL/pgSQL DO with INTO STRICT | 7 | 18 |
| Total | 70 | 108 |

All 38 additional cases reproduce the same typed tree on canonical
replay. All 70 earlier successes preserve their AST and rendering. In
the full sample, 96 round trips are exact. The other 12 are quoted SQL
functions whose retained AS string changes to the canonical text of the
inner statement. The replay checks that field separately and requires
every other field to agree.

PostgreSQL 16.15 executes each source and canonical form under a private
non-superuser role. The comparison verifies returned or captured values
`(2, 3)`, the target fields, array bounds, unchanged read controls and
rollback. The counts measure typed syntax for these specific inputs.
They do not measure static decision coverage.

```sh
python3 scripts/check_plpgsql_mutation_forms_cli.py --local-bin /usr/lib/postgresql/16/bin
```
