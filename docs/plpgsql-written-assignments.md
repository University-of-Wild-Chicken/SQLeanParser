# UPDATE assignments in SQL and PL/pgSQL

An UPDATE can assign a group of columns simultaneously. With `m(a int, b int)`,
the following block swaps the values of the original row. Both right-hand
expressions see the row before either assignment.

```sql
DO $$
DECLARE
  x int;
  y int;
  c CURSOR FOR SELECT a, b FROM m FOR UPDATE;
BEGIN
  OPEN c;
  FETCH c INTO x, y;
  UPDATE ONLY m SET (a,b) = ROW(b,a)
    WHERE CURRENT OF c RETURNING a,b INTO STRICT x,y;
  CLOSE c;
END $$;
```

The [parser](../SQLean/AdvancedParser.lean) uses the same UPDATE and DELETE
target syntax at top level and in procedural blocks. The extended PL/pgSQL
node stores the mutation tree, destination and continuation. This preserves
the target path, inheritance spelling, assignment groups, WHERE predicate
or cursor, and RETURNING list. The renderer moves an early procedural
`INTO` after the returned expressions. For INSERT the parser preserves
the initial SQL `INSERT INTO` and searches for a procedural destination
only after that prefix. Two procedural destinations are a syntax error.

## Static rules

The [assignment check](../SQLean/MutationTreeContract/Spec.lean) pairs
each plain target column with its expression in order. It accepts explicit
rows without record expansion and a restricted SELECT that produces one
row. For example, `SET (a,b) = (SELECT b, a + 1)` reads the outer row.
The SELECT fragment allows integer and Boolean constants, column references
and simple arithmetic. A range table, filters, aggregates, unknown string
literals and pagination can change scope, type or row count. These forms
remain available in the AST even when the projection cannot be certified.
A mismatch in known widths rules out a successful projection.

The [body judgment](../SQLean/PLpgSQL/Spec.lean) requires a valid mutation
and a compatible destination. For `CURRENT OF` it additionally requires
the cursor descriptor to identify the target relation. The proof does
not establish that the portal is open or positioned on a row at execution.
The [Lean examples](../Tests/PLWrittenAssignments.lean) cover width,
cursor lookup, the order of assignments and a filtered SELECT.

For a quoted SQL function, `--postgres-typed` can report a
`definitionBody` analysis separately. This analysis assumes body
checking is enabled. Routine registration may still require a schema
and routine catalog. The SQL body projection excludes cursor writes.

## Replay

The [PostgreSQL 16.15 comparison](../scripts/check_plpgsql_written_assignments_cli.py)
replays 60 fixed combinations of five contexts, four targets and three
assignment forms. It checks typed trees, canonical SQL, both assurance
modes and the resulting row in independent transactions. The preceding
parser built 41 trees. The added 19 are all PL/pgSQL blocks. With the
supplied tables, 49 commands receive valid judgments and 11 SQL function
definitions receive body analysis while registration remains open.
Additional controls cover width errors, DEFAULT, cursor origin and position,
stored procedures and functions, record fields and simultaneous assignments.

A second set of 12 pairs moves `INTO STRICT x` within INSERT, UPDATE,
DELETE and SELECT. The tests compare ASTs and canonical text for each
pair and check the resulting integer on PostgreSQL. These are syntax and
execution comparisons. They do not assert 24 positive body judgments.

For a compact schema-aware catalog the executable and contract checks
for simple mutations use the same schema-aware checker. Eight additional
tests cover the returned columns, explicit depth budget and missing
column errors for INSERT, UPDATE, DELETE and MERGE.
