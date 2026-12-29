# Set operations inside PL/pgSQL

The first word of a PL/pgSQL `PERFORM` takes the place of the initial
`SELECT`. Preserve the top-level set operation in the query tree. Wrapping the
whole query as a scalar subquery would change its behavior for multiple rows.
For example, both rows here must count toward `ROW_COUNT`.

```sql
DO $$
DECLARE n bigint;
BEGIN
  PERFORM 1 UNION ALL SELECT 2;
  GET DIAGNOSTICS n = ROW_COUNT;
  ASSERT n = 2 AND FOUND;
END $$;
```

For PL/pgSQL `SELECT INTO`, the destination applies to the entire query,
even when written in the first operand. The renderer keeps the first
`SELECT` visible, preserves the destination list and `STRICT`, and retains
the grouping of the right operands. The serialization lemmas in
[SerializationProofs](../SQLean/RenderContract/SerializationProofs.lean)
relate the rendered tokens to bytes. The tests compare typed trees and
PostgreSQL behavior separately.

The [PL/pgSQL checker](../SQLean/PLpgSQL/Checker.lean) resolves variable
references in the input scope of each operand. A compound query uses the
output labels of the left operand for its final ordering. A local variable
can also supply a row limit. The checker distinguishes static errors such
as incompatible set types (`42804`) from execution errors such as multiple
rows returned by `SELECT 1 UNION SELECT 2 INTO STRICT i` (`P0003`).

The [native comparison](../scripts/check_plpgsql_perform_sets_cli.py)
checks direct and derived queries, destinations, row counts, precedence,
variable conflicts, SQLSTATEs, named windows, loops and stored routines.
Two accepted window examples still defer static validation. The test uses
`row_number() OVER w WINDOW w AS (ORDER BY 1)` and a second block with
`ORDER BY i` where `i` is a PL/pgSQL variable. Both have typed trees.
