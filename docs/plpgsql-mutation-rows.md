# Static PL/pgSQL checks for mutation results

The [typed syntax](plpgsql-mutation-forms.md) preserves writes that
feed a PL/pgSQL destination. With a supplied table catalog and explicit
named composite descriptors, the body checker can also decide whether
the assignments and the returned row agree with that destination.

For example, the function below returns two integer fields. Its
conflict action writes to a composite and an array element. The CTE
gives distinct names to the two fields called `x` in RETURNING.

```sql
CREATE FUNCTION changed_fields() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
BEGIN
  RETURN QUERY
    WITH changed(u,v) AS (
      INSERT INTO dst(id) VALUES (1)
      ON CONFLICT(id) DO UPDATE SET (c.x, a[1].x) = ROW(2,3)
      RETURNING (c).x, (a[1]).x
    )
    SELECT u,v FROM changed;
END
$$;
```

The following input to `--schema` describes the relation, its ordinary
primary key and the separately supplied type. The checker also accepts
an empty `rawModeVariables` list.

```json
{
  "tables": [
    {
      "schema": "public",
      "name": "dst",
      "exposeUnqualified": true,
      "columns": [
        {"name": "id", "type": "integer", "nullable": false},
        {"name": "c", "type": "cell"},
        {"name": "a", "type": "cell[]"}
      ],
      "primaryKey": ["id"]
    }
  ],
  "plpgsqlCompositeTypes": [
    {
      "schema": "public",
      "name": "cell",
      "exposeUnqualified": true,
      "columns": [{"name": "x", "type": "integer"}]
    }
  ]
}
```

In `--postgres-typed`, the function's `static.bodyAssurance` is valid.
The outer creation verdict remains `unsupported` with
`plpgsql.creation_catalog` because the input supplies no creation
snapshot. In direct `--assurance contract` and `--assurance checked`
replies the body is primary and `creationAssurance` carries the separate
creation verdict. A DO block retains its own inline compilation report
in the typed script. None of these reports predicts successful execution.

The body report contains `mutationRows`. For this example, `returned`
is `["x","x"]`, `projected` is `["u","v"]` and the output variables are
`["vx","vy"]`. Both SQL columns are `int32`. Whether the INSERT finds an
existing key and therefore writes 2 and 3 is a runtime question.

## Scope and evidence

The [specification](../SQLean/PLMutationRows/Spec.lean) and
[checker](../SQLean/PLMutationRows/Checker.lean) cover these routes.

* A zero-argument table function streams the mutation through
  `RETURN QUERY`, or assigns to its output variables in declaration
  order and executes `RETURN NEXT`.
* A DO block declares mutable integer locals, assigns to them in
  declaration order and inserts their values into a second table
  with matching integer columns.
* The source can be a direct UPDATE, an INSERT with a conflict update,
  or either command in a single nonrecursive CTE. The CTE requires a
  full, distinct alias list and an immediate projection of those names
  in order. SELECT can give those columns new labels, which appear
  in `projected`. These routes exclude ambiguous PL variables,
  reordered projections, additional ranges and filters.
* [Record loops](plpgsql-loop-rows.md) have a separate body judgment
  that follows projection order and record field assignments.

The body certificate reuses the [field assignment rules](../SQLean/CopyContract/FieldSpec.lean)
for the write, the original conflict key, the grouped source values
and the RETURNING field paths. The checker does not construct COPY
privileges. It requires a well-formed catalog, ordered named attributes,
concrete scalar input typing, valid array indices and compatible
assignment casts. The result profile currently requires integer fields.
The proof fixes the width of the expanded writes and the positional
output descriptor. `Refutation.excludes` proves that a missing target or
an incompatible `RETURN QUERY` descriptor rules out a certificate.

The table inventory must be complete for the relevant names. A missing
unqualified user relation can refute a body even in an empty catalog.
An omitted composite descriptor, unknown conflict arbiter or unavailable
sink leaves the new derivation open. The refutation for an incompatible
table result does not apply to INTO, where coercion and assignment-width
rules differ. The caller supplies ordinary writable tables, effective
visibility and sufficient privileges. Runtime constraints, triggers,
row counts and resulting data remain external.

## PostgreSQL 16.15 comparison

The [gate](../scripts/check_plpgsql_mutation_rows_cli.py) selects the
48 PL/pgSQL writes from the [108-statement syntax probe](corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/combined/results.json).
There are 16 statements in each of the three destination contexts. The
old parser missed 38 trees and deferred the other ten bodies under the
matching inventory. The new checker verifies all 48 under that
inventory, including all 32 function bodies whose creation still
requires a separate snapshot.

The gate constructs a private server, switches to an ordinary role and
reads the actual table, primary key and composite descriptors. It
checks the source and canonical SQL in both assurance modes, invokes
the functions, inspects the DO sink and rolls back each observation.

| Control | Observations per spelling |
| --- | ---: |
| Matched inventory, exact returned pair and stored fields | 48 |
| Missing target at execution, SQLSTATE 42P01 | 48 |
| Wrong RETURN QUERY count or type, SQLSTATE 42804 | 32 |
| Multiple rows under INTO STRICT, SQLSTATE P0003 | 16 |

In the empty table inventory the checker supplies 44 missing-target
refutations and preserves four existing `relation_binding` failures.
The 16 cardinality controls use statically valid bodies. Their runtime
errors demonstrate why a successful body judgment does not guarantee
that STRICT receives one row.

```bash
python3 scripts/check_plpgsql_mutation_rows_cli.py --local-bin /path/to/postgresql/16/bin
```
