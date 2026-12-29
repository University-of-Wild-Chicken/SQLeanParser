# Required SELECT calls and recursive dependencies

The `sqlean-pg16-required-calls-v0.1` profile handles a subset of
previously unsupported SELECTs. Its [declarative rules](../SQLean/SelectContract/RequiredCalls.lean)
describe obligations on typed syntax. The [checker](../SQLean/SelectContract/RequiredCallLookup.lean)
returns a proof for each decision. The CLI reports `valid` or `invalid`
with `--assurance contract` and `checked` or `rejected` with
`--assurance checked`. Running out of search depth supplies no evidence.

## Recursive WITH under an empty table catalog

Use `--schema` with `{"tables":[]}`. Consider the following forward
dependency.

```sql
WITH RECURSIVE
  x(id) AS (SELECT * FROM y UNION ALL SELECT id+1 FROM x WHERE id < 5),
  y(id) AS (VALUES (1))
SELECT * FROM x;
```

The second CTE supplies constant rows and the first reads it directly.
With exactly two distinct bindings, the checker analyzes the provider
first. A positive `Ordered` judgment requires a complete `SelectValid`
derivation in that order. This example produces `analysisOrder` of
`["y","x"]` and one `int32` column named `id`. SQL rendering preserves
the written order. Stock expression, input and collation rules apply.

Two direct sibling reads in opposite directions would each require a
strictly lower rank. This contradiction yields `select.cte_cycle`.
The read proof follows unqualified table references through set operands
and stops at nested WITH scopes. The separate `select.recursive_count`
refutation requires a direct self-reference and a projected `COUNT(*)`
in the same SELECT of the recursive UNION arm. The rule leaves an
unqualified `sum(v)` open. A public scalar function of that name ahead
of pg_catalog can make a recursive query legal. The replay exercises
this case and checks that an ordinary zero-argument function named
`count` still cannot take the aggregate star.

## Required inputs under a supplied routine registry

The following separate schema closes the public routine inventory.

```json
{"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[]}}
```

The registry must be concrete and well formed. Listed routines must
belong to public. The unmodified pg_catalog precedes public, stock
expression and operator rules apply, and no additional type, conversion
or hook participates. A table list alone leaves these calls open.

* `select.unbound_call` rules out a required call by name. An unqualified
  name must be absent from both routine inventories and the stock type
  names. A single composite argument might allow field projection.
  The checker requires suitable non-composite syntax or, with an empty
  routine registry, an independent expression proof of a recognized
  non-record type without free uses. Other arities exclude projection.
* `select.missing_routine_input` requires one fixed stock signature at
  arity one with input `regclass` (OID 2205), no registered homonym and
  no competing type conversion. For a simple literal reference, only
  stock relation names may participate in its searched namespaces.
  This extra condition covers temporary objects, indexes and sequences.
  Numeric OIDs, mixed-case strings and system relations stay outside
  this rule. Adding a competing `public.nextval(text)` or supplying the
  missing table suppresses the refutation of `SELECT nextval('missing')`.

The `Analyzed` judgment requires bindings throughout mandatory parts of
the query. Each descent carries a proof that the parent needs the child.
For example, PostgreSQL analyzes the call in
`SELECT CASE WHEN false THEN app_demo('x') ELSE 'z' END` even though
the branch is never evaluated. The refutation establishes a necessary
failure. PostgreSQL may report an earlier diagnostic.

## PostgreSQL 16.15 replay

Run the [gate](../scripts/check_required_calls_cli.py) with
`--local-bin /path/to/pg16/bin --binary /path/to/sqlean`. Add
`--baseline` with the previous binary to verify the prior deferrals.
The gate compares original and canonical SQL in both assurance modes
for the changed statements. PostgreSQL receives Parse and Describe
without Bind or Execute for the tested queries.

| Schema | Selected upstream queries | New contract decisions | Unchanged |
|---|---:|---:|---:|
| Empty tables | 16 | 1 valid, 2 invalid | 13 |
| Empty tables and routine registry | 702 | 600 invalid | 102 |

This table records the original checkpoint. A later
[SELECT requirements profile](select-requirements.md) resolves three
of the 13 remaining compact controls. The gate keeps the other ten fixed
and replays all 13 with `--before-select-requirements`.

PostgreSQL accepted the forward dependency with column OID 23 and
reported `0A000` for mutual recursion and `42P19` for recursive count.
The registry supplies 553 missing-call and 47 missing-relation proofs.
PostgreSQL reported 402 instances of `42883`, 150 of `42704` and 48 of
`42P01`. All 600 stay unsupported with only an empty table list. The
prior checked tier had rejected the three recursive queries and 593
of the 600 registry queries, leaving seven registry cases unsupported.

The recursive changes include three controls from both earlier SELECT
dependency gates. The registry changes include 24 former range controls
from the [stock call inputs](stock-call-inputs.md) gate. Those gates
retain the old snapshots through `--before-required-calls`. The
populations overlap and use different schema assumptions.
