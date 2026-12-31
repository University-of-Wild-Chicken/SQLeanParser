# SQL validators with application types

A signature can name a type without saying what the type contains. Consider
a SQL function whose argument uses a domain.

```sql
CREATE FUNCTION keep_metric(v metric) RETURNS int
LANGUAGE SQL AS 'SELECT v';
```

With `{"tables":[]}`, the checker reports a valid projection under an
explicit type assumption. The `sqlSignatureAction.types` field requests
a visible, unconstrained `public.metric` domain over integer. PostgreSQL
can coerce its value to the declared result. Choosing a domain over date
instead produces `42P13`. In a fresh cluster without the domain, creation
fails earlier with `42704`.

The nested `signatureAssurance` retains the original [open type
request](sql-supplied-signatures.md), including each argument and result
position and the independent fresh-cluster refusal. The outer `sql-body`
judgment holds for the reported type and search path assumptions. Supplying
a namespace inventory, language snapshot or relation descriptor selects
its own rules.

## What the checker proves

The [Lean module](../SQLean/RoutineContract/SQLSignatureActions.lean)
constructs a catalog with stock PostgreSQL 16.15 objects and fresh type
identities. It uses private OIDs to witness distinctness. The JSON names
the required types and their layouts, so callers can identify the same
bindings without depending on local OID allocation. Array references
require the element's corresponding array type. The application
descriptors describe integer domains or freestanding composite types.
The effective search path starts with implicit `pg_catalog`, then `public`
and any extra application schemas.

The declaration checker requires a fresh signature, an ordinary owner,
CREATE and USAGE privileges, stock SQL language and validator, and
`check_function_bodies` enabled. OR REPLACE uses the fresh insertion
branch. The validator extracts and parses the AS literal and checks its
command against the typed routine. It handles scalar and positional
result assignment, explicit row casts, array append, parameter fields,
text length and concatenation, null tests and selected comparisons.
For a row constructor the validator checks each field against the
declared layout. That includes the output row of an INOUT procedure.
For a UNION of compatible projections, each ORDER BY position must
refer to a result column.
`Decision.registered_signature` proves agreement between the bound
header and the registered input and result OIDs and set flag.
`Decision.not_initial` separates this catalog from the bootstrap catalog.

When the first SQL range or INSERT target is absent, binding can fail
before the target list needs analysis. The checker follows a single
nonrecursive CTE or nested range only where the first lookup is fixed.
The `missingRelation` field records that lookup. The `42P01` decision
requires the displayed types and an otherwise empty application relation
inventory. `Outcome.rejection_excludes` rules out registration by the
same validator in that completion. Changing the relations can change
the result.

The same ordering matters when a body calls another routine or reads
a sequence. For example, in `SELECT measure_point(p)` the validator
can type the argument before discovering that no matching function
exists. It reports `missingRoutine` and `42883` under that assumption.
The checker excludes self-reference and names that could instead
resolve to a stock routine or a type conversion. For an integer
`generate_series` with a `nextval` target, the range binds first.
An absent sequence name then prevents conversion to `regclass` and
produces `missingRelation` and `42P01`.

## Replay against PostgreSQL 16.15

The [paired replay](../scripts/check_sql_signature_actions_cli.py) checks
67 distinct SQL declarations, with the original and canonical spellings,
both assurance tiers and the public typed script. The gate verifies the
earlier obligations and the two catalogs independently.

| Declaration check | Count |
| --- | ---: |
| Valid under the displayed type descriptors | 37 |
| Missing first relation under the displayed assumptions | 25 |
| Missing callee | 4 |
| Missing sequence for a regclass input | 1 |

The 37 successful registrations include 23 with composite layouts.
The replay compares every nominal argument and result in `pg_proc`
with the backend's `pg_type` OID or its corresponding array OID.
The independent fresh-cluster checks reproduce three missing schemas
and 64 missing types. Each native CREATE is rolled back. No upstream
routine is invoked. Separate controls call four small local functions,
change a domain base type, add a missing table and supply a composite field. Other controls
supply the missing callee and sequence and verify that PostgreSQL
rejects an out-of-range UNION ordinal with `42P10`. Successful registration
alone gives no guarantee about a later invocation.

```sh
python3 scripts/check_sql_signature_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/sql-signature-actions.json
```

Use `--before-outputs` with the preceding executable to verify 31
successes, 25 refusals and 11 deferrals. Use `--baseline` with the
earlier executable that deferred all 67 declarations.
