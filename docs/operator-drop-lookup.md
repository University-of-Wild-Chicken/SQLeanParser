# DROP lookup for aggregates and operators

Two forms of the same aggregate command illustrate why the order of
lookups matters. Assume the role lacks USAGE on `hidden` and the type
`missing_t` is absent from every schema on its effective search path.

```sql
DROP AGGREGATE IF EXISTS hidden.foo(missing_t);
DROP AGGREGATE IF EXISTS hidden.foo(integer);
```

PostgreSQL 16.15 skips the first command. The missing input type ends
the search before PostgreSQL looks up `hidden.foo`. The second command
resolves the integer type and fails with `42501` on the schema.

## Inventory

The [operator and aggregate contract](operator-aggregate-ddl.md) accepts
an optional `operatorObjectState.schemas` array with **all** schema names
in the database. The existing `operatorObjectState.catalog.usableSchemas`
array records the complete set on which the role has USAGE. A caller can
obtain both arrays together.

```sql
SELECT array_agg(nspname ORDER BY nspname) AS schemas,
       array_agg(nspname ORDER BY nspname)
           FILTER (WHERE has_schema_privilege(oid, 'USAGE')) AS usable
FROM pg_namespace;
```

A supplied schema list must include `pg_catalog`, all owned and accessible
schemas, and every schema referenced by operator rows, type rows, routine
rows and column anchors. The checker rejects duplicate names as evidence
of closure. If the caller omits the list, an explicit name outside
`usableSchemas` can indicate either an absent schema or denied USAGE.
The checker defers such a lookup. The alias `pg_temp` still requires the
session binding. Schema coverage does not close the operator name set,
the type names or the routine overloads.

## Judgment

The [Lean specification](../SQLean/OperatorObjectContract/Spec.lean)
uses the same input-type lookup for ordinary and explicitly named
aggregate arguments. After resolving all input OIDs in order, it looks
up the qualified routine and checks its kind. The theorem
`aggregate_skip_iff` requires IF EXISTS and one of three lookup failures
for a skip. They are an absent type (`42704`), absent schema (`3F000`)
or absent overload (`42883`). A wrong object kind, a permission error or
insufficient evidence cannot establish a skip. The
[checker](../SQLean/OperatorObjectContract/Checker.lean) preserves
ownership and dependency checks for a live aggregate.

Operator lookup has a different rule. With IF EXISTS, PostgreSQL treats
a missing operand type as an absent operand and continues. In particular,

```sql
DROP OPERATOR IF EXISTS public.##-##(missing_schema.x, integer);
```

can **delete a prefix operator** with right argument `integer`. The test
creates that operator and compares the output inventory with the live
catalog after deletion. Denied USAGE still aborts lookup. A missing
schema on the operator name itself gives an unguarded binary operation
the missing-operator error `42883`. A missing schema on an unguarded
operand type gives `3F000`.

## PostgreSQL replay

The [native comparison](../scripts/check_operator_drop_lookup_cli.py)
uses the [previous 73 pairs](corpus/typed-coverage-v0.37/2026-12-23-object-removal/operators.json).
They include 42 operator and aggregate commands plus 31 class and family
commands. Each row below counts each command once. The two spellings
and the two roles give the same decisions in these setups.

| Inventory and parser | Skipped | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| Previous parser with original facts | 8 | 56 | 9 |
| Current parser with original facts | 9 | 58 | 6 |
| Current parser with closed schema names | 14 | 59 | 0 |

The previous facts already settle three input-type lookups. For the
remaining six commands the initial cluster lacks the named schemas.
After creating those schemas without granting USAGE, the ordinary role
receives six `42501` errors. After the grant, five commands skip and
one reports `42883`. All 73 commands still defer with only an empty
table list.

The test also runs 26 adjacent controls and inspects each successful
catalog inside a transaction that rolls back. Ten succeed, including
two forms of a prefix operator deletion and one mixed aggregate
deletion. Sixteen fail. Separate partial and inconsistent inventories
ensure the checker withholds an unsupported successor.

Run from the repository root with psycopg 3 and PostgreSQL 16.15 binaries
in `$PG_BIN`. Use `--baseline` with the previous executable to verify
the original nine deferrals.

```sh
python3 scripts/check_operator_drop_lookup_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/operator-drop-lookup.json
```
