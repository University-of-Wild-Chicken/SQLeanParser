# Missing types in SQL and PL/pgSQL routine signatures

A routine needs every named type in its signature. Consider a database
where `public.missing` is an enum but `later` is absent.

```sql
CREATE FUNCTION f(a missing, b later) RETURNS int LANGUAGE sql AS 'SELECT 1'
```

With `pg_catalog` and `public` as the effective lookup path and both
namespaces closed, the checker reports `routine.missing_signature_type`
and identifies argument 2, `later`. A closed namespace promises a complete
inventory of visible types, including row types. The same check with an
open namespace defers. A qualified reference such as `public.later[]`
only needs `public` closed.

```json
{
  "tables": [],
  "typeCatalog": {
    "searchPath": ["pg_catalog", "public"],
    "closedNamespaces": ["pg_catalog", "public"],
    "enums": [{"schema": "public", "name": "missing", "labels": ["ready"]}],
    "relations": []
  }
}
```

The [signature checker](../SQLean/RoutineContract/SignatureInventory.lean)
uses the [header agreement check](../SQLean/RoutineContract/SQLSignature.lean)
for quoted SQL or PL/pgSQL definitions. It considers simple unmodified
type references in arguments, scalar and set results, and RETURNS TABLE
columns. It requires an existing initial-catalog signature or namespace
failure certificate. The explicit inventory may supply types that were
missing in that initial catalog. The checker therefore examines each
required reference again. A supplied relation, enum, other type, visible
table or stock name prevents the corresponding absence proof.

`Refusal.excludes` proves that no signature binding exists in a compatible
state, given the declared effective search path and complete type
inventories. The report identifies a missing slot and its lookup path.
It makes no prediction about which error PostgreSQL raises first.
The exclusion concerns registration. A PL/pgSQL body keeps its own
judgment, and no invocation is implied.

## Replay

The [gate](../scripts/check_signature_inventory_cli.py) pins 102 upstream
declarations, 64 SQL and 38 PL/pgSQL. With the two closed namespaces and
no supplied user types, 45 lack an argument type and 57 lack a result
type. The previous checker deferred all 102 in this environment.
PostgreSQL 16.15 rejects all 102 with `42704` in both source and rendered
SQL. The test rolls each definition back and never invokes it.
These results use a richer environment than `{"tables":[]}`.

```sh
python3 scripts/check_signature_inventory_cli.py --local-bin "$PG_BIN"
python3 scripts/check_signature_inventory_cli.py --local-bin "$PG_BIN" --binary "$PRIOR" --baseline
```
