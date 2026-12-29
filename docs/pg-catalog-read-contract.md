# PostgreSQL catalog reads and backend function descriptors

With just `{"tables":[]}`, the checker can derive [conditional catalog
reads](catalog-projection.md) if the named stock relations are visible
and unshadowed. The explicit inventory described below takes precedence
whenever it is supplied.

The `sqlean-pg16-system-catalog-v0.1` judgment checks SELECTs over the 33 live
attributes of `pg_class`, four of `pg_namespace` and 22 of `pg_stat_activity`.
The caller supplies `postgresSystemCatalog` with the relation kinds and ordered
attributes captured on PostgreSQL 16. Each attribute carries its type schema,
name, OID, typmod, nullability and collation. The decoder compares the complete
inventory with the registered rows.

The effective search path determines `pg_table_is_visible` for each relation.
An exposed application table retains unqualified lookup when it shadows a
stock relation. Explicit `pg_catalog` references still address the stock
relation. Conflicting visibility declarations and competing stock function or
operator names in application schemas produce `unsupported`. A successful read
carries a SELECT derivation over the registered relations and its own CTEs.

A wildcard returns every registered attribute. OID 26 and the internal
one-byte `"char"` (OID 18) preserve their wire identities. For equality with a known
OID, an unknown literal can take the OID type subject to input validation.
The internal char comparison distinguishes
unknown string coercion to char from the implicit char-to-text cast for a
known TEXT operand. Fields such as `xid`, `aclitem[]`, `inet` and
`pg_node_tree` keep their native types. Operations without a modeled signature
return `unsupported` within this catalog profile. Explicit system-column reads,
general system-relation/application joins and catalog mutation are outside the
current read rules.

With exact argument OIDs, the scalar checker recognizes `pg_backend_pid()`,
both the one-argument and explicit INT8-timeout forms of `pg_terminate_backend`,
and `to_regclass(text)`. The last returns nullable REGCLASS (OID 2205).
The `sqlean-pg16-backend-void-v0.1` profile derives the top-level pseudo-type
VOID (OID 2278) for `pg_advisory_xact_lock(bigint)` and `pg_notify(text,text)`.
It checks each argument’s binding, type, collation and parameter position. A single
set-returning CTE may supply the input rows. The VOID descriptor is separate
from the ordinary scalar, array and cast rules. These contracts assume the
stock function namespace and make no claim about privileges or operational effects.

The native gate checks source and rendered row descriptions and inferred
parameter types on seven unchanged River and Temporal queries. The Temporal
termination query and the River lock and notification queries receive PostgreSQL
Parse and Describe only. River’s `indexesExist` combines an UNNEST CTE with a
correlated catalog subquery and remains unsupported. See the [native gate](../scripts/check_pg_system_catalog_cli.py)
and [snapshot extractor](../scripts/application_system_catalog.py).
