# Source tables for indexes and extended statistics

For example, consider these statements with `{"tables":[]}`.

```sql
CREATE INDEX IF NOT EXISTS recent ON orders (ordered_at);
CREATE STATISTICS IF NOT EXISTS by_customer ON customer, region FROM orders;
```

Both require a source table even when an existing object might let the
command skip creation. Under the closed table assumptions, the checker
reports `stored.missing_table` for each. The report identifies the
target, records `resolution` as `closed-tables` and specifies the
assumptions in `externalConditions`. It leaves the first SQLSTATE open.
For example, a missing schema can prevent lookup of the table.

## When this applies

Supply a complete list of standalone user tables, including their schema
names, unqualified visibility, user columns and named constraint indexes.
The only optional top-level field here is an empty `rawModeVariables`
list. The catalog must pass the environment and isolated-table checks.
No omitted temporary relation, materialized view or other indexable
object may supply the target. A partial export of a database does not
satisfy these assumptions.

The checker leaves reserved schemas, stock relation names, possible
constraint index collisions and hidden same-name sources outside the
missing-table rule. With a matching table, a plain column index can
also fail with `stored.missing_key` or `stored.missing_include`.
System columns are excluded from this check. Extended statistics use
a different order of checks. An existing statistics name can let a
guarded command skip validation of a bare column.

## Evidence

The [independent rules](../SQLean/StoredTarget/Spec.lean) prove that no
index or statistics certificate can supply the missing target while the
table list stays fixed. The proof quantifies over the remaining index,
layout and ownership data. The [checker](../SQLean/StoredTarget/Checker.lean)
also proves that normalization for concurrent builds or a registered
integer operator class preserves the plain index obstruction.

The [PostgreSQL replay](../scripts/check_stored_targets_cli.py) pins
807 accepted statements from the upstream scripts. On a fresh database,
762 of the 791 new failures report a missing relation and 29 report a
missing schema. The other 16 keep their previous judgments. With a table
present, five missing-column examples fail and five guarded controls
succeed. Additional cases check visibility, namespace and schema limits.

See [column indexes](create-index-contract.md) and
[stored expressions](stored-expressions.md) for the richer catalogs
used to verify successful definitions.
