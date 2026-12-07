# PostgreSQL 16 TRUNCATE contract

The `sqlean-pg16-truncate-v0.1` profile resolves each named table in a closed snapshot of ordinary, standalone user tables. It accepts multiple targets, `ONLY t`, `ONLY (t)`, `t *`, both identity modes and both dependency modes. Unqualified targets use the catalog’s `exposeUnqualified` flag. A schema qualifier resolves the physical table regardless of that flag. Database qualifiers and system namespaces require information outside this snapshot.

```sh
.lake/build/bin/sqlean --assurance contract --schema fixtures/crud/schema.json \
  'TRUNCATE TABLE ONLY users, users * RESTART IDENTITY RESTRICT'
```

A successful report includes the resolved `targetTables` in first-occurrence order, the requested `identityMode` and `dropBehavior`, empty output and collations, and an unchanged logical catalog. Repeating a table is valid. In the example, both occurrences identify `users` and contribute one entry. A zero budget or insufficient depth for the target list returns `inconclusive`.

The caller’s snapshot asserts the absence of foreign keys, partitions and inheritance edges. In that model, `CASCADE` adds no tables, `RESTRICT` finds no referencing tables, and `ONLY` and `*` have the same physical footprint. Catalog metadata the decoder cannot represent, including explicitly supplied inheritance or foreign-key fields, returns `unsupported`. Privileges, locks, triggers, sequence values and the execution of row deletion are external to the judgment.

[Declarative rules](../SQLean/TruncateContract/Spec.lean) · [Proof-producing checker](../SQLean/TruncateContract/Checker.lean) · [PostgreSQL integration checks](../scripts/check_truncate_cli.py)
