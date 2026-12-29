# Creating a table in one resolved namespace

With a compact catalog containing `{"tables":[]}`, the declaration below
allocates a heap, two key indexes and the row and array types. The
result reports `parts_pkey` on `(account, part)` and `parts_sku_key` on
`(sku)`. Both primary-key fields are nonnullable. The SKU remains nullable.

```sql
CREATE TABLE parts (
    account integer,
    part integer,
    sku text UNIQUE,
    PRIMARY KEY (account, part)
);
```

The profile `sqlean-pg16-isolated-table-create-v0.1` applies when the
[standalone table catalog](table-ddl-contract.md) describes one resolved,
writable destination namespace. Supply `tables` and optionally an empty
`rawModeVariables` list. Every existing table in that namespace must be
listed with unqualified visibility and all its key indexes named in
`namedKeys`. Existing table and index names both affect index allocation.
For instance, if a table already occupies `parts_pkey`, the first
available name for this primary key can be `parts_pkey1`.

## What the result assumes

* The namespace is the current session's temporary namespace for TEMP
  and an ordinary creation schema for permanent or unlogged tables.
  The actor has the required CREATE, TEMP and type privileges.
* No unlisted relations, sequences, type names or schema shadowing can
  affect this allocation. The stock PostgreSQL 16.15 types, default
  collations, heap, tablespaces and immediate B-tree keys apply. The
  compact catalog omits concurrent changes, hooks, locks and execution.
* `outputCatalog` is the logical table catalog immediately after CREATE.
  It may feed another compact check under the same namespace assumptions.
  `isolatedHeap` records the new table, persistence (`p`, `u` or `t`) and
  any action due at commit (`delete` or `drop`). For ON COMMIT PRESERVE
  ROWS the action is null. After COMMIT, account for the action before
  reusing the snapshot.

The rule handles fresh, unqualified permanent tables with keys and
temporary or unlogged heaps with or without keys. It accepts basic
built-in scalar columns and plain primary and unique declarations.
For an empty destination the separate
[registration profile](isolated-registration.md) can record stored
defaults, sequences, collations, named or deferred constraints and
partition keys. Guarded skips, inheritance, LIKE and typed tables
still require other judgments. A view can supply a LIKE source even
if the compact list contains no such table.

## Evidence

The [specification](../SQLean/DDLContract/IsolatedCreateSpec.lean) uses
representative schema labels for the single destination. Those labels
never appear as resolved caller identities. The
[checker](../SQLean/DDLContract/IsolatedCreate.lean) obtains the existing
[storage transition certificate](../SQLean/DDLContract/TableStorageSpec.lean)
and checks both compact environments. The Lean proofs establish a unique
compact output, preserve all prior table records, and equate the projected
column and key descriptors with the storage result. A separate equality
checks persistence, commit behavior, type origin and parentage.
Supply a [full namespace and storage snapshot](table-creation-prerequisites.md)
to check a particular physical placement.

The [PostgreSQL comparison](../scripts/check_table_shape_obligations_cli.py)
pairs both spellings of 328 upstream statements and seven generated
grammar examples. The upstream group has 129 permanent tables, 193
temporary tables and six unlogged tables. The generated examples add
six temporary tables and one unlogged table. In the preceding compact
catalog replay all 335 declarative checks deferred registration.
Of those, 123 already had a checked-mode acceptance without a successor
catalog. Both modes now report the same allocation. The native gate
compares the column types, nullability, index labels, key order,
persistence and row and array type names. Additional controls check
collisions, successor reuse, all three ON COMMIT actions and declarations
outside the profile. See the [Lean examples](../Tests/IsolatedCreate.lean).
