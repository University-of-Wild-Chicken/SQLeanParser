# CREATE TABLE in a selected empty schema

For an explicit `{"tables":[]}` descriptor, consider the following SQL.

```sql
CREATE TABLE "S 1".sales (
    id bigserial PRIMARY KEY,
    n text
);
```

Under `sqlean-pg16-standalone-placement-v0.1`, the answer is conditional
on `"S 1"` existing as an empty, writable and visible creation schema.
The report names `"S 1"` in `externalConditions`, `tableRegistration.requiredSchema`
and `tableRegistration.table.schema`. It records the `sales_id_seq`
sequence, `sales` table and `sales_pkey` index, together with the row
type `sales` and its array type `_sales`. The column `id` becomes a
nonnullable bigint with an automatic sequence dependency.

An empty table list cannot establish whether that schema exists.
PostgreSQL reports SQLSTATE `3F000` if it is absent. The comparison
gate checks the same SQL both with and without its named destination.
Supply a [namespace and storage inventory](table-creation-prerequisites.md)
to check against a specific physical placement.

## Scope

* The compact input contains exactly an empty `tables` list and optionally
  an empty `rawModeVariables` list. Missing input, nonempty tables and
  partial namespace or storage inventories cannot invoke this rule.
  Earlier [isolated heap](isolated-table-create.md) and
  [registration](isolated-registration.md) judgments keep precedence.
* The caller supplies the creation and visibility assumptions stated
  in the report. A regular named target is the active creation schema.
  For TEMP and the `pg_temp` alias the target is this session's temporary
  schema. An unqualified name has a null `requiredSchema`.
  `sessionTemporary` identifies the effective placement. Internal labels
  for an unnamed destination and a backend's temporary slot are private.
* Required privileges and stock PostgreSQL 16.15 functions, types, casts,
  operators, collations, operator classes, heap and tablespaces apply.
  No additional objects or schema shadowing can affect lookup. An
  unavailable user-defined type or sequence cannot be inferred from
  the empty table list.
* The [storage transition](../SQLean/DDLContract/TableStorageSpec.lean)
  must check the complete declaration. Eligible cases include built-in
  and serial columns, selected stored defaults, CHECK with NO INHERIT,
  PGLZ compression, primary and unique indexes with included attributes,
  partition roots and references to the newly created table itself.
  A foreign key can use only a matching immediate local key. Unresolved
  index order, third-party references, guarded skips and copying a
  different table remain outside the rule.
* `catalogUnchanged` is false. The result gives a physical registration
  before commit actions. It does not expose a reusable `outputCatalog`.
  The report describes serial defaults by their owned sequence. A
  self-reference uses the same schema marker as its table. Actual row
  writes, evaluation of defaults, sequence values, other transactions,
  locks and hooks are outside this judgment.

## Proof and comparison

The [specification](../SQLean/DDLContract/StandalonePlacementSpec.lean)
requires a fresh opening at the selected destination and one certified
storage transition. The proofs establish the unique table and storage
row, the binding of an explicit ordinary schema and the necessity of
that schema in any applicable storage inventory. They also establish
the owner of each sequence and the immediate key supporting each
self-reference. The [checker](../SQLean/DDLContract/StandalonePlacement.lean)
excludes any prior declaration refutation. The proof concerns these
registration rules. It makes no claim that other operations on the new
column types are supported.

The [comparison gate](../scripts/check_standalone_placement_cli.py)
checks both SQL spellings, typed trees and direct assurance modes for
178 upstream statements under the compact descriptor. The preceding
declarative results deferred 148 as `ddl_shape` and 30 as
`environment_type`. Checked mode deferred 142, accepted six through
the expanded checker and rejected 30 type declarations through that
checker. The 30 corrected checked results include serial, OID and XML
columns. All 178 registrations matched PostgreSQL 16.15 under the
reported conditions.

| Property of the 178 declarations | Count |
| --- | ---: |
| Permanent / temporary / unlogged | 149 / 23 / 6 |
| Unqualified / ordinary named schema / pg_temp | 117 / 59 / 2 |
| Ordinary heaps / partition roots | 157 / 21 |
| Tables with automatic sequences | 32 |
| Automatic sequences | 36 |
| Tables with written defaults | 16 |
| Self-referencing foreign keys | 12 |

These categories overlap. The 59 ordinary named destinations include
three in `public`. The gate also tests all 59 in a rollback transaction
with the respective schema absent. Of these, 56 required a schema
outside the initial database. The separate generated input 1264
registers `CREATE TABLE witness_1 () WITHOUT OIDS`. The gate also
tests 32 combinations of declarations and schemas, 20 boundary cases
and variants with incomplete inventory data. Those tests are separate
from the upstream count.
