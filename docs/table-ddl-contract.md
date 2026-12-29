# PostgreSQL table DDL catalog transitions

The `sqlean-pg16-table-ddl-v0.1` profile relates an initial table catalog,
a typed statement and its entire successor catalog. The Lean certificate
includes well-formedness, supported type and collation evidence for both
catalogs. The SELECT checker can consume the result. [Rules](../SQLean/DDLContract/Spec.lean)
and [checker](../SQLean/DDLContract/Checker.lean).

| Statement | Catalog transition |
| --- | --- |
| `CREATE TABLE [IF NOT EXISTS] t (...)` | Append a plain table of named built-in columns in a single externally resolved namespace. Column nullability and type modifiers are retained. An existing table with `IF NOT EXISTS` leaves the catalog unchanged. New constraints and default expressions are outside this rule. |
| `DROP TABLE [IF EXISTS] t` with optional `RESTRICT` or `CASCADE` | Remove the unique exposed base table and its owned metadata. Absence with `IF EXISTS` leaves the catalog unchanged. |
| `ALTER TABLE t RENAME TO u` | Replace the table name in its original position after checking the destination namespace. Preserve schema, exposure, all column declarations, keys and collations. |
| `ALTER TABLE t ADD [COLUMN] [IF NOT EXISTS] c type` | Append the declared column. Support nullable additions without a default, NULL defaults for nullable columns, and representable Boolean, integer or text literal defaults. NOT NULL additions need a supported non-null default. |
| `ALTER TABLE t DROP [COLUMN] [IF EXISTS] c [RESTRICT]` | Remove the column and its dependent table-local keys, index names and collation sidecar. Surviving components of a removed primary key remain NOT NULL. The catalog supports tables with at least one surviving column. |
| `ALTER TABLE t RENAME [COLUMN] a TO b` | Rename the column in its original position, update its references in primary, unique and named keys and in the collation sidecar, and preserve the remaining metadata and all other tables. |

The profile assumes a closed snapshot of independently droppable base tables.
Privileges, concurrent DDL, physical locks, inheritance, views, foreign keys,
extension membership and dependencies outside these tables require external
evidence. Existing defaults may be literals or NULL. The checker returns
Unsupported for expressions that might depend on other objects. Catalog names
must fit the native 63-byte identifier limit and user columns must avoid
PostgreSQL system-column names.

The input records resolved unqualified visibility. A table with a schema can
be renamed or dropped when it is exposed by its unqualified name. If removal
or a table rename could reveal another table of the same name, the checker
returns Unsupported. A new relation name requires a collision-free namespace
in which all key-backed index names are registered. The checker also considers index names in other schemas when a rename could change visibility. The input carries that
association through `namedKeys`. The legacy CREATE profile uses the single-namespace catalog representation. DROP TABLE CASCADE has the same successor as RESTRICT when the only dependencies are table-local. Cascading through external objects needs a dependency inventory. Multi-action ALTER scheduling and conversion of stored data need additional evidence. ADD COLUMN assumes an available physical attribute slot; the snapshot omits PostgreSQL tombstones for previously dropped attributes.

A multi-action ALTER first needs to open its target. The closed
standalone profile can establish `42P01` before planning any column
actions. This requires a supplied snapshot with only the compact fields
(`tables`, `collations`, `rawModeVariables`), an exact non-stock name,
no visible table, full key-index registration and no index of that name.
The [lookup proof](../SQLean/DDLContract/Spec.lean) excludes both ways
a name can be occupied in this profile. An omitted snapshot, other
namespace objects, a possible index, an occupied target or `IF EXISTS`
needs separate treatment. The
[paired regression](../scripts/check_table_shape_failures_cli.py)
checks 55 upstream multi-action statements against PostgreSQL 16.15
with the empty standalone catalog and tests the boundaries of this rule.

The `tableNamespace` snapshot enables unqualified and schema-qualified ordinary CREATE TABLE. It supplies the effective creation schema, search path, CREATE privileges and relation and type names. The rule checks collisions, allocates the table row and array type names, derives the primary and unique index names and records column nullability. It recomputes visibility for shadowed tables after allocating a table or key index. Its successor can be passed to another CREATE. Stored defaults, names requiring type relocation and equivalent key definitions requiring index coalescing remain outside this rule. [Schema-aware creation rules](../SQLean/DDLContract/SchemaCreateSpec.lean) · [Native creation checks](../scripts/check_schema_table_cli.py)

Run `sqlean --assurance contract --schema catalog.json 'ALTER TABLE t RENAME TO u'`.
A valid report includes `outputCatalog`, `catalogUnchanged` and
`externalConditions`. The ordered tables and optional global collation snapshot
in `outputCatalog` can be supplied as the next command's schema. Rejected and
unsupported commands produce no successor catalog.

The native regression chains the CLI's successor snapshots and compares each step
to PostgreSQL 16 in a rolled-back transaction. It checks SQLSTATEs and native
table order, column order, names, types, nullability, defaults, key definitions
and collations. Run `python3 scripts/check_table_ddl_cli.py --local-bin /path/to/postgresql/16/bin`.

## Storage-aware CREATE TABLE

Supplying both `tableNamespace` and `tableStorage` selects `sqlean-pg16-table-storage-v0.1`. Its certificate relates the parsed CREATE TABLE definition to the successor table, type and relation inventories and the physical properties recorded in `tableStorage.stored`. The accepted forms include zero-column tables, permanent/temporary/unlogged persistence, temporary ON COMMIT actions, typed tables over a registered standalone composite, and LIKE or INHERITS over registered plain parents. The successor describes the session immediately after CREATE and before COMMIT. [Transition](../SQLean/DDLContract/TableStorageSpec.lean)

The profile records stored integer-to-text generated expressions, TEXT column compression/storage, identity and serial ownership with sequence bounds, selected heap options, constant CHECK constraints, deferrable UNIQUE keys and supported B-tree or GiST exclusion constraints. Partitioned tables retain the strategy, physical attribute numbers, typed expression operands, operator classes and collations. The rules cover integer arithmetic, stock text substrings and casts of a row of integer fields to the table's own composite type. A closed tree of single-attribute integer RANGE or LIST partitions admits child tables with checked half-open ranges, deduplicated list values, NULL membership or a default bound. Adding a new explicit bound beside a default partition requires the content evidence below. A generated sequence includes its dependency on the owning column. A serial column additionally retains its regclass-bound default. [Property rules](../SQLean/DDLContract/StorageProperties.lean)

The snapshot supplies the effective temporary namespace, schema/TEMP privileges, stock builtin visibility, tablespaces and table access methods. Registered inheritance sources must be permanent tables owned by the actor with no inherited CHECKs, generated fields, defaults, dropped slots or nondefault collations. Composite type shapes record usable standalone row types with unmodified attributes in physical order. Rules assume stock executable functions, operators and operator classes, default storage and tablespace settings, and an unchanged catalog while the command runs. Filesystem allocation, event-trigger effects and relation contents are external. A retained storage snapshot also protects subsequent ordinary mutation checks on tables with identity, generated, partition or deferred-key properties.

The native test executes all 50 concrete and 50 generated CREATE TABLE sources in a fresh transaction under PostgreSQL 16.15. Under its initialized schema, 23 concrete sources create relations and 27 have source-bound refutations with the observed SQLSTATE. Of the generated sources, 22 create relations, 26 have source-bound refutations and two wildcard-qualified target names produce PostgreSQL syntax errors. Each certified or refuted source is rendered and replayed. Accepted transitions are compared with `pg_class`, `pg_type`, `pg_attribute`, `pg_partitioned_table`, `pg_inherits`, `pg_sequence`, `pg_depend`, `pg_constraint`, `pg_index` and stored expression nodes. [Native test](../scripts/check_create_population_cli.py)

### Supplying the index order for a self-referencing foreign key

For an explicit `REFERENCES` column list PostgreSQL matches the set of key columns, independent of their order. INCLUDE columns do not participate. PostgreSQL skips deferrable indexes and chooses the first eligible immediate unique index in ascending index OID order. A reference without a column list uses the primary key. See PostgreSQL 16.15 [transformFkeyCheckAttrs](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/tablecmds.c#L10962-L11097) and [RelationGetIndexList](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/utils/cache/relcache.c#L4524-L4530).

For example, both unique indexes in this definition can support the foreign key.

```sql
CREATE TABLE parent (
  a int, b inet, x int, y inet,
  UNIQUE (a,b), UNIQUE (b,a),
  FOREIGN KEY (y,x) REFERENCES parent (b,a)
) PARTITION BY HASH (a);
```

The storage profile can certify this transition under an explicit allocation assumption.
Add the following member to the input `tableStorage` object alongside the usual storage facts.

```json
{
  "indexOidOrder": {
    "target": ["public", "parent"],
    "entries": [["parent_b_a_key", 16394], ["parent_a_b_key", 16392]]
  }
}
```

Each entry is a pair of the physical index name and a proposed `pg_index.indexrelid`.
Supply each primary and unique index of the newly created table exactly once.
The target must match the resolved schema and table. Names and OIDs must be distinct,
with [normal OIDs](https://github.com/postgres/postgres/blob/REL_16_15/src/include/access/transam.h#L165-L185) between 16384 and 4294967295 inclusive. Only the relative OID order
affects selection. The example selects `parent_a_b_key` even though it appears second
in the JSON array. The successor stores its name in the foreign key's
`foreignKey.referencedIndex` and discards the allocation assumption after creation.

PostgreSQL assigns these OIDs during creation. The example numbers are illustrative.
The result is conditional on the relative order being realized, as recorded in
`externalConditions`. The rule makes no forecast of physical allocation. Without a
complete and unambiguous order, a choice between multiple eligible indexes remains
unsupported. A single eligible index needs no extra input. The
[paired native checks](../scripts/check_supplied_table_declarations_cli.py)
read independent OID assignments in rolled-back transactions and compare the
selected index against `pg_constraint.conindid`.

### Checking an existing default partition

A new range or list bound can displace rows from the default partition.
PostgreSQL first [checks for overlapping bounds](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/tablecmds.c#L1067-L1079)
and then [checks the default partition](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/partitioning/partbounds.c#L3041-L3180).
A structural overlap gives SQLSTATE `42P17` even when the new bound would also capture existing rows.

For a closed tree of plain permanent leaves partitioned by one int4 column,
the distinct values of that column in the default leaf suffice to check this step.
For a root `public.p` with key `k` and default partition `public.fallback`,
the input `tableStorage` object may include the following member.

```json
{
  "defaultPartitionKeys": {
    "parent": ["public", "p"],
    "partition": ["public", "fallback"],
    "column": "k",
    "values": [11, 20, null]
  }
}
```

The caller must supply the complete distinct projection at the bound check,
including SQL NULL as JSON `null` when present. An empty array asserts that
the leaf is empty. This projection can come from
`SELECT DISTINCT k FROM ONLY public.fallback` with complete row visibility
and protection against intervening writes. The checker verifies the named
parent, direct default leaf, key column, sibling bounds, int4 range, nullability
and consistency of the keys with the existing tree. It relies on the caller for
completeness and freshness. Both successful checks and row-conflict rejections
report this condition.

For `FOR VALUES FROM (12) TO (20)`, the example above permits creation because
the upper endpoint is excluded and NULL stays in the default leaf. Adding 12
or 19 to the projection instead gives SQLSTATE `23514`. A LIST bound
containing NULL can capture a NULL key. Missing or inconsistent projections
leave the data-dependent check unsupported. Nested, foreign and indexed leaf
layouts require other evidence. A successful creation consumes the projection.

### Identity columns after creation

Pass the complete `outputCatalog` from CREATE TABLE as the next statement's
schema. The [identity rules](../SQLean/DDLContract/TableStorageSpec.lean)
require a single ordinary permanent heap, its owned sequences, its row
and array types and no other relations or types in its schema.
Supported columns are unmodified smallint, integer, bigint,
text and boolean. An identity requires a non-null integer column, a matching
attribute entry and an internal sequence dependency with legal parameters.
The storage record must describe all identities exactly. The identity
inventory may be empty between DROP IDENTITY and ADD IDENTITY. Additional
indexes, foreign keys, generated expressions, inheritance, partitions,
default expressions and partial inventories require other rules.

For example, use the result of the first statement when checking the second.

```sql
CREATE TABLE ids (id integer GENERATED ALWAYS AS IDENTITY, note text);
INSERT INTO ids OVERRIDING SYSTEM VALUE VALUES (8, 'x'), (DEFAULT, 'y');
```

The INSERT reports `identityDefaults` equal to `[[], ["id"]]`. The first
row keeps the supplied ID and the second uses the sequence. With
`OVERRIDING USER VALUE` both rows would use the sequence. Omitting the
override in this example gives SQLSTATE `428C9`. A `GENERATED BY DEFAULT`
column accepts explicit values without an override. These decisions follow
the [PostgreSQL 16.15 rewrite rules](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/rewrite/rewriteHandler.c#L837-L952).

Each inner list gives the identity defaults in column order for one VALUES
row. UPDATE supplies a single template for every affected row. DELETE has
no assignment templates. The profile checks simple literal assignments,
DEFAULT, omitted trailing columns and explicit target lists without FROM,
USING, WHERE, RETURNING or ON CONFLICT. The declaration catalog stays
unchanged. Sequence values and row checks remain external. For example,
an explicit NULL in a BY DEFAULT column passes rewriting and fails the
NOT NULL check when a row is written. The
[paired native test](../scripts/check_supplied_table_declarations_cli.py)
separates Parse/Describe from execution to check this distinction.

Single-column ALTER actions can rename the column, switch its generation
mode, add or remove identity and drop the column. ADD IDENTITY requires
a NOT NULL integer column without an existing identity and CREATE
privilege on its schema. It uses default sequence settings. Renaming preserves the physical
sequence name. Dropping identity preserves NOT NULL while removing the
[internal sequence dependency](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/sequence.c#L1505-L1522)
and [owned sequence](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/tablecmds.c#L7595-L7661).
DROP TABLE additionally removes the table, its row type and the companion
array type. The successor projects live columns. Physical dropped slots and
sequence counters are outside this profile. DDL decisions assume ownership
and no unrecorded dependents, rules, row security, triggers or concurrent
changes. A second, independent DDL snapshot needs its own consistency check.

## Relation alterations

The `sqlean-pg16-relation-alterations-v0.1` profile takes a `relationAlterState`
snapshot and returns `outputRelationAlterState`. The parser represents ALTER TABLE,
INDEX, VIEW, MATERIALIZED VIEW, FOREIGN TABLE and SEQUENCE targets, including
tablespace-wide selection, partition attachment and detachment, typed identity
edits, USING expressions, constraints and foreign options.

The checker resolves each target before inspecting its edits. It models a
guarded missing table as a successful no-op and records PostgreSQL SQLSTATEs
for rejected targets and supported edits. Its successor projection includes
physical column ordinals, generated defaults, constraint validation and
deferrability, relation and TOAST options, and foreign-table and column options.
Actions requiring an unmodeled table rewrite, sequence or partition dependency,
constraint expression, or combined ALTER pass report the corresponding obligation.

The native replay checks all 100 pinned examples, including the syntax error,
and 38 controls in rollback scopes. It compares original and canonical PostgreSQL
outcomes, projected catalog rows, and a Lean no-successor proof for each
rejection classified by the relation alteration profile.

```bash
python3 scripts/check_relation_alterations_cli.py --local-bin /usr/lib/postgresql/16/bin
```

### Supplied heap metadata

A table name in `relationAlterState.closedNames` permits a missing-target
decision after search-path lookup. With an open name, even `IF EXISTS` still
requires a catalog lookup. The optional object
`relationAlterState.relationships.environment` supplies additional facts for
owner checks and heap edits. The following fragment abbreviates the role
list and assumes no collation named `example`.

```json
{
  "actor": "owner",
  "sessionRole": "owner",
  "roles": ["owner"],
  "independentHeaps": [[{"schema": "public", "name": "items"}, "owner"]],
  "stockScalars": true,
  "closedCollations": ["example"],
  "collations": []
}
```

Supply the complete role list and every visible collation for the closed
names in the database encoding. Each independent heap entry pairs a registered
table with its exact owner and asserts that it has no unlisted dependencies.
The checker also consults the physical attributes, inheritance links, indexes,
constraints, defaults, row information and persistence. It reduces a leading
`SET LOGGED` followed by one supported edit only when the supplied heap is
already permanent and the first action requires no rewrite.

PostgreSQL transforms `USING` before it looks up the column being altered.
The checker follows the same initial expression order as domain defaults and
CHECK constraints. For an integer column on an empty, independent heap it
also checks bounded decimal assignment, including rounding at the upper
integer limit. Dropping a column preserves its physical slot, so a later
addition reusing that name receives a new ordinal. Each script statement
uses its own input snapshot. To check consecutive changes, feed each
successful `outputRelationAlterState` to the next `statementContexts` entry.

The production gate checks 234 source and canonical pairs on an absent
target and two ordinary heap layouts, with 35 additional controls. The
concurrent detach probe runs at top level against a verified absent or
nonpartitioned target in a disposable PostgreSQL 16.15 cluster. The other
production probes run inside rollback scopes.

### Relation settings and persistence

With only a table list, the parser returns a
`relation-setting-prerequisites` contract. Its `eligibleKinds` field gives
necessary PostgreSQL relation kinds for the entire command. The actions
appear in source order. A statistics ordinal needs an index expression,
so no single kind can satisfy both `SET LOGGED` and `ALTER 1 SET STATISTICS 1`.
Unknown storage strategies and compression methods can also eliminate all
kinds. A listed kind still needs matching columns, privileges, dependency
information and any required build features.

`RelationSettingsContract.no_certificate_of_impossible` proves that an
empty list rules out every successful transition when the target is required.
The diagnostic `relation_settings.impossible` leaves the first SQLSTATE
open. An earlier lookup can fail before the action is checked. When
`IF EXISTS` permits a missing target the resolution is `absence-only`.
A supplied inventory retains the ordered PostgreSQL checks. Invalid numeric
ordinals are rejected before lookup even for a missing target.

With the witness table supplied, 16 of the 98 generated pairs are excluded,
nine require absence and 73 require further lookup. With an empty
[closed table list](closed-alter.md), 66 more commands fail and three
guarded commands skip. The other 13 still require lookup. The twelve snapshots
give 192 failures for the 16 exclusions and nine successes on missing
targets for the guarded cases. Each other success on a present target
has a kind listed in the contract.

The `relationSettings` snapshot records the physical rows of a table and its
indexes. A persistence change requires each ordinary index row, matching
key positions and compatible initial persistence. Partial and expression
indexes require further rewrite information. Replica identity lookup uses
the target schema and distinguishes a missing closed name, a non-index
object, another table's index and an open name.

For tables with owned sequences, include the optional `sequenceLinks` array.
An entry identifies an owning relation, the physical column number, its
sequence in the same schema, and the `pg_depend` dependency code.

```json
{
  "sequenceLinks": [
    {"schema": "public", "table": "items", "column": 1,
     "sequence": "items_id_seq", "dependency": "i"}
  ]
}
```

The list must exhaust automatic (`a`) and identity (`i`) ownership edges for
the represented tables. A table persistence rewrite propagates to those
sequences and the registered indexes. A direct sequence change affects the
sequence alone. Repeating a table's existing persistence leaves an independently
changed sequence untouched. When the ownership inventory is omitted, a rewrite
that depends on it remains unsupported.

The settings gate compares 98 production pairs in twelve supplied catalogs
and a fresh database, plus 16 controls. Both gates exercise the original and
canonical SQL against isolated PostgreSQL 16.15 instances and compare
SQLSTATEs and successful catalog projections.

```bash
python3 scripts/check_relation_production_pairs_cli.py --local-bin /usr/lib/postgresql/16/bin
python3 scripts/check_relation_setting_pairs_cli.py --local-bin /usr/lib/postgresql/16/bin
```

### Table declarations and query destinations

The PostgreSQL 16.15 production-pair replay distinguishes the following inputs.

* A plain supplied `tables` snapshot uses the standalone profile. A missing
  unqualified ALTER target fails before column processing. DROP TABLE CASCADE
  removes only the table and its owned metadata. Missing key names, possible
  shadowing and stock relation names can require further lookup. Permanent
  zero-column tables reject ON COMMIT unless IF NOT EXISTS can skip the command.
* Adding `tableNamespace` establishes relation and type absence along the
  recorded search path. The path includes the implicit catalog. LIKE,
  INHERITS and PARTITION OF can fail on a missing parent. OF can fail on a
  missing type or an ordinary table row type. A schema outside the inventory
  still needs a schema lookup. Occupied destinations can skip creation
  before OF lookup when IF NOT EXISTS is present.
* Adding `tableStorage` establishes the current temporary namespace, access
  methods, tablespaces, and physical parent properties. For example,
  `CREATE TABLE dst OF missing_type ON COMMIT DROP` reports `42704` when
  the OF type is absent. PostgreSQL checks that type before ON COMMIT.
  On a same-named ordinary parent, the checker distinguishes missing
  column overrides, duplicate columns introduced by LIKE, and duplicate
  destination relations. A permanent heap cannot be the parent of a temporary
  partition (`42809`). A permanent or unlogged child instead reaches the
  parent-kind check (`42P17`) when the earlier checks succeed.
  A skipped statement leaves all three projections
  unchanged.
* A separate `relationAlterState` supplies physical attributes for ALTER
  COLUMN, including DROP DEFAULT, SET or DROP NOT NULL, and TYPE integer.
  An integer-to-integer-array change without a USING expression fails on
  the stock cast inventory. Verifying a new NOT NULL condition on existing
  nullable rows still needs a scan. DROP COLUMN CASCADE requires an
  independent heap and preserves the physical slot count.
* `materializationState` records visible stores and rows. Query and EXECUTE
  destinations with placement options also need `executeIntoState`.
  Occupancy precedes prepared-statement lookup. An unoccupied destination
  and an empty prepared registry yield `26000`. A source-free SELECT of
  literals, including an empty target list, allows an unlogged materialized
  view to be rejected during analysis before destination lookup.

The [native gate](../scripts/check_table_production_pairs_cli.py) pins
246 production pairs and 31 additional controls. Both renderings run in
rollback scopes. Each production pair
is observed with no target, with an empty table containing the referenced
integer column, and with a different column. The gate also checks the
fresh and tables-only projections, tests namespace-only lookups, and
compares successful successors. A zero-column SELECT with data produces
one empty tuple. WITH NO DATA produces no rows.

```bash
python3 scripts/check_table_production_pairs_cli.py --local-bin /usr/lib/postgresql/16/bin
```
