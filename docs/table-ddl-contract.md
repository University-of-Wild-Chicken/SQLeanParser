# PostgreSQL table DDL catalog transitions

The `sqlean-pg16-table-ddl-v0.1` profile relates an initial table catalog,
a typed statement and its entire successor catalog. The Lean certificate
includes well-formedness, supported type and collation evidence for both
catalogs. The SELECT checker can consume the result. [Rules](../SQLean/DDLContract/Spec.lean)
and [checker](../SQLean/DDLContract/Checker.lean).

| Statement | Catalog transition |
| --- | --- |
| `CREATE TABLE [IF NOT EXISTS] t (...)` | Append a plain table of named built-in columns in a single externally resolved namespace. Column nullability and type modifiers are retained. An existing table with `IF NOT EXISTS` leaves the catalog unchanged. New constraints and default expressions are outside this rule. |
| `DROP TABLE [IF EXISTS] t [RESTRICT]` | Remove the unique exposed base table and its owned metadata. Absence with `IF EXISTS` leaves the catalog unchanged. |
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
association through `namedKeys`. The legacy CREATE profile uses the single-namespace catalog representation. Single-action ALTER statements are supported. CASCADE, multi-action phase ordering, type conversion and additional column alterations require further transition rules. ADD COLUMN assumes an available physical attribute slot; the snapshot omits PostgreSQL tombstones for previously dropped attributes.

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

The profile records stored integer-to-text generated expressions, TEXT column compression/storage, identity and serial ownership with sequence bounds, selected heap options, constant CHECK constraints, deferrable UNIQUE keys and supported B-tree or GiST exclusion constraints. Partitioned tables retain the strategy, physical attribute numbers, typed expression operands, operator classes and collations. The rules cover integer arithmetic, stock text substrings and casts of a row of integer fields to the table's own composite type. A closed tree of single-attribute integer RANGE or LIST partitions admits child tables with checked half-open ranges, deduplicated list values, NULL membership or a default bound. Adding a new explicit bound after a default partition requires table-content validation and returns unsupported. A generated sequence includes its dependency on the owning column. A serial column additionally retains its regclass-bound default. [Property rules](../SQLean/DDLContract/StorageProperties.lean)

The snapshot supplies the effective temporary namespace, schema/TEMP privileges, stock builtin visibility, tablespaces and table access methods. Registered inheritance sources must be permanent tables owned by the actor with no inherited CHECKs, generated fields, defaults, dropped slots or nondefault collations. Composite type shapes record usable standalone row types with unmodified attributes in physical order. Rules assume stock executable functions, operators and operator classes, default storage and tablespace settings, and an unchanged catalog while the command runs. Filesystem allocation, event-trigger effects and relation contents are external. A retained storage snapshot also protects subsequent ordinary mutation checks on tables with identity, generated, partition or deferred-key properties.

The native test executes all 50 concrete and 50 generated CREATE TABLE sources in a fresh transaction under PostgreSQL 16.15. Under its initialized schema, 23 concrete sources create relations and 27 have source-bound refutations with the observed SQLSTATE. Of the generated sources, 22 create relations, 26 have source-bound refutations and two wildcard-qualified target names produce PostgreSQL syntax errors. Each certified or refuted source is rendered and replayed. Accepted transitions are compared with `pg_class`, `pg_type`, `pg_attribute`, `pg_partitioned_table`, `pg_inherits`, `pg_sequence`, `pg_depend`, `pg_constraint`, `pg_index` and stored expression nodes. [Native test](../scripts/check_create_population_cli.py)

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
