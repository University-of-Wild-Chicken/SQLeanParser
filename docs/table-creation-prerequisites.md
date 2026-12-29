# CREATE TABLE prerequisites and supplied catalogs

For a compact descriptor such as `{"tables":[],"rawModeVariables":[]}`,
the parser can rule out some CREATE TABLE declarations without looking
up a type, parent table or destination schema. The
[Lean declaration rules](../SQLean/DDLContract/CreationPrerequisites.lean)
separate a possible `IF NOT EXISTS` skip from the requirements for a
fresh table. A refusal excludes a certificate of the
[storage-aware table contract](../SQLean/DDLContract/TableStorageSpec.lean).
It leaves the first server error open. A missing parent, schema privilege
or existing relation may take precedence.

For fresh tables with simple keys, temporary tables and unlogged heaps,
the [isolated creation profile](isolated-table-create.md) can establish
a successful transition when the compact list describes the whole
destination namespace. This includes seven of the generated cases
in the native regression below. For explicit empty inventories the
[standalone placement rule](standalone-placement.md) also covers the
generated WITHOUT OIDS declaration and selected fresh tables in named
schemas. The report gives the placement and privilege assumptions
for each result.

The `staticContract` of kind `table-prerequisites` identifies the target,
table origin, source names, temporary placement requirement and explicit
method or tablespace. A deferred registration lists `tableNamespace` and
`tableStorage` as its obligations. An omitted schema uses the separate
initial-catalog checks.

| Diagnostic | Reason an unconditional declaration cannot succeed |
| --- | --- |
| `ddl.check_default` | A table CHECK uses DEFAULT as its condition |
| `ddl.bound_default` | A list or range datum uses DEFAULT |
| `ddl.repeated_parent` | The same table appears twice in INHERITS |
| `ddl.repeated_override` | The same column is specified twice in a typed table |
| `ddl.temporary_parent` | A temporary partition would occupy its parent's session-local name |
| `ddl.heap_option` | A bare option is unknown to the stock PostgreSQL 16 heap |
| `ddl.heap_setting` | A heap setting has a forbidden name, value or repetition |
| `ddl.column_rules` | A default, identity or generation clause blocks the declaration |
| `ddl.partition_rules` | The partition key, constraints or access method block registration |
| `ddl.bound_shape` | No parent can admit this hash bucket or range interval |
| `ddl.storage_shape` | A column declaration or the partitioned table conflicts with its physical settings |
| `ddl.field_binding` | The written fields cannot satisfy a generation expression, CHECK or partition key |

These rules assume a stable search path, standard heap options and no
intervening DDL, hooks or event triggers. The partition rule also covers
a same-name partition with an ON COMMIT clause, which requires a temporary
target. A temporary target alone can be valid even when TEMP is omitted.
For example, a session can select its existing temporary namespace as the
creation schema and find a composite type of the same name in a later
schema.

## Checks before a fresh registration

The [declaration conditions](../SQLean/DDLContract/TableStorageSpec.lean)
apply to every fresh target. A guarded command can skip an occupied
target before these checks, so a compact snapshot leaves it open.

* Heap settings use the stock option inventory and the storage checker's
  value rules. Unsupported numbers such as exponents or decimal values
  that can round back to the limit remain open. Repeated `fillfactor`
  and a request to create a table with OIDs cannot succeed.
* A column has at most one source for a default, including an implicit
  serial default, identity or generation expression. Identity conflicts
  with explicit NULL. A partition cannot introduce an identity in a
  column override. A variable or subquery reached by the first-input
  traversal prevents a table default. The generation checks also rule
  out direct window row numbering and certain subqueries.
* A partitioned table cannot specify an access method, ordinary
  inheritance, exclusion constraints or a noninheritable check. List
  partitioning needs a single key. Every bare partition attribute must
  occur in each declared primary or unique key. A parenthesized expression
  can reduce to an attribute, so its appearance alone does not establish
  a missing key.

The [declaration regression](../scripts/check_table_declaration_defects_cli.py)
compares both spellings of 47 PostgreSQL 16.15 regression statements under
`{"tables":[]}` and with an explicit empty raw-mode variable list. Nineteen
fail on storage settings, 17 on column rules and 11 on partition rules.
All fail on an empty database and all fail with `3F000` when no creation
schema is selected. Their guarded variants fail on fresh names and
preserve the original relation on occupied names. Sixteen accepted controls
check that valid declarations stay possible. This sample differs from
the generated adjacent-rule tests below.

## Which fields can an expression use?

The [field checks](../SQLean/DDLContract/DeclarationShape.lean) require
an ordinary table with a complete list of distinct user columns. They
leave extra fields from LIKE, INHERITS and typed tables to catalog checks.
They follow selected expressions in the current row namespace. A generation
expression cannot read another generated field, itself or the entire row.
A partition key cannot use a generated field, even through a whole-row
reference. A CHECK can read a generated field. CHECK and generation
expressions may also refer to `tableoid`.

For example, with a plain column `a` and a generated column `b` in table
`t`, `PARTITION BY RANGE ((t IS NOT NULL))` reads the whole row. That
fails. If a column is itself named `t`, PostgreSQL resolves the name to
that column first. Also, `a(t)` can project just the ordinary column
`a`. The checker preserves those possibilities. The
[Lean examples](../Tests/TableShapeFailures.lean) cover these cases and
the guarded skip.

## Physical settings and partition bounds

The checker rules out unknown stock compression methods, a fillfactor
on a partitioned table and incompatible settings for selected fixed-size
SQL types. It defers type names that require catalog lookup. A hash
partition needs a positive modulus greater than the remainder. Range
endpoints need equal arity, disallow NULL and must repeat an unbounded
marker throughout the remainder of an endpoint. A range starting at
MAXVALUE or ending at MINVALUE in its first key cannot contain any values.

The [paired regression](../scripts/check_table_shape_failures_cli.py)
checks 35 further PostgreSQL 16.15 CREATE statements under the same two
compact descriptors. It covers 19 field failures, including all five
partition cases at `generated.sql` lines 438–442, seven physical settings
and nine impossible bounds. PostgreSQL reports `42P01` for the nine with
their parents absent. With matching parents it still rejects all nine,
this time with `42P16`, `42P17` or `42804`. The test compares original
and rendered SQL, verifies that all 35 occupied guarded targets retain
their original OIDs and columns, and checks 13 valid declarations. The
same test covers [closed ALTER targets](table-ddl-contract.md).

## Required partition and inheritance parents

A compact table list covers every usable partition and inheritance
parent, including temporary tables. If the list omits a required parent,
the report gives `ddl.parent_table`, the missing name in `missingParent`
and the clause in `parentKind`. For example, with just the table
`base`, `CREATE TABLE child () INHERITS (base, more)` fails because
`more` is missing. The same statement can succeed with both tables.

The [PostgreSQL 16.15 grammar](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y)
puts the partition parent or the full inheritance list in `inhRelations`.
The [storage contract](../SQLean/DDLContract/TableStorageSpec.lean)
resolves each of those references. A partition root has stored partition
properties and a corresponding table. An ordinary inheritance parent
must occur in the registered simple parents. The
[Lean proof](../SQLean/DDLContract/ParentRequirement.lean) derives a
table witness in both cases from storage coherence. It rules out a
successful certificate even if the completion supplies schemas, adjusts
visibility or fills in storage details while keeping the supplied names.

The check compares the exact relation name across all supplied tables.
Any matching name leaves that lookup open, including a possible match
in another schema. It also defers stock names and explicit `pg_catalog`
references. A guarded `IF NOT EXISTS` can skip even when a view occupies
the destination. A `LIKE` source can be a view and `OF` names a type.
Neither requires a table parent. The checker preserves earlier declaration
failures and leaves the first SQLSTATE open. It does not assume that
other relation names, type names or privileges are known.

The [table parent replay](../scripts/check_table_parents_cli.py) compares
1,128 reviewed upstream statements with their canonical forms in a
PostgreSQL 16.15 database and under `{"tables":[]}`. Of these, 932
partitions and 184 inheritance declarations move from `ddl_shape` to
`ddl.parent_table`. The server reports `42P01` for 1,088 and `3F000`
for 28. The other 12 keep their earlier declaration failures. The replay
also checks both assurance tiers on representative pairs and exercises
occupied targets, matching parents, views and composite types.

## Referenced tables and columns

In a compact catalog, the supplied tables must cover all possible
foreign-key targets and their live user columns. This includes temporary
tables and partitioned tables. Consider the following statement.

```sql
CREATE TABLE child (
  x integer, y integer,
  FOREIGN KEY (y, x) REFERENCES "Key" (b, a)
);
```

With `{"tables":[]}`, both tiers report `ddl.reference_table`. If the
inventory contains only `"Key"(a)`, both report `ddl.reference_columns`.
Adding column `b` removes that obstruction. Registration then needs more
information, including whether an eligible unique index exists. PostgreSQL
accepts this example with a unique index on `(a, b)`. The constraint
still pairs `y` with `b` and `x` with `a` in the written order.

The [storage contract](../SQLean/DDLContract/TableStorageSpec.lean)
requires a stored constraint for each written foreign key when a table
is created. It records the local tuple, target identity and referenced
tuple. The [proof](../SQLean/DDLContract/ForeignKeyRequirement.lean)
derives that a target with a different name must have been supplied.
It also derives membership of every explicitly requested target column
in that same table. The exclusion holds across completions preserving
this coverage, irrespective of the search path and other catalog details.
The report names `localColumns`, `referencedTable` and `referencedColumns`.
An empty referenced list means the primary key must be resolved later.

The compact check ignores schema and visibility when looking for a
possible match, so another same-named table can keep the result open.
It allows for [self-reference](table-ddl-contract.md#supplying-the-index-order-for-a-self-referencing-foreign-key)
and leaves `IF NOT EXISTS` open because a destination can cause a skip.
It also leaves system relations outside this rule. A missing external
table rules out success even if a requested key is a system column.
A column-level refusal requires user columns.

The [PostgreSQL 16.15 comparison](../scripts/check_table_foreign_keys_cli.py)
uses 129 accepted source statements and their canonical forms in both
assurance tiers. A total of 107 previously deferred statements have a
missing target. PostgreSQL reports a missing relation for 101, an
unknown type for two, an unknown collation for two and a missing schema
for two. The first SQLSTATE is outside the exclusion proof. Of the remaining statements, four
retain a prior parent rejection, 16 may reference themselves, one
is guarded and one names a protected system table. The separate
[placement proof](standalone-placement.md) establishes the chosen
local index for 12 of the 16 possible self-references.

## Extended storage snapshots

See [table DDL catalog transitions](table-ddl-contract.md) for the
existing fields. A registered standalone composite supplies its live
fields in order. Typed-table overrides can specify those fields by name
with empty options or explicit NULL. The checker distinguishes a missing
field from a repeated one. A registered partition tree supports default
partitions, including unlogged children and plain column overrides. It
checks the partition strategy and number of range datums before reporting
a misplaced DEFAULT.

Two optional fields of `tableStorage` refine the available evidence. The
following fragment describes a readable source and available placements
before the first explicit placement.

```json
{
  "copySources": [["ddl", "source"]],
  "placement": {
    "heapMethods": ["app_heap"],
    "writableSpaces": ["app_space"],
    "targets": []
  }
}
```

* `copySources` identifies relations with plain live attributes, no
  indexes, defaults, constraints, generation, identity, extended statistics
  or column comments, and default storage and compression. The underlying
  table or composite fields must already be registered. This permits LIKE
  including the optional attributes when they have no effect. Mixed
  declarations expand LIKE in source order before checking duplicate
  column names. A zero-column source can occur more than once.
* `placement.heapMethods` lists registered table methods backed by the
  stock `heap_tableam_handler`. `writableSpaces` lists writable nondefault
  tablespaces from the registered tablespace inventory. The checker uses
  this evidence for simple declarations without additional columns or
  constraints, including typed tables and default partitions. For an
  explicit nondefault placement, the successor appends an entry such as
  `[["public","t"],["app_heap",null]]` to `targets`. The second pair gives
  the actual method and optional nondefault tablespace.

## Native regression

The [CREATE TABLE gate](../scripts/check_table_creation_prerequisites_cli.py)
checks 142 reviewed source/canonical grammar pairs against 17 PostgreSQL
16.15 catalogs. Declaration checks rule out 26 pairs. Each of the
remaining 116 has a successful outcome in one catalog and a failure in
another. Seven of those 116 require an existing parent, so the empty
table list rules them out and leaves 109 open. The 2,558 pair/context comparisons include 2,414 generated cases
and 24 additional controls in six catalogs. The checks compare the typed
AST and report on reparse, the first SQLSTATE on failure, and namespace,
column order, visibility, persistence, inheritance, partition bounds and
explicit placement on success. The successor describes the state before
any transaction-end ON COMMIT action.

## CREATE TABLE without a storage snapshot

For unqualified permanent and unlogged targets, `tables` and a complete
`tableNamespace` determine the destination when the creation schema is an
ordinary schema outside the `pg_` namespace. PostgreSQL reports `42501`
if the actor lacks CREATE there, even when a name collision would otherwise
trigger an `IF NOT EXISTS` skip. The checker assumes stock builtins, the
stock default heap and default tablespaces. It never infers the session's
temporary schema from the search path.

When the session has a temporary schema, the same `viewDefinitions` used
for SELECT INTO can supply the two temporary-creation facts. For example,
a session with no registered views might supply this fragment alongside
its `tables` and `tableNamespace` inventories.

```json
{"viewDefinitions":{"temporarySchema":"pg_temp_3","canCreateTemporary":true,"views":[]}}
```

Use the physical name reported by `pg_my_temp_schema()::regnamespace`.
It must agree with the search path and the effective CREATE privileges.
An alias, a missing identity or conflicting metadata leaves the temporary
placement unresolved. The checker assumes a stable session with stock
builtins, no extension installation, no event triggers and no concurrent
DDL.

The [lookup rules](../SQLean/DDLContract/CreationLookup.lean) cover these
cases before asking for additional storage facts.

* An occupied target with CREATE permission and `IF NOT EXISTS` can skip
  even when a written OF type is missing. Without the guard, a missing
  unqualified OF type fails with `42704` before a duplicate target or
  ON COMMIT check. A physical table row type cannot serve as a standalone
  composite type (`42809`).
* For a simple temporary partition, the first visible parent must exist
  and must itself be temporary. If a parent is temporary, its partition
  strategy and bounds can still be necessary.
* Ordinary heaps with distinct plain stock columns can register under
  default placement, including temporary tables, unlogged tables and
  WITHOUT OIDS. The report gives `createdSchema`, `createdPersistence`
  (`p`, `u` or `t`) and the successor table and name inventories. The
  projection retains `viewDefinitions` when supplied. Registering explicit
  storage settings, copied columns, constraints or arbitrary types can
  require further facts.

The [storage contract](../SQLean/DDLContract/TableStorageSpec.lean) and
the partial checker share the same opening step. The Lean theorems
`Certificate.skip_complete` and `Certificate.error_complete` lift its
skips and first errors to every coherent storage snapshot with the same
placement facts. A new heap separately requires a checked
`SchemaCreate.applyCreate` transition on its ordinary column projection.

### Failures independent of missing storage details

A successful registration has two possibilities. A guarded statement can
skip an occupied destination. A new table needs a free name and must meet
the declaration prerequisites, including when it uses `IF NOT EXISTS`.
A written ON COMMIT action also requires a temporary target.

For ordinary declarations without INHERITS, each LIKE clause copies the
visible source fields in place. The checker resolves each unqualified
source against the complete path and relation names, then finds its physical
columns in `tables`. A repeated field prevents registration. Copying the
same zero-column source twice is legal, and an unmodeled relation earlier
on the path can hide a physical table. Neither case proves a collision.

[Registration and its checker](../SQLean/DDLContract/CreationPrerequisites.lean)
are related by `registration_iff`. The theorem `obstruction_excludes` rules
out a successful full storage certificate for any completion with the
same placement. The report marks these cases with `table-registration`.
It leaves the first SQLSTATE open. For example, an occupied target with
a missing access method can report `42704` before PostgreSQL tests for a
duplicate name.

The [partial lookup replay](../scripts/check_creation_lookup_cli.py)
checks both spellings of the 116 conditional pairs in eleven PostgreSQL
16.15 snapshots. Of 1,276 registrations, 257 were already decided. The
remaining 1,019 give 106 new tables, 36 unchanged skips, 412 failures
with known SQLSTATE, 129 further failures and 336 conditional results.
The 129 previously deferred cases comprise 76 occupied destinations, 38
guarded declaration defects, nine LIKE collisions and six ON COMMIT failures.
All 116 pairs gain a decision in at least one snapshot. For the seven
pairs that require a parent, the table list alone can rule out success
when no matching parent name occurs.

The [namespace-only replay](../scripts/check_creation_shape_cli.py) omits
both `viewDefinitions` and `tableStorage`. It checks 61 previously deferred
statement and catalog combinations, including three successful table
creations and 51 failures. Seven controls stay conditional. These cases
overlap the generated probes above and are counted separately.

One control runs `CREATE TEMP TABLE fresh PARTITION OF witness_1 DEFAULT`
with exactly the same projected names, fields and privileges. PostgreSQL
returns `42P17` for an ordinary temporary parent and accepts the statement
for a list-partitioned temporary parent. The partial checker defers this
case until the parent metadata is available.
