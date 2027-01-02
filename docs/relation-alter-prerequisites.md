# ALTER TABLE, ALTER INDEX and ALTER MATERIALIZED VIEW

A compact descriptor such as `{"tables":[],"rawModeVariables":[]}`
can establish a [missing ALTER TABLE target](closed-alter.md) for
standalone tables. A [single worker option](#parallel-worker-option)
can also be decided for a supplied public heap. For other uncovered
actions, the `relation-alter-prerequisites` contract
reports the target, action order and remaining `relationAlterState`
obligations. Tablespace-wide operations report source and destination,
owner count and `NOWAIT`. Omitting the descriptor selects the separate
initial-catalog checks.

The [Lean rules](../SQLean/RelationAlterContract/Spec.lean) constrain
transitions for single actions and supported action pairs beginning
with `SET LOGGED`. The [checker](../SQLean/RelationAlterContract/Prerequisites.lean)
proves that each reported defect excludes a successor. A compact
refutation assumes stable lookup, stock PostgreSQL 16 options, casts
and access methods, and no intervening hooks or DDL. It leaves the
first SQLSTATE open. For example, `ALTER TABLE t ALTER x TYPE int USING
DEFAULT` fails with `42P01` if the table is missing and with `42601` on
an ordinary owned heap even when the column is missing.

| Diagnostic suffix under `relation_alter.` | Reason |
| --- | --- |
| `same_object` | A partition, parent, freestanding composite or cluster index would have to occupy the target's own name |
| `target_kind` | `SET LOGGED` cannot apply to a foreign table |
| `expression` | Forbidden DEFAULT or subquery in CHECK or USING, or boolean NOT assigned to integer |
| `collation` | Integer has no collation |
| `storage` | A fixed-width integer cannot use the requested storage or compression |
| `option` | SET names an unavailable relation or attribute option |
| `identity` | A repeated restart, nonintegral sequence argument or invalid identity alteration |

A missing `IF EXISTS` target may skip an action. An existing column can
skip storage validation under `ADD IF NOT EXISTS`. RESET tolerates a
previously unknown option. A qualified type in another schema can be
a freestanding composite with the same unqualified name as the table.

Supply a coherent `relationAlterState` to check ordered lookup,
permissions, dependencies and projected catalog changes. This includes
same-tablespace moves filtered by current roles, unchanged integer
arrays, and validator-free foreign column options. Generated expressions,
foreign keys and typed tables can use a preceding `SET LOGGED` only
when the registered standalone table is already permanent.

## Optional identity and partition facts

`relationAlterState.relationships.identitySlots` records generated names
for isolated integer identity columns. Each entry carries a table ID,
the column name, the sequence name and its ownership state. For example,
the following entry certifies that the generated name is available in
both the relation and type namespaces.

```json
{
  "table": {"schema":"public","name":"item"},
  "column": "n",
  "sequence": "item_n_seq",
  "owned": null
}
```

An omitted entry leaves the name open. To register an existing sequence,
set `owned` to the observed sequence fields. For example, a sequence that
has already returned 17 can have this state.

```json
{
  "start": 1,
  "increment": 1,
  "minimum": 1,
  "maximum": 2147483647,
  "cache": 1,
  "cycle": false,
  "lastValue": 17,
  "isCalled": true
}
```

The contract requires an empty independent permanent heap owned by the
current superuser and a local, non-null int4 column. Each registered
sequence is a permanent int4 sequence with the stock ascending increment,
bounds and cache, owned by the table owner and linked internally to that
column. Other dependencies, concurrent sequence use and collisions that
would change the generated name are outside this scope. The successor
tracks creation, generation mode, cycle changes, restart values,
`isCalled` and release of the name on DROP IDENTITY.

`relationAlterState.relationships.partitionKeys` records a table ID, key
column and `strategy` from `pg_partitioned_table.partstrat`. Codes `l`,
`r` and `h` designate list, range and hash. The profile covers isolated,
empty partition roots with one local integer key and no pending detach.
For example, a self-attachment using `FOR VALUES IN (DEFAULT)` fails
with `42601` on a list parent and `42P16` on a range or hash parent.
Skipping the key registration leaves this first error unresolved.

## PostgreSQL 16.15 replay

The [native replay](../scripts/check_relation_production_pairs_cli.py)
checks both SQL spellings of 234 generated production pairs. In the
compact descriptor with the witness table present, 111 are invalid
and 123 require registration. Removing the table adds 104 rejections and
four guarded skips, leaving 15 tablespace-wide commands open. Across
three baseline and 19 additional disposable PostgreSQL catalogs, each
of the 123 has both a success and a failure. The public parser is checked
against the initial catalog, all three baseline inventories and 155
additional pair and catalog combinations. These checks compare native
SQLSTATEs or projected successor catalogs. The suite also exercises
missing or inconsistent facts, a consumed sequence restart and an
identity creation, alteration, removal and reuse sequence.

## Parallel worker option

Given a supplied public table `src`, either statement can be checked
without listing all the table's existing storage parameters.

```sql
ALTER TABLE src SET (parallel_workers = 4);
ALTER TABLE public.src RESET (parallel_workers);
```

The [compact rule](../SQLean/SuppliedParallelWorkers.lean) assumes
ordinary permanent public heaps, no inheritance or partitioning, stock
name lookup and a role that owns the target. It checks a single
unguarded SET with a decimal integer or RESET without a value. The
accepted range is 0 through 1024 inclusive. An out-of-range signed
32-bit integer gives SQLSTATE `22023`.

The `relationOption` field records the requested edit. Apply it only
when the verdict succeeds. SET stores the value as text. RESET removes
the key if present and reports `reset: true` with a null value. Both
operations preserve every unrelated option. This describes a storage
parameter and makes no prediction about planner choices or execution.
Supply `relationAlterState` when you need a full state transition or
the owner, relation kind or other metadata differs from those assumptions.
The [native replay](corpus/typed-coverage-v0.37/2026-12-31-parallel-workers/README.md)
exercises both empty and populated storage options.

## Named integer CHECK constraints

The [relation alteration rule](../SQLean/RelationAlterContract/Spec.lean)
can bind a named `CHECK` on one live `int4` column. For example,

```sql
ALTER TABLE onek ADD CONSTRAINT onek_check_constraint CHECK (unique1 >= 0);
```

The snapshot must identify an independent permanent heap, its owner,
and its local physical attributes. The environment asserts stock scalar
operators. A fresh addition requires no existing constraints, indexes,
generated columns, defaults, identity slots, inheritance or partition
dependencies. The supported comparisons are `=`, `<>`, `<`, `<=`, `>`
and `>=` with an unqualified column and a signed int4 constant in
either order.

If the table is empty, the rule needs no row values. For a populated
table, supply the complete values of the referenced column as an entry
in the optional array `relationAlterState.relationships.int4Values`.
The following entry describes three rows.

```json
{
  "table": {"schema": "public", "name": "onek"},
  "column": "unique1",
  "values": [0, null, 7]
}
```

Each entry covers every stored row, including duplicates and NULLs.
The values must agree with the table's `empty` flag and the column's
nullability. Multiple entries for a table must have the same length.
A missing entry leaves a scan of a populated column undecided.
Dropping a column removes its values from the successor.

Here, 0 and 7 satisfy the condition. NULL yields SQL UNKNOWN, which
also passes. A negative value rejects the addition with `23514`.
Appending `NOT VALID` installs an unvalidated check without scanning
existing rows. The projected successor retains constraint flags.
`checkCondition` separately identifies the bound attribute number,
operator OID, literal and operand order for this addition. The rule
does not infer a later validation predicate from the flags alone.

The [native comparison](corpus/typed-coverage-v0.37/2026-12-31-alter-checks/README.md)
includes a dropped column before the target and two populated heaps
with identical metadata but different validation results.

### Validating a stored CHECK

To carry a definition through subsequent commands, include the optional
array `relationAlterState.relationships.int4Checks`. Start with `[]` to
track a fresh addition. Feed each successful `outputRelationAlterState`
into the next command. For an existing constraint, the catalog provider
must supply the complete expression from `pg_constraint.conbin` bound to
its actual `pg_attribute` slot. For example, this entry represents
`CHECK (b > 10)` on `public.attmp3`.

```json
{
  "table": {"schema": "public", "name": "attmp3"},
  "constraintName": "b_greater_than_ten",
  "column": "b",
  "attnum": 2,
  "operatorOid": 521,
  "columnFirst": true,
  "constant": 10
}
```

The six stock int4 comparison operator OIDs are 96 (`=`), 518 (`<>`),
97 (`<`), 523 (`<=`), 521 (`>`) and 525 (`>=`). Set `columnFirst` to
`false` if the constant is on the left. Omission leaves a constraint's
definition unknown. A name or validation flag never supplies an operator.

On an independent permanent heap with local CHECKs, no indexes and
stock scalar operators, `VALIDATE CONSTRAINT` requires both the bound
definition and the complete `int4Values` column for a populated,
unvalidated CHECK. A false comparison gives `23514`. Otherwise the
selected flag becomes true. Validation of an already validated CHECK
leaves the state unchanged. RENAME carries the definition with its
constraint. DROP removes only that link. A dependent column drop or type
change stays outside this rule. If rows change between commands, refresh
the complete affected value inventories and the table's occupancy flag.

## Named integer UNIQUE constraints

```sql
ALTER TABLE onek ADD CONSTRAINT onek_unique1_constraint UNIQUE (unique1);
ALTER TABLE onek DROP CONSTRAINT onek_unique1_constraint;
```

The [relation alteration rule](../SQLean/RelationAlterContract/Spec.lean)
supports a named immediate key on one local `int4` column. The input
must close both relation names in `closedNames`. The new index belongs
to the table's schema, even for a qualified target. Creation uses the
same independent heap and stock scalar assumptions as the CHECK rule
above. The database default tablespace must be the effective index
destination. The default B-tree method and operator class are
`btree` (403) and `pg_catalog.int4_ops` (1978).

For a nonempty table, supply all key values through `int4Values`.
Ordinary `UNIQUE` and `UNIQUE NULLS DISTINCT` ignore NULL keys when
testing for duplicates. With `UNIQUE NULLS NOT DISTINCT` a second NULL
also violates uniqueness. A duplicate yields `23505`. A missing key
column (`42703`), a relation name collision (`42P07`) and a constraint
name collision (`42710`) take precedence in that order.

On success, `outputRelationAlterState` includes the constraint, the
index relation, its entry in `relationships.indexes` and an entry in
the optional `relationships.uniqueIndexes` array. For the example on
a fresh `onek`, the entry is

```json
{
  "table": {"schema": "public", "name": "onek"},
  "constraintName": "onek_unique1_constraint",
  "index": {"schema": "public", "name": "onek_unique1_constraint"},
  "column": "unique1",
  "attnum": 1,
  "nullsNotDistinct": false,
  "referenced": false
}
```

To supply an existing link, join `pg_constraint.conindid` to the index
OID and verify the internal dependency in `pg_depend`. Check that
`conkey` and `indkey` point to the same live physical attribute. This
is the heap's `attnum`. The index's own attribute number is always 1.
The [native reader](../scripts/check_alter_unique_cli.py) also checks
index validity, ordering, uniqueness, NULL treatment and operator class.

For an independent heap with no other dependencies, DROP removes the
constraint and its owned index together. Matching names alone leave
DROP undecided. A verified inbound foreign key requires
`referenced: true`, a dependent constraint and removal of the heap
from `independentHeaps`. A restrictive DROP then fails with `2BP01`.
Cascading effects on the other relation remain outside this projection.

## Carrying a constraint through RENAME

Start with a detailed `relationAlterState` and `"tables": []`. Supply
the `outputRelationAlterState` from each command as the next command's
`relationAlterState`. The same state is available to Lean callers via
`StatementContract.parsePostgreSQL`.

```sql
ALTER TABLE onek ADD CONSTRAINT onek_unique1_constraint UNIQUE (unique1);
ALTER INDEX onek_unique1_constraint RENAME TO onek_unique1_constraint_foo;
ALTER TABLE onek DROP CONSTRAINT onek_unique1_constraint_foo;
```

The [rename rule](../SQLean/RelationAlterContract/ConstraintRename.lean)
requires a superuser, a stable search path and a complete relation
inventory for the source name. A write requires an owned, independent
permanent heap with local fields, no inheritance or partitions and an
independent constraint. The rule also accepts a qualified target.
An explicit `renameState` takes priority and retains its OID-based
output. The JSON route requires an isolated relation alteration catalog.

For a UNIQUE key, include both index names in `closedNames` before
ADD. Either `ALTER INDEX` or `ALTER TABLE ... RENAME CONSTRAINT` updates
the heap constraint, index name and both index links. The new name
must be free in the index's schema (`42P07`) and among the table's
constraints (`42710`). A CHECK needs only the second test. It keeps
its validation flag even if existing rows violate a `NOT VALID` check.

`IF EXISTS` guards the table or index. A missing relation then leaves
the catalog unchanged. A missing constraint on an existing table
still gives `42704`. A missing UNIQUE link, an open destination for an
index or incomplete heap dependencies can leave the decision pending.
See the [PostgreSQL comparison](corpus/typed-coverage-v0.37/2026-12-31-constraint-renames/README.md)
for all three sequences.

## Dropping the index of a UNIQUE constraint

After either of the first two commands above, PostgreSQL rejects
a direct `DROP INDEX` of the backing index with `2BP01`. Use the
catalog from the preceding successful ALTER for the next command.
A failed DROP returns no successor. To remove both objects, drop
the table constraint.

The [lookup](../SQLean/RelationAlterContract/OwnedIndex.lean)
requires a single nonconcurrent index target, a writable session
and the same superuser, search path and independent heap facts as
the rename. It checks the first visible relation and its full schema
and name against the `uniqueIndexes` link. The link must agree with
the physical attribute, the heap's UNIQUE constraint and the index
relation. Identical names alone leave ownership undecided.

For every matching [dependency graph](../SQLean/ObjectDropContract/Spec.lean),
the index has an internal dependency on the constraint. PostgreSQL
checks that dependency before following dependents, so `CASCADE`
cannot bypass it. `IF EXISTS` still resolves the existing target.
The CLI reports `constraint-owned-index` as the refutation. An
explicit `objectDropState` or shared `removalState` takes priority.
