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
