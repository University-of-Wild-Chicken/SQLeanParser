# LOCK TABLE and SET CONSTRAINTS

With a full registry, `sqlean-pg16-transaction-control-v0.1` returns an empty tuple
descriptor and the successor transaction state. The syntax supports all
eight table lock modes, multiple targets, explicit database/schema names,
ONLY with optional parentheses, the descendants marker, and NOWAIT.
SET CONSTRAINTS accepts ALL or a list of qualified names with DEFERRED or
IMMEDIATE. PostgreSQL's 40 LOCK and seven SET CONSTRAINTS corpus sources
round-trip through the typed parser. [Specification](../SQLean/TransactionControl/Spec.lean)

Both CLI assurance tiers read the session snapshot from `--schema`.
A partial input can determine a [first failure or an ALL timing change](transaction-prerequisites.md).
The [conditional lock request](lock-actions.md) records the table privileges
and conflicting modes required to determine the result. Both symbolic effects
retain the ordered targets and omit the concrete successor state.
The public Lean entry point takes `StatementContract.Context.transactionControl`.
For example, the following input permits `LOCK events IN ROW EXCLUSIVE MODE`
and `SET CONSTRAINTS positive IMMEDIATE`.

```json
{
  "tables": [{"schema":"public","name":"events","columns":[{"name":"id","type":"int"}]}],
  "transactionControl": {
    "transaction":"active", "database":"postgres",
    "schemas":["public"], "searchPath":["public"], "unusableSchemas":[],
    "relations":[{"id":{"schema":"public","name":"events"},
                  "privileges":["insert"],"held":[],"others":[]}],
    "otherRelations":[],
    "constraints":[{"table":{"schema":"public","name":"events"},
                    "name":"positive","kind":"check","deferrable":false,
                    "initiallyDeferred":false,"deferred":false,"pending":false}]
  }
}
```

Use `outputTransactionControl` as the next command's `transactionControl`.
Snapshot entries describe one top-level transaction on a primary.
`held` contains this backend's distinct relation lock modes and `others`
contains modes granted to other backends. A successful acquisition adds the
mode to each resolved table once. The standard PostgreSQL 16 conflict matrix
determines compatibility. NOWAIT against a conflicting grant reports 55P03.
Waiting for an incompatible grant requires an external state change. The
snapshot assumes no queued waiters, concurrent DDL, parallel execution,
inheritance edges, or partition expansion. Read-only transactions on a
primary can use every supported lock mode.

Effective table UPDATE, DELETE or TRUNCATE permits any mode. INSERT also
permits ACCESS SHARE, ROW SHARE and ROW EXCLUSIVE. SELECT permits ACCESS
SHARE. Schema USAGE is required for explicit namespace lookup. `searchPath`
contains the effective ordered usable namespaces. Qualified table and
constraint references can name the current database. The ordinary table
inventory agrees with the table identities in the schema. `otherRelations`
can identify non-lockable objects such as indexes and sequences. Locking a
registered view or partitioned table requires additional relation and
privilege derivations. Caller-supplied grants and namespace inventories must
be complete for the session.

Constraint resolution selects every matching name in the first applicable
schema. DEFERRED on an explicitly named nondeferrable constraint reports
42809. IMMEDIATE accepts that name and preserves its timing. ALL changes
only deferrable checks. Metadata records the effective timing of deferrable
checks on each constraint. A foreign key can still have nondeferrable actions.
`pending` records outstanding deferred row or trigger events. A transition
to IMMEDIATE that would require evaluating pending events remains
unsupported. Outside an explicit transaction, PostgreSQL issues a warning,
still checks explicit names, and resets changes before the next command.
Savepoint rollback, domain and partition constraint ancestry, commit-time
checks, and the effects of custom triggers remain outside this profile.

The PostgreSQL 16.15 gate compares all 64 ordered pairs of real lock modes
using separate backends and all 48 combinations of the five effective table
privileges or no grants against the eight modes. It also observes actual
lock grants, namespace errors, constraint delays and immediate failures on
real rows, transaction warnings and SQLSTATEs. [Native verifier](../scripts/check_transaction_control_cli.py) ·
[Lean regressions](../Tests/TransactionControl.lean)

The PostgreSQL source defines the lock conflict table and the per-mode ACL
mask. Its deferred-trigger code resolves constraint names and revisits queued
events when switching to IMMEDIATE. [Lock conflicts](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/storage/lmgr/lock.c#L66-L106) ·
[Lock privileges](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/lockcmds.c#L281-L299) ·
[Deferred constraint handling](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/trigger.c#L5730-L5978)
