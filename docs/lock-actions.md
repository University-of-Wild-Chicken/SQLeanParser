# Conditional LOCK TABLE requests

Consider a transaction that asks for a row-exclusive lock.

```sql
LOCK TABLE lock_tbl1 IN ROW EXCLUSIVE MODE NOWAIT;
```

In an explicit transaction the user needs at least one of INSERT, UPDATE,
DELETE or TRUNCATE. A different backend holding SHARE, SHARE ROW EXCLUSIVE,
EXCLUSIVE or ACCESS EXCLUSIVE on this table prevents immediate acquisition.
NOWAIT then fails with `55P03`. Without NOWAIT the outcome depends on when
the other transaction releases its lock.

## Compact input

With `{"tables":[]}`, the [request checker](../SQLean/TransactionControl/LockActions.lean)
returns a conditional effect under `sqlean-pg16-transaction-control-v0.1`.
The status `valid` certifies the request and its prerequisites.
It leaves `transactionControl` as an obligation. Neither the table's
existence nor the acquisition of any lock follows from this status.
A completion supplies a transaction state together with its matching
ordinary-table descriptors. Completing the example with an empty
transaction inventory in an active session produces `42P01`.

The `staticContract` has resolution `conditional-lock`. It retains the
ordered targets, their inheritance markers, the requested mode and the
NOWAIT flag. For each resolved table, `action.anyPrivilege` lists the
alternative effective privileges and `action.conflictingModes` lists
the incompatible grants held by other backends. The compact action has
no concrete successor. The [complete contract](transaction-control-contract.md)
emits `outputTransactionControl` after a successful acquisition.

The checks proceed in order.

1. Reject an aborted transaction with `25P02` and an idle backend with
   `25P01`.
2. Resolve each target in source order. Check the database, explicit
   schema and schema USAGE, then use the effective search path for
   unqualified names. A different database gives `0A000`, a missing
   schema gives `3F000` and an absent relation gives `42P01`. A
   non-lockable relation such as a sequence gives `42809`.
3. Check the table privilege mask and the conflicting grants before
   proceeding to the next target. A missing permission gives `42501`.
   A conflict either yields `55P03` or needs scheduling evidence.
4. On success add the requested mode once per resolved table. Preserve
   existing grants, including all other modes held by the requester.

This rule covers ordinary tables on a primary with stable bindings and
no queued waiters or expansion through inheritance, partitions or views.
The explicit `pg_temp` alias stays open. A complete registry can identify
a view and report `lock_expansion`. A supplied session or namespace can
also establish an [earlier failure](transaction-prerequisites.md).

## Evidence

`allowed_iff` and `conflicts_iff` relate the two emitted lists to the
declarative ACL and lock checks. `Report.success` proves that evaluation
succeeds with a given successor exactly when the transaction judgment
derives that successor. `preserved` proves that acquiring the locks keeps
the snapshot consistent. `Report.complete` constructs a full certificate
from a consistent completion and a successful evaluation.

The [PostgreSQL 16.15 test](../scripts/check_lock_actions_cli.py) replays
40 upstream commands in both spellings on idle, aborted, active empty
and active populated snapshots. The populated fixture gives every name
an ordinary table, even names containing `view`. A separate control uses
an actual view. The test checks the resulting modes in `pg_locks` and
compares 48 privilege cases and all 64 combinations of requested and
granted modes with a second backend. Nine controls include repeated
targets, conflicting lookup errors and the view boundary.

```sh
python3 scripts/check_lock_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/lock-actions.json
```

Use `--baseline` with the preceding executable to check the original
deferrals against the same inputs and PostgreSQL observations.
