# Changing the running transaction

The [mode checker](../SQLean/TransactionModes.lean) covers PostgreSQL
16.15 `SET TRANSACTION` lists and ordinary assignments to
`transaction_isolation`, `transaction_read_only` and
`transaction_deferrable`. It uses the same
[block and savepoint state](transaction-contract.md) as BEGIN and ROLLBACK.
A client can supply that state by itself with `--transaction-state` at
either assurance level, or under `transactionState` in a typed schema.

For example, save this input as `block.json`.

```json
{"tables":[],"transactionState":{"phase":"active","snapshotTaken":true}}
```

```sh
.lake/build/bin/sqlean --postgres-typed --schema block.json 'SET TRANSACTION READ ONLY, READ WRITE'
```

The block starts writable. The first setting makes it read-only. PostgreSQL
can no longer turn read-only mode off after a snapshot, so the second
setting fails with SQLSTATE `25001` and the zero-based `failedModeIndex`
is 1. Reversing these settings succeeds. The initial write request leaves
a writable transaction unchanged and the final read-only request is legal.

## Conditions and results

* The client runs a standalone command on a primary with stock hooks.
  A successful result includes the normalized `inputTransactionState`,
  the ordered `transactionModes` and a reusable `outputTransactionState`.
  The transaction keeps its snapshot and savepoint stack. With phase
  `idle`, the command finishes in autocommit and the result is idle.
  Warnings, concurrent changes and recovery are outside this contract.
* An unchanged isolation level is allowed after a snapshot or in a
  subtransaction. Changing it or disabling a currently active read-only
  restriction requires a top-level block before the first snapshot.
  Setting deferrability requires that same condition even for a repeated value.
* A failed transaction rejects the command with `25P02` before value
  checks. An invalid value or list arity gives `22023`. A reset of a
  running mode gives `0A000`. Errors produce no successor. A conflicting
  session settings image or malformed block is an input error.
* This profile requires transaction facts. Session defaults remain
  subject to the [session setting rules](guc-contract.md). With a bare
  table list, the checker still defers changes requiring snapshot evidence.

## Evidence

`Decision.statement` gives equivalence with the ordered
`TransactionContract.ApplyModes` relation after decoding the command.
`Refused.excludes`, `Refused.bound` and `Refused.unique` prove that a
reported failure precludes a successful transition and that its first
position is in range and unique. `before_query` covers arbitrary lists of
decoded modes in a fresh block. `preserves` covers the snapshot and stack.

The [comparison](../scripts/check_running_transaction_modes_cli.py)
checks 302 statements, including five generated witnesses and six commands
from upstream SQL files, under eleven supplied states. The preceding
parser deferred all 3,322 combinations. PostgreSQL accepted 1,110 and
rejected 2,212. The check runs source and canonical SQL, compares effective
settings and independently runs prefixes to locate the first prohibited
change. An additional ten-command replay passes the returned states through
two savepoints with the same name, rollback, release and COMMIT AND CHAIN.
The [Lean tests](../Tests/TransactionModes.lean) cover state guards,
decoding, order and autocommit.
