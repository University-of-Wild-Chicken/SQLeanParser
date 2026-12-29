# PostgreSQL 16 transaction prerequisites

## What partial inputs decide

With an empty table list alone, the [conditional LOCK TABLE request](lock-actions.md)
gives the required transaction phase, table privilege alternatives, incompatible
modes, and effect on the held lock set. A concrete acquisition requires
the transaction registry and corresponding table descriptors.

`SET CONSTRAINTS ALL DEFERRED` can succeed without looking up a single constraint name. The [action checker](../SQLean/TransactionControl/Actions.lean) accepts this command with `{"tables":[]}` under the live-session condition. In a transaction it defers every deferrable constraint. Outside a transaction it only warns. A symbolic result records `setAll` in `staticContract.action` and omits the concrete successor. It gives a warning list only when the phase is known.

`SET CONSTRAINTS ALL IMMEDIATE` can fire checks on rows that are already pending. For example, an insert with a missing referenced key can succeed under deferred checking and fail with `23503` at this command. The partial checker accepts immediate timing only in an idle session. It leaves pending checks open in active transactions.

| Input | Decision available before looking up privileges or pending events |
| --- | --- |
| A legal primary `sessionSettings` snapshot with phase `failed` | Either command fails with `25P02`. |
| Phase `idle` | LOCK fails with `25P01` even for an absent target. SET still checks named references. |
| `currentDatabase` | A first reference to a different database fails with `0A000` when lookup is reached. |
| Complete `tableNamespace` with schema names and effective path | A missing explicit schema gives `3F000`. In an active transaction an absent first lock target on the path gives `42P01`. |

A later target cannot settle an earlier unresolved reference. A present relation still needs kind, privilege and lock evidence. The checker leaves the `pg_temp` alias and schemas with unknown USAGE unresolved. A schema's relation list does not determine the constraints on its tables.

For any matching full state, `excludes` proves that a refusal rules out a successful transition. For every consistent ordinary-table state satisfying the same facts, `complete` constructs a certificate with a consistent successor for a successful timing action. The [native comparison](../scripts/check_transaction_actions_cli.py) checks 22 generated commands, 47 upstream statements and five qualified-name cases across three phases. It also tests missing facts, failed sessions and dangling foreign keys. It counts a source and its canonical rendering once per context.

## Complete registrations

A compact table catalog alone leaves lock state, pending constraint events and prepared transactions open. When a decision needs more evidence, `transaction-prerequisites` in `staticContract` retains the operation and the required state type. An absent inventory and a registered empty inventory have different meanings.

| Command | Required schema field | Conditions established by the Lean result |
| --- | --- | --- |
| LOCK TABLE | `transactionControl` | `lock_requires_active` proves the state was supplied and its transaction is active. |
| SET CONSTRAINTS | `transactionControl` | `constraints_require_live` proves the state was supplied and the transaction has not failed. Idle commands can warn. |
| COMMIT PREPARED or ROLLBACK PREPARED | `twoPhaseTransactions` | `finish_requires_inventory` proves an idle session, a supplied inventory satisfying the registered role, database and GID checks, and deletion of the matching entry. |

Table and constraint references keep their order and repetitions. Lock requests retain the spelling of inheritance, lock mode and NOWAIT. The session projection covers ordinary supported relations and constraints. Lock conflicts without NOWAIT need scheduling evidence. A declared prepared transaction inventory describes the primary at the time of the command. Concurrent changes, callbacks and unregistered session effects remain external.

`scripts/check_transaction_prerequisites_cli.py` checks 22 LOCK or SET CONSTRAINTS production pairs and two prepared termination pairs in both spellings on PostgreSQL 16.15. It compares lock modes in `pg_locks`, constraint timing using a dangling foreign-key insertion, and warnings, command tags and first errors. The two-phase controls use a private cluster with two prepared slots. They compare empty, inaccessible and available entries, verify the remaining inventory and test whether writes become visible after finishing.
