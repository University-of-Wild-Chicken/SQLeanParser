# PostgreSQL transaction contracts

The `sqlean-pg16-transaction-v0.1` profile accepts a typed transaction command and a declared session state. A successful derivation specifies the next transaction state, PostgreSQL command tag, empty result descriptor and empty parameter list. The state describes an explicit client transaction block on a PostgreSQL 16 primary, between standalone commands. [Independent judgment, checker and completeness proof](../SQLean/TransactionContract.lean)

[Running transaction modes](running-transaction-modes.md) use this same block state for SET TRANSACTION and direct assignments to the three running characteristics. The mode checker accepts the transaction file on either assurance tier. For typed scripts use the same JSON object under `transactionState` in the schema.

## Commands and rendering

The PostgreSQL parser supports the two `TransactionStmtLegacy` alternatives and the nine one-phase `TransactionStmt` alternatives in the pinned 16.15 grammar. It handles `BEGIN [WORK | TRANSACTION]` and `START TRANSACTION` with any ordered list of isolation level, read-only/read-write and deferrability modes. Modes can be repeated, comma-separated or adjacent. The four isolation levels retain distinct identities. `COMMIT`, `END`, `ROLLBACK` and `ABORT` support the optional transaction keyword and `AND [NO] CHAIN`. Savepoint commands include `SAVEPOINT`, `RELEASE [SAVEPOINT]` and `ROLLBACK [WORK | TRANSACTION] TO [SAVEPOINT]`. Names follow PostgreSQL's `ColId` rules, including case folding, quotation, Unicode escapes and UTF-8 clipping at 63 bytes. [Pinned grammar](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y) · [Typed parser](../SQLean/TransactionParser.lean)

The AST distinguishes `BEGIN` from `START TRANSACTION` because their command tags differ. PostgreSQL maps `END` to commit and `ABORT` to rollback. Omitted chaining and explicit `AND NO CHAIN` produce the same Boolean in the upstream parse tree. Canonical rendering quotes savepoint names and preserves mode order. Identity and PostgreSQL rendering are definitionally equal on these commands. The rendering certificate checks that reparsing reconstructs the same typed command. [Typed syntax](../SQLean/TransactionSyntax.lean) · [Rendering proof](../SQLean/TransactionRendering.lean)

## Declaring a session state

`--assurance contract` and `--assurance checked` accept `--transaction-state FILE`. Omitting the file starts from an idle session with READ COMMITTED, READ WRITE and NOT DEFERRABLE defaults. A report includes the effective input state. Successful output includes `outputTransactionState`, which can be saved directly as the input to the next check, and `commandTag`.

```sh
lake exe sqlean --assurance contract "START TRANSACTION ISOLATION LEVEL SERIALIZABLE READ ONLY" \
  | jq .outputTransactionState > state.json
lake exe sqlean --assurance contract --transaction-state state.json 'SAVEPOINT "first step"'
```

The required `phase` is `idle`, `active` or `failed`. An optional `defaults` object gives the session defaults. An open block may supply `current`, `snapshotTaken` and `savepoints`, defaulting to session defaults, false and the empty stack. The current settings in a failed block are the effective values **after** PostgreSQL's error cleanup. A top-level error can reset a local READ ONLY setting before a later COMMIT AND CHAIN. The caller must supply changes caused by intervening queries, errors and commands outside this profile.

A settings object specifies `isolation` as `readUncommitted`, `readCommitted`, `repeatableRead` or `serializable`, with Boolean `readOnly` and `deferrable`. Each savepoint has a `name` and `entry` settings object. The newest savepoint comes first.

```json
{
  "phase": "active",
  "current": {"isolation": "readCommitted", "readOnly": true, "deferrable": false},
  "snapshotTaken": true,
  "savepoints": [
    {"name": "s", "entry": {"isolation": "readCommitted", "readOnly": false, "deferrable": false}}
  ]
}
```

## Transition rules

- Starting a block applies modes in source order. A second BEGIN in an active block still processes its mode list. Read-only can be enabled after a snapshot or inside a savepoint. Disabling it when already read-only, changing the isolation level, and setting deferrability follow PostgreSQL's first-snapshot and subtransaction guards. [PostgreSQL transaction setting checks](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/variable.c#L544-L641)
- An unchained COMMIT or ROLLBACK from idle stays idle. Chaining requires an open block. COMMIT in a failed block produces the ROLLBACK tag. A chained transaction begins with an empty savepoint stack and no snapshot. An active COMMIT AND CHAIN carries the current characteristics forward. When rolling back subtransactions, PostgreSQL restores entry settings before chaining from the outermost block. [PostgreSQL transaction handling](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/access/transam/xact.c)
- A repeated savepoint name shadows its earlier occurrence. RELEASE removes the nearest matching savepoint and all younger ones. ROLLBACK TO removes younger savepoints, restores the target's entry settings and retains the target name. ROLLBACK TO can resume a failed block. RELEASE and SAVEPOINT require an active block.

The rendering and static contracts model standalone one-phase commands. Server warnings, implicit multi-command blocks, procedures and functions, recovery, parallel workers, deferred constraints, locks, durability and catalog/data effects are external to the profile. The checker models successful transitions from the supplied state. A rejected input carries a diagnostic without a predicted post-error state. The catalog-only validation API requires the explicit transaction contract because a rollback can change the catalog.

## Regression coverage

The native gate checks all 59 unchanged one-phase examples in the statement-family registry (47 `TransactionStmt`, 12 `TransactionStmtLegacy`). Three registered two-phase sources are counted separately. The native session runs 11 authored sequences with their canonical renderings, seven rejection cases and two failed-block recovery cases. These observations include actual command tags, transaction characteristics, savepoint shadowing, and the difference between committing and rolling back a read-only subtransaction before chaining. [Lean tests](../Tests/TransactionContract.lean) · [Native and CLI gate](../scripts/check_transaction_cli.py)

```sh
python3 scripts/check_transaction_cli.py --local-bin /path/to/postgresql-16/bin
```

## Two-phase transactions

The other three `TransactionStmt` alternatives are `PREPARE TRANSACTION 'gid'`, `COMMIT PREPARED 'gid'` and `ROLLBACK PREPARED 'gid'`. The identifier is a string literal and can be empty. The two-phase certificate records the post-command inventory, command tag and idle session state. For an active prepare or an idle finish, provide `twoPhaseTransactions` in the schema JSON. For example, this describes a cluster with two free slots.

```json
{"tables":[],"twoPhaseTransactions":{"database":"postgres","role":"app","superuser":false,
 "maxPrepared":2,"entries":[],"accessedTemporary":false,"exportedSnapshot":false,"pendingNotify":false}}
```

Each existing entry has `gid`, `database` and `owner`. The inventory covers every database in the cluster. The checker compares UTF-8 byte length, duplicate identifiers, configured capacity, database and effective owner. A prepare following temporary-object access, snapshot export or pending notification has a separate rejection rule. Preparing in an idle or failed block returns the ROLLBACK tag. Finishing requires an idle session. The transition assumes a primary server, stable inventory, available locks and successful deferred work. The native gate checks both renderings against live session tags and `pg_prepared_xacts`, then checks visibility of committed and rolled-back inserts. [Lean transition and rejection theorems](../SQLean/TwoPhaseContract.lean) · [Native comparisons](../scripts/check_two_phase_transactions_cli.py)
