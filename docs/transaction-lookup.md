# Prepared transaction and constraint lookup

The [empty inventory rules](../SQLean/TransactionControl/EmptyInventory.lean)
use different session assumptions for two families of commands. An
explicit empty table list alone cannot establish either session state.
The result exposes `externalConditions` and the lookup evidence in
`transactionLookup`. The `staticContract` field retains the requirements
for checking a general session.

## Finishing a prepared transaction

The session is idle on a primary with `max_prepared_transactions = 0`.
The theorem `no_prepared` shows that a well-formed inventory with zero
slots has no prepared entries. After validating the transaction identifier,
the checker requires the two-phase contract to reject the lookup with
`42704`. All 11 COMMIT PREPARED and six ROLLBACK PREPARED inputs reach
this result. The native test checks the setting and the inventory and
executes each command outside a transaction block.

## Changing constraint timing

This check assumes an active transaction with the displayed namespace,
no matching stock constraint, no user constraints and no pending events.
The theorem `empty_events` preserves this state for an empty target list.
One SET CONSTRAINTS ALL IMMEDIATE succeeds, four named lookups fail with
`42704` and one schema lookup fails with `3F000`.

A pending foreign-key violation can cause the immediate check to fail
with `23503`. The [transaction tests](../scripts/check_transaction_actions_cli.py)
exercise that counterexample. A supplied transaction state and its
pending events remain separate inputs.

The [native check](../scripts/check_transaction_lookup_cli.py) compares
[23 upstream statements and six generated scripts](corpus/typed-coverage-v0.37/2026-12-27-window-and-catalog/transaction-lookup.json)
on both spellings, including the command tag and resulting state for success.
