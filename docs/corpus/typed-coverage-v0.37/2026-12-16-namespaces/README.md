# PostgreSQL 16.15 namespaces and routine execution

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) use the [previous inputs](../2026-12-16-contexts/README.md). The implicit fresh database, a supplied list of tables and a complete inventory answer different questions. In particular, an absent table list does not establish the absence of types, functions or roles.

## What changed

* [Table commands](../../../../scripts/check_table_production_pairs_cli.py) cover 246 pairs in three supplied snapshots, with separate fresh-database and partial namespace controls. The checks include typed tables, ALTER COLUMN, DROP and materialization. Temporary objects can exist on entry to a PL/pgSQL block. The embedded checker keeps that namespace open.
* [Callable and type prerequisites](../../../definition-prerequisites.md) exclude 234 definitions in every catalog. Seven shell type requests require registration facts. The comparison uses seven catalog settings and verifies 1,687 pairs.
* [Stored predicates](../../../stored-predicates.md) exclude misplaced DEFAULT expressions in 128 policy pairs and 64 trigger pairs. The [policy](../../../../scripts/check_policy_production_pairs_cli.py) and [trigger](../../../../scripts/check_trigger_production_pairs_cli.py) checks compare the first native error or the resulting catalog rows in four and six states respectively.
* [Routine settings](../../../routine-body-contract.md#settings-written-inside-a-routine) track SET and SET LOCAL across entry, normal return, commit and rollback. The SQL and PL/pgSQL comparison checks 560 outcomes, including four division errors. Three previously deferred PL/pgSQL functions in guc.sql now have body decisions with only a table snapshot.
* [Trigger execution](../../../plpgsql-trigger-bodies.md) distinguishes installation, field typing and a concrete firing. The checker covers 61 declarations. Of 310 native firings, 226 succeeded and 84 failed. There are 96 new decisions for previously deferred calls. Sixteen calls that passed field checks fail on their supplied values.

## Diagnostic corrections

PostgreSQL reports SQLSTATE 42601 before looking for a missing table when FOR SELECT or FOR DELETE carries WITH CHECK, or FOR INSERT carries USING. The [literal comparison](../../../../scripts/check_literal_statement_coverage.py) retains the three original source hashes and checks the change from 42P01. The policy gate independently executes these inputs in a disposable cluster. The earlier and current judgments all reject the statements.

## Explicit table-only results

On the [grammar production pairs](production-pairs.json) the table-only snapshot gains 458 script decisions, comprising 234 callable or type definitions, 128 policies, 64 triggers and 32 table commands. Of these, 457 are invalid and one is valid. The new totals are 558 valid, 1,928 invalid, 3,718 deferred and three empty scripts. The type-name totals remain 103 valid, seven invalid and 352 deferred.

Across the 585 direct PL/pgSQL inputs the same snapshot gives 203 valid, 157 invalid and 225 unsupported results. Of the 225, 110 carry a conditional judgment, up from 72 of 228. The checkpoint records the source location and rule for each such judgment. A descriptor or a firing can give a more specific result.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceContexts` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream scripts](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The fixture reports keep conditional body contracts and observations with supplied values under `conditionalBodies`. In the original population 36 still require command text, 12 require polymorphic arguments and two require signature types. Three further invocations in the additional population require command strings.

## Local verification

The worktree based on `2f19a480` produced parser SHA-256 `c021715e4d43c29d778128e4deb3d49e30d2a957fa340e797aab4c8af09d0759`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed locally. The trust audit included 41,462 theorems.

All 402 integration checks passed against the same binary. The trust inventory matched all 843 inputs and 838 compiled artifacts. The cumulative comparison preserved 21,247 earlier statement records. A separate replay of 13,253 SELECTs found no decision, label or type changes. Decisions also matched for the 3,284 scalar and 5,514 row cases. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The final cleanup removed 9,216 ignored Lean intermediates. A second scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
