# PostgreSQL 16.15 privileges, sequences and registrations

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) follow the [object and rename replay](../2026-12-19-renames/README.md). Each script starts independently. An explicit table list supplies no privileges or object registrations.

## Generated scripts

The [production replay](production-pairs.json) includes 6,207 PostgreSQL-accepted default-mode scripts, of which three are empty. With `{"tables":[]}` the other 6,204 give 562 valid, 2,944 invalid and 2,698 unsupported results. Of the unsupported results, 1,938 carry structured prerequisites and 760 do not. The [paired comparison](input-comparison.json) repeats this replay with an explicit empty PL/pgSQL variable list and checks the same decisions, diagnostic codes and prerequisite kinds. The 462 type names remain at 103 valid, ten invalid and 349 conditional.

| Family | Previously without prerequisites | New rejections | New conditional results |
| --- | ---: | ---: | ---: |
| [Object grants](../../../privilege-prerequisites.md) | 87 | 0 | 87 |
| [Extended grants](../../../privilege-prerequisites.md) | 37 | 0 | 37 |
| [Default privileges](../../../privilege-prerequisites.md) | 45 | 7 | 38 |
| [Sequences](../../../sequence-ddl.md) | 82 | 40 | 42 |
| [Operator families](../../../operator-classes.md) | 62 | 19 | 43 |
| [Foreign server objects](../../../foreign-prerequisites.md) | 60 | 9 | 51 |
| [Trigger registration](../../../triggers-prerequisites.md) | 47 | 12 | 35 |
| [Operator and aggregate removal](../../../operator-drop-prerequisites.md) | 44 | 6 | 38 |
| [Replication](../../../replication-prerequisites.md) | 38 | 17 | 21 |
| Total | 502 | 110 | 392 |

Earlier decisions include one of 83 sequence commands and 64 of 111 trigger definitions. The table counts only previously deferred commands. The new rejections rule out a successful transition in the modeled catalogs. The exact first SQLSTATE can depend on the inventory.

Thirty-six current-role default privilege edits have a proof that a template transition exists. They remain conditional because the actual successor and its dependencies require the prior template. All 38 remaining operator and aggregate removals have both a successful and a failing registration. The additional foreign object controls include three calls to installed validators that remain external to the checker. The tests never connect to a foreign server.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceRenames` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream scripts](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The fixture reports keep conditional body contracts and observations with supplied values under `conditionalBodies`. In the original population 36 still require command text, 12 require polymorphic arguments and two require signature types. Three further invocations in the additional population require command strings.

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `99d3458c0002af9cfe8d4fe5106adc26a6a503687660ca907ce8ff51be0b99cb`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 44,166 theorems and matched 934 inputs and 929 compiled artifacts.

All 440 integration checks passed, including focused reruns of the default privilege and foreign wrapper controls on the same binary. The legacy object checks also assert the four unguarded postfix operator rejections. The grammar-context checks verify the new conflict, connection and option diagnostics while retaining the native SQLSTATEs. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,217 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
