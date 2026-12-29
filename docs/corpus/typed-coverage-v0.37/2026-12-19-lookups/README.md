# PostgreSQL 16.15 object lookups, settings and COPY

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) follow the [privilege replay](../2026-12-19-privileges/README.md). Each script starts independently. The same statement can fail for different reasons when the registered objects change.

## Generated scripts

The [production replay](production-pairs.json) includes 6,207 PostgreSQL-accepted default-mode scripts. Excluding three empty scripts, the 6,204 judgments with `{"tables":[]}` comprise 565 valid, 3,057 invalid and 2,582 unsupported. Structured prerequisites accompany 2,195 of the unsupported judgments. The other 387 still lack them. The [paired comparison](input-comparison.json) records the same decisions, diagnostic codes and prerequisite kinds with an explicit empty PL/pgSQL variable list. The 462 type names remain at 103 valid, ten invalid and 349 conditional.

| Family | Previously without prerequisites | New acceptances | New rejections | New conditional results |
| --- | ---: | ---: | ---: | ---: |
| [COPY](../../../copy-prerequisites.md) | 66 | 3 | 48 | 15 |
| [Text search](../../../text-search-prerequisites.md) | 29 | 0 | 0 | 29 |
| [Database commands](../../../database-ddl.md) | 27 | 0 | 1 | 26 |
| [Tablespaces](../../../tablespace-ddl.md) | 57 | 0 | 50 | 7 |
| [Session settings](../../../guc-contract.md) | 68 | 0 | 2 | 66 |
| [Schemas](../../../create-schema-contract.md) | 35 | 0 | 7 | 28 |
| [Object properties](../../../alterobject-prerequisites.md) | 41 | 0 | 0 | 41 |
| [CLUSTER and REINDEX](../../../maintenance-prerequisites.md) | 21 | 0 | 4 | 17 |
| [Column indexes](../../../indexlookup-prerequisites.md) | 29 | 0 | 1 | 28 |
| Total | 373 | 3 | 113 | 257 |

The three newly accepted COPY queries use the client protocol with no relation privilege checks. Of the 48 excluded COPY commands, 40 have conflicting options, seven have an invalid subject and one has an invalid destination. Tests leave file destinations unopened. Text search comparisons use five inventories, including a local parser that registers the token names used by the generated commands. Index admission does not predict the physical outcome of concurrent index creation.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sincePrivileges` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `d9dc52c6363e8a447f23ea1a405f164973847ee35ffcb1edc526f8b2b2df88d7`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 44,372 theorems and matched 952 inputs and 947 compiled artifacts.

All 446 integration checks passed, including focused reruns on the same binary for REINDEX SYSTEM CONCURRENTLY and COPY controls. The initial-catalog checks still compare their original SQLSTATEs. The explicit table list now rules out concurrent system reindexing, bad COPY options and relative output paths independently of those native errors. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,415 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
