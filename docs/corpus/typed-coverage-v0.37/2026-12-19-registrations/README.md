# PostgreSQL 16.15 registration and statement prerequisites

The [checkpoint](checkpoint.json) follows the [object lookup replay](../2026-12-19-lookups/README.md). The [definition index](definition-replay.tsv) records the SQL and PL/pgSQL body judgments separately from the generated scripts.

## Generated scripts

The [production replay](production-pairs.json) includes 6,207 default-mode scripts accepted by the PostgreSQL raw parser. Three are empty. With an explicit `{"tables":[]}` input, the other 6,204 give 565 valid, 3,165 invalid and 2,474 unsupported judgments. The table list supplies no live session, privilege inventory or object registrations.

Each unsupported script now describes the additional inputs it needs. The [paired comparison](input-comparison.json) records the same decisions, diagnostic codes and prerequisite kinds after adding an explicit empty PL/pgSQL variable list. For the separate 462 type names, 103 are valid, ten invalid and 349 conditional. The [production check](../../../../scripts/check_postgresql_production_pairs_cli.py) requires a nonempty list of obligations for each deferred result, or explicit live-session conditions for cursor operations.

The table covers the 387 scripts that previously had no structured prerequisites.

| Family | Previously without prerequisites | New rejections | New conditional results |
| --- | ---: | ---: | ---: |
| [Query destinations](../../../destination-prerequisites.md) | 92 | 7 | 85 |
| [Transaction control](../../../transaction-prerequisites.md) | 24 | 0 | 24 |
| [Grouping and CYCLE](../../../recursive-cte-contract-v0.31.md) | 6 | 6 | 0 |
| [Extensions](../../../extension-ddl.md), [schema moves](../../../alter-object-schema-dependencies.md), [ownership](../../../bulk-ownership.md) and [comments](../../../object-comments.md) | 72 | 2 | 70 |
| [Collation definitions and version refresh](../../../collation-refresh-and-load.md) | 12 | 4 | 8 |
| [Calls](../../../call-prerequisites.md), [routine bodies](../../../language-prerequisites.md), [handlers](../../../handler-prerequisites.md), [event triggers](../../../event-prerequisites.md), [maintenance](../../../maintenance-target-prerequisites.md), [LOAD](../../../load-prerequisites.md) and [text search definitions](../../../search-definition-prerequisites.md) | 85 | 51 | 34 |
| [Rules](../../../rule-prerequisites.md) | 22 | 19 | 3 |
| [Row policies](../../../policy-prerequisites.md) | 15 | 2 | 13 |
| [Foreign tables and imports](../../../foreign-table-prerequisites.md) | 22 | 2 | 20 |
| [Enums](../../../enum-prerequisites.md) | 16 | 8 | 8 |
| [Ranges and composite attributes](../../../structured-type-prerequisites.md) | 15 | 7 | 8 |
| [ALTER SYSTEM](../../../system-config-prerequisites.md) | 6 | 0 | 6 |
| Total | 387 | 108 | 279 |

A structural rejection excludes a successful registration in the modeled environments. Which error PostgreSQL reports first may depend on the actor or available objects. For instance, a duplicate enum label conflicts with every legal creation even when a preexisting type causes an earlier error.

A prerequisite report leaves the result open. All 85 conditional query destinations have successful and failing PostgreSQL observations in different inventories. Two examples with unresolved external behavior are a foreign schema importer with a custom option and a DO body in a caller-defined language. A report alone establishes neither a successful execution nor a particular SQLSTATE.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceCatalogLookups` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `ab276a6230f4309c23eaac603897aec24e13412fa7d1743dc58ca18c8dc9ebcd`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 44,685 theorems and matched 987 inputs and 982 compiled artifacts.

All 463 integration checks passed, including the generated coverage gate and the retained text search diagnostics. Six tests passed on focused reruns after their empty-catalog assertions were updated for malformed PL/pgSQL blocks, unknown or disallowed encodings, repeated extension options, duplicate range subtypes and destination prerequisites. The series check retains the earlier digest over the original fields and adds one over the complete reports. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,800 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
