# PostgreSQL 16.15 object lookups, renames and drops

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) follow the [relation and settings replay](../2026-12-19-settings/README.md). Every script starts independently. Supplying an empty table list leaves other catalogs unspecified.

## Generated scripts

The [production replay](production-pairs.json) includes 6,207 PostgreSQL-accepted default-mode scripts, of which three are empty. Of the other 6,204 scripts, 562 are valid, 2,834 are invalid and 2,808 are unsupported with `{"tables":[]}`. Structured prerequisites now describe 1,546 of the deferred scripts. The other 1,262 still lack a conditional judgment.

| Command | Generated cases | New rejections | New conditional results | Still lack prerequisites |
| --- | ---: | ---: | ---: | ---: |
| [Object addresses](../../../object-prerequisites.md) | 138 | 8 | 130 | 0 |
| [Owner changes](../../../object-prerequisites.md) | 98 | 1 | 97 | 0 |
| [Renames](../../../rename-prerequisites.md) | 87 | 64 | 23 | 0 |
| [Object removal](../../../object-drop-prerequisites.md) | 98 | 8 | 90 | 0 |
| [Routine properties](../../../routine-property-prerequisites.md) | 67 | 19 | 48 | 0 |
| [Routine removal](../../../routine-drop-prerequisites.md) | 60 | 0 | 60 | 0 |
| [Database commands](../../../database-ddl.md) | 60 | 33 | 0 | 27 |
| [Tablespace commands](../../../tablespace-ddl.md) | 57 | 0 | 0 | 57 |

An equal-name rename can still succeed if a guard skips a missing relation. The replay checks 20 such guards and three routine renames with both available and occupied destinations. A domain can take the scalar name `int4` in a test transaction. Its implicit array still cannot serve as a domain. For conflicting concurrent index removals, the first error depends on whether the command runs inside a transaction. A structural rejection therefore need not predict one SQLSTATE.

Separate native tests cover database and tablespace commands in three catalogs with 44 and 34 additional controls respectively. Those catalogs provide facts absent from the empty table list.

## Effect of the variable list

The [paired input comparison](input-comparison.json) checks both spellings of the snapshot on the same scripts and on 462 accepted type names. It hashes ordered identities, sources, decisions, diagnostics and prerequisite kinds. The parser now treats an explicit empty PL/pgSQL variable list like an omitted list for these inputs. The only differences in the full static responses are six role commands that echo their original snapshot.

| Parser and snapshot | Valid | Invalid | Unsupported | With prerequisites among unsupported |
| --- | ---: | ---: | ---: | ---: |
| Previous, `{"tables":[]}` | 562 | 2,701 | 2,941 | 1,098 |
| Previous, `{"tables":[],"rawModeVariables":[]}` | 558 | 2,669 | 2,977 | 1,098 |
| Current, either snapshot | 562 | 2,834 | 2,808 | 1,546 |

The tables-only comparison adds 133 rejections and 448 conditional results. Every earlier decision and diagnostic is unchanged. The original production snapshot also recovers 36 earlier decisions that had depended on omitting the empty variable list. Four previously rejected aggregate definitions now give the same `postgresql.42P13` diagnostic in both snapshots. The 462 type names remain at 103 valid, ten invalid and 349 conditional.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceSettings` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `690c33ee0d7ddfa7e8ac515d0f123aeff7a308e28c8745d50d6d83061f534d36`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 43,829 theorems and matched 920 inputs and 915 compiled artifacts.

All 437 integration checks passed, including three focused reruns on the same binary. The reruns check the revised aggregate diagnostic, early database option errors and conflicting concurrent index removal. The object replay also checks the eight array refutations. The routine-property specification imports the pinned parameter names and grammar symbols for keyword checks. Those three source dependencies are listed explicitly in the trust audit. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,063 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
