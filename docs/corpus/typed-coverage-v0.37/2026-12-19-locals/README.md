# PostgreSQL 16.15 conversions, roles and PL/pgSQL calls

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) use the [previous replay](../2026-12-19-rows/README.md) as their comparison. Each script starts independently. The initial catalog comes from a fresh PostgreSQL database. An explicit schema with only `{"tables":[]}` leaves the type namespace, role memberships and routine registry open.

## Generated statements with an explicit empty schema

In the [production replay](production-pairs.json), PostgreSQL accepts 6,207 default-mode scripts. Three are empty. With only the tables supplied, 558 statements are valid, 2,495 invalid and 3,151 unsupported. All earlier decisions and diagnostic codes are unchanged. The type-name replay still gives 103 valid, seven invalid and 352 unsupported.

* [Casts and transforms](../../../cast-transform-ddl.md) account for 27 of the 45 additional rejections. For each of the other 59 pairs, one supplied catalog permits the operation and another rejects it. The test covers 1,370 comparisons, including 86 pairs under 14 database configurations.
* [Roles](../../../role-ddl.md) account for the remaining 18 rejections. A DROP command with an implicit first target fails for both bootstrap and ordinary actors. They receive different first errors. All 486 earlier full-catalog results are unchanged.
* The [sequence replay](../../../sequence-ddl.md) also checks 83 generated pairs and 108 controls in three supplied catalogs. The 573 comparisons cover 123 successes and 450 failures. These counts are separate from the 45 new decisions.

## Routine results

The explicit empty schema continues to give 203 valid, 157 invalid and 225 unsupported results across the 585 direct PL/pgSQL inputs. Of the 225, 209 have conditional judgments, up from 165. The remaining 16 still need a rule for the open context.

* [Local and caller bindings](../../../plpgsql-local-bindings.md) add eleven local types, two compilation checks and five caller-dependent results. The tests cover signed numeric scales, ordered domain writes, hstore, cursors, GET DIAGNOSTICS, anonymous records and compact date input.
* [Callees and runtime lookups](../../../plpgsql-callee-contracts.md) add 26 conditional judgments. The gate separates 146 native execution observations, 52 open cases and 138 controls.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceRows` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `d61ebc10fe9fce4a63eeb460ba2b74aba5bfd4c721010350a0cb52aaaa76faaa`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 42,801 theorems and matched 885 inputs and 880 compiled artifacts.

All 422 integration checks passed, including three focused reruns against the same binary. The updated checks distinguish impossible casts from casts awaiting registration and require the local type obligation on each of the seven inline blocks. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

All 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors were preserved. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 9,678 ignored Lean intermediates and the follow-up scan found none. The four executable hashes matched and 252 typed smoke checks passed after cleanup.
