# PostgreSQL 16.15 name resolution and exception handlers

This [checkpoint](checkpoint.json) follows the [identity and invocation replay](../2026-12-21-identities/README.md). The [definition index](definition-replay.tsv) records SQL and PL/pgSQL judgments. Each comparison uses both source SQL and the parser's rendering. Inputs can overlap across tests, so these counts describe each test separately.

## Type lookup from existing inventories

The [type-name replay](../../../raw-type-requirements.md#reusing-a-closed-object-name) checks all 349 pairs that need more facts with just a table list. The preceding parser also deferred them when supplied with a closed owner inventory. With the requested type installed, all 349 now resolve to their actual PostgreSQL OIDs. Before installation, 346 fail with `42704` and three resolve to existing types. The checks also cover 57 lookups in alternate object inventories, eight missing types resolved from table namespaces and 15 guards. A namespace can prove absence without supplying an OID for a present type.

## Relation commands

The [relation lookup replay](../../../relation-lookup.md) uses 205 generated ALTER pairs under 846 combinations of target, privilege and session data. All were previously deferred in these contexts. The new rules accept 81 combinations, reject 539 and defer 226. Every pair gains at least one decision. Seven physical-column controls and 21 guards test order and scope. The rules leave the action open when an unobserved property could change the result.

## SQL and PL/pgSQL arguments

The [fixed-position and enum comparison](../../../polymorphic-nulls.md) checks 1,404 argument vectors on 14 declarations. The prior parser deferred 678, treated 663 as malformed input and decided 63. PostgreSQL accepts 49, fails candidate lookup on 1,314 and cannot determine types on 41.

A second comparison checks 473 vectors on 53 declarations, including ranges and multiranges in element positions. It corrects 455 previous input classifications. There are 348 successes, 75 indeterminate types, 30 lookup failures, 12 missing aggregate overloads and eight return type mismatches. Of 40 STRICT controls, six overlap the element comparison. The parser now distinguishes 24 more calls that return null without evaluating the body from the same functions invoked on non-null values.

## PL/pgSQL exceptions

The [handler replay](../../../routine-body-contract.md) checks 70 functions on 243 argument vectors. Four were previously decided controls. For the other 239, 85 invocations return integers and four return null. Another 135 reach the end without returning, and 15 propagate other errors. The checker follows local variables and FOUND across protected blocks, matches handlers in order and distinguishes a rethrow from a newly raised error. This rule does not model rollback of arbitrary table writes, dynamic option values or localized diagnostic text.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceIdentities` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `706e51b12d8979a66029d3b84c1c3adc375351d5087a3fe1d3f895ed4606bb0e`. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 45,859 theorems and matched 1,012 inputs and 1,007 compiled artifacts.

All 479 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 11,075 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
