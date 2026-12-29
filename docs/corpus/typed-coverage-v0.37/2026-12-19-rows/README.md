# PostgreSQL 16.15 stored expressions, role grants and routine results

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) replay the inputs from the [domain checkpoint](../2026-12-19-domains/README.md). Each script starts independently. The initial catalog comes from a fresh PostgreSQL database. A caller that supplies only `{"tables":[]}` leaves types, roles and dependencies open.

## Generated statements with an explicit empty schema

PostgreSQL accepts 6,207 default-mode inputs in the [production replay](production-pairs.json). Three are empty scripts. Of the 6,204 statements, 558 are valid, 2,450 invalid and 3,196 unsupported with only the tables supplied. All earlier decisions and diagnostic codes are unchanged. The separate type-name replay still gives 103 valid, seven invalid and 352 unsupported.

All 160 new decisions establish that a statement cannot succeed. The first error can still depend on lookup or permission checks.

* [Stored expressions](../../../stored-expressions.md) account for 77 index and 73 statistics commands. The gate compares the two SQL spellings with PostgreSQL in 1,140 statement and context combinations.
* [Object privileges](../../../object-privileges.md) account for ten grants and revocations on large objects. Supplied grants, name inventories and object OIDs allow more precise judgments.
* The [removal checker](../../../object-drop-catalog.md) also checks 202 generated DROP pairs and 36 controls under three supplied catalogs. Those comparisons do not enter the 160 decisions.

## Routine results

Of the 585 direct PL/pgSQL inputs, the explicit empty schema accepts 203, rejects 157 and leaves 225 unsupported. Of the 225, 165 now carry conditional judgments, up from 132. These judgments preserve the original diagnostic while the caller leaves a required input open.

* [Row results](../../../plpgsql-row-results.md) cover 18 definitions, including assignment, row shape and width rules. The tests compare 194 invocations and 180 incompatible inputs, plus strictness and Unicode controls.
* [Scalar operations](../../../plpgsql-scalar-inputs.md) cover six definitions, with 458 calls and 70 controls.
* [Catalog commands](../../../plpgsql-catalog-commands.md) cover nine programs. The gate compares 118 execution observations and 125 controls.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceDomains` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The worktree based on `3bbe0db7` produced parser SHA-256 `8ee8b1f0989fdc155c4438cdbfd93bc2d5ff1a5ffae516960ae525c2aeb24979`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 42,365 theorems and matched 873 inputs and 868 compiled artifacts.

All 418 integration checks passed, including two focused reruns on the same binary. The corrected tests require an overflow rejection for an out-of-range large object identifier and a conditional equality judgment for routines with a named scalar input. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. Results for all 3,284 scalar and 5,514 row cases matched the domain checkpoint. Cleanup removed 9,546 ignored Lean intermediates. A follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
