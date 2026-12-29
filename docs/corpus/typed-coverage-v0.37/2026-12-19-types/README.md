# PostgreSQL 16.15 type names, table creation and PL/pgSQL inputs

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) use the [previous replay](../2026-12-19-locals/README.md) as their comparison. Each script starts independently. A fresh PostgreSQL database supplies the initial catalog. An explicit `{"tables":[]}` supplies only the table list.

## Generated inputs with only the table list supplied

Of the 6,207 PostgreSQL-accepted default-mode scripts in the [production replay](production-pairs.json), three are empty. The remaining 6,204 yield 558 valid, 2,521 invalid and 3,125 unsupported results. Of those deferred statements, 846 carry structured prerequisites. Earlier decisions and diagnostic codes are unchanged.

* [Table creation](../../../table-creation-prerequisites.md) accounts for 26 additional rejections. The other 116 pairs in this gate each succeed in at least one snapshot and fail in another. The gate covers 2,558 PostgreSQL comparisons across 17 catalogs, including controls.
* The 462 [type-name fragments](../../../raw-type-requirements.md) have 103 valid, ten invalid and 349 conditional results. Three additional rejections involve DEFAULT in a type modifier. Installing the requested enum under a public-first search path makes each of the 349 lookups succeed. The initial type namespace gives 106 valid and 356 invalid results.
* [Operator families](../../../operator-classes.md) and [foreign catalog operations](../../../foreign-catalog-contract.md) have separate snapshot tests. The gates cover 62 generated pairs and 31 controls across five full and five compact catalogs, and 60 generated pairs and 38 controls across four catalogs, respectively.

## Routine bodies

The 585 direct PL/pgSQL declarations and anonymous blocks still produce 203 valid, 157 invalid and 225 unsupported results with only tables supplied. All 225 deferred results now have a conditional judgment on both spellings. The two additional psql templates yield one invalid and one unsupported result.

The 16 newly covered conditions concern five [trigger programs](../../../plpgsql-trigger-inputs.md), two [row variables](../../../plpgsql-row-variables.md) and nine [first-use checks](../../../plpgsql-entry-observations.md). The latter gate exercises 50 concrete observations, 18 open inputs and 70 controls. These judgments separate compilation, registration and invocation. They do not determine arbitrary runtime inputs or installed extension behavior.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceLocals` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `3ad7ef74324def74352845ad9bf7636ac8469017fce0f95a1424c61774406c3a`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 43,254 theorems and matched 902 inputs and 897 compiled artifacts.

All 428 integration checks passed, including three focused reruns on the same binary. The updated checks require separate entry contracts on three PL/pgSQL bodies and a declaration-level rejection of DEFAULT in CHECK, including when a preceding column reference fails first. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 9,865 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
