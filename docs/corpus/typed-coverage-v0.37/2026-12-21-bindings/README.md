# PostgreSQL 16.15 bindings and first-use checks

The [checkpoint](checkpoint.json) follows the [routine input replay](../2026-12-21-routine-inputs/README.md). Its [definition index](definition-replay.tsv) records SQL and PL/pgSQL judgments. Each registration, argument vector or trigger firing below has its own supplied facts. The two spellings of a case count once.

## Generated scripts and role changes

The [paired replay](input-comparison.json) applies the parser to 6,204 nonempty generated scripts with an explicit `{"tables":[]}`. Six more scripts are invalid, bringing the totals to 565 valid, 3,171 invalid and 2,468 conditional. Each conditional result records its prerequisites. Adding an explicit empty PL/pgSQL variable list gives the same counts.

The [role checks](../../../role-ddl.md) exclude membership in one's own role and malformed expiration dates. A contradiction can exclude every successful transition before the catalog determines which error comes first. In the 486 role pairs, decisions rise from 29 to 35 with just the empty table list and from 452 to 458 with the role names supplied. All 486 full reports agree with the previous checkpoint. The [PostgreSQL comparison](../../../../scripts/check_role_prerequisites_cli.py) uses rollback for 484 pairs and a parse check for two literal-option pairs. The six new exclusions produce five `0LP01` errors and one `22007` with the superuser profile. The ordinary actor encounters `42501` first.

## Raw type names

With just the empty table list, the separate 462 generated names give 103 valid, ten invalid and 349 conditional results. The [binding tests](../../../raw-type-requirements.md) supply catalog identities and generated arrays for 352 domain lookups. The preceding parser deferred all 352 under these inputs. Now 349 resolve with the same OID, type modifier and SETOF flag as PostgreSQL, and three invalid modifiers give `42601`. Seventeen further checks cover generic type spellings such as `text` when an earlier schema supplies a type with the same name. Incomplete namespace inventories can still prevent a decision.

## SQL registrations

The [nextval overload tests](../../../sql-relation-inputs.md) apply 37 routine inventories to two definitions. The previous parser accepted five, rejected nine and deferred 60. With a registry it now accepts 20 and rejects 54. The same decisions hold with an additional matching language inventory. All 14 previously decided cases retain their status. Seven earlier literal-conversion diagnostics change to six ambiguous calls (`42725`) and one procedure in a function context (`42809`). The tests compare successful function bindings through PostgreSQL dependencies. An inventory of names alone can leave the call conditional.

## PL/pgSQL first use

The [integer expression tests](../../../routine-body-contract.md) check 80 functions with 289 argument vectors. Of 136 additional vectors, 114 were previously conditional. Now 48 of those calls return successfully and 66 report errors. The tests cover signed division and remainder, zero divisors, overflow, null operands, skipped branches and the order of loop-bound checks.

The [trigger tests](../../../plpgsql-trigger-bodies.md) exercise stored fixed-width and varying-width character values. Of 75 previously deferred firings, 47 succeed, 17 fail with `22001`, nine with `22P02` and two with `22003`. Direct assignment to an unconstrained `bpchar` field preserves trailing spaces, while concatenation via text removes them. Twelve malformed input images stay conditional. Firing a trigger with a particular row and invoking a function with particular arguments are separate from validating the definition.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceRoutineInputs` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `79278a684c1422bfc11e84996bcf1061ca43bdf292c366a43bbb13e2aef5f924`. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 45,034 theorems and matched 997 inputs and 992 compiled artifacts.

All 468 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,910 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
