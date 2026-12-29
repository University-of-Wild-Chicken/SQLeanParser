# PostgreSQL 16.15 cursor movements, DROP lookup and routine bodies

This [checkpoint](checkpoint.json) follows the [binding replay](../2026-12-21-bindings/README.md). The [definition index](definition-replay.tsv) records the SQL and PL/pgSQL judgments. Each pair below includes a source command and its rendering. Counts refer to pairs. The inputs overlap and cannot be summed.

## SQL cursors

The [cursor comparison](../../../cursor-contract.md) checks 284 forward-only requests with results of size zero, one, two and five. The previous parser decided 100 of these requests. The checker now also accepts 90 requests and rejects 94 with `55000`. For instance, a forward-only cursor on the first row can fetch the second row by absolute position. Repeating that fetch would require scrolling.

A separate comparison uses three table sizes without giving the checker a row count. Bounds from earlier movements settle 51 requests, with six successes and 45 rejections. The tests also follow 68 consecutive movements on scrollable cursors and exercise missing or contradictory position evidence. The checker still needs a live session for cursor commands.

## DROP without a dependency graph

The [lookup rules](../../../object-drop-prerequisites.md) can prove a failed lookup or an unchanged result under IF EXISTS, even with no dependency graph. If the target exists, the checker can still require deletion and dependency facts. For a single table or view, an explicit object inventory takes precedence over the table list alone.

The [comparison](../../../../scripts/check_drop_lookup_cli.py) applies 90 object removals and 60 routine removals to three catalogs. The previous parser deferred all 450 cases with either encoding. The two rows below describe the same 450 inputs. A rename inventory can also describe attached objects and routine signatures.

| Supplied facts | Valid with no change | Invalid | Conditional |
| --- | ---: | ---: | ---: |
| `objectOwners` | 80 | 276 | 94 |
| `renameState` | 86 | 282 | 82 |

## SQL registrations

The [callee checks](../../../sql-supplied-signatures.md) cover omitted defaults, competing procedures and functions, and void results. They compare 12 upstream callers under 15 inventories and include 14 additional probes. Of the 194 cases, 180 were previously deferred. With the supplied signatures, 96 more definitions register and 84 more fail. The earlier 11 acceptances and three rejections retain their status. One rejection now reports a procedure in a function context (`42809`) before any literal conversion. The external C callee `setenv` is represented by a SQL stub with its input and result types. The probes check registration and binding without executing the callee.

## PL/pgSQL first use

The [invocation checks](../../../routine-body-contract.md) cover 125 functions and 455 argument vectors. The 166 additional vectors include 153 that the previous parser deferred. Tracking assignments and loop variables resolves them as 63 integer results, five null results and 85 errors. The errors include 45 paths that reach the end without returning, 20 null-bound errors, 14 overflows, five divisions by zero and one invalid parameter. The 13 previously decided vectors retain their values or SQLSTATEs. The mutable-variable evaluator leaves an invocation conditional if it exhausts 2,048 steps.

## Generated scripts

The [paired comparison](input-comparison.json) applies an explicit empty table list to 6,204 nonempty default-mode scripts. It preserves 565 valid, 3,171 invalid and 2,468 conditional results. The separate 462 type names give 103 valid, ten invalid and 349 conditional results. All conditional judgments carry structured prerequisites. Adding an explicit empty variable list gives the same counts. The additional decisions above use session or catalog information, supplied arguments, or facts established by a preceding command.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceBindings` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `da42419a444d651c9c8543fce1678354ad1b43a6c570749f0fca7729ba6aeb19`. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 45,237 theorems and matched 1,000 inputs and 995 compiled artifacts.

All 471 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,943 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
