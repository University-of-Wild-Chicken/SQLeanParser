# PostgreSQL 16.15 routine inputs and first use

The [checkpoint](checkpoint.json) follows the [statement registration replay](../2026-12-19-registrations/README.md). The [definition index](definition-replay.tsv) records SQL and PL/pgSQL judgments. The cases below supply additional facts to the parser. Different paths or argument values for the same definition count as separate cases, and both spellings are checked.

## SQL routine definitions

For the [callee checks](../../../sql-supplied-signatures.md), six search path and overload inventories are applied to 12 upstream definitions. Three additional cases test widening and ambiguity. Of the resulting 75 registration cases, the previous parser decided 29. It accepted 25 and rejected four. This checkpoint preserves those decisions and resolves the remaining 46, with 25 more acceptances and 21 more rejections. The tests inspect PostgreSQL view dependencies to distinguish competing overloads that would both allow registration.

The [input checks](../../../sql-relation-inputs.md) cover 24 cases from four definitions and ten controls with incomplete or inconsistent catalogs. Fourteen conditional cases now give four acceptances and ten rejections. Two earlier rejections with `42P01` are now conditional. A visible `nextval(text)` can accept a string without resolving it to a relation. PostgreSQL accepts both definitions in those examples. The rule for `nextval(regclass)` now requires evidence that it applies. In all, six cases are valid, 12 are invalid and 16 remain conditional, including the ten controls.

## PL/pgSQL first use

The [record tests](../../../plpgsql-records.md) check ten integer loops. Two previously decided cases still succeed. Four more succeed and four fail with `42703`. A loop that replaces field `a` with `b` can return `b` after one pass. A second pass that reads `a` fails. Four controls with different loop steps, expressions or predicates remain outside this rule.

The [invocation flow checks](../../../routine-body-contract.md) compare 48 declarations with 153 sets of actual arguments. Twenty previously deferred calls now report integer overflow (`22003`) in a reached expression. The controls include a skipped branch, an intermediate overflow and SQL NULL. A first-use result depends on the actual arguments and does not settle whether every call will return successfully.

## Generated scripts

The [paired comparison](input-comparison.json) covers 6,204 nonempty default-mode scripts with an explicit `{"tables":[]}`. There are 565 valid, 3,165 invalid and 2,474 conditional results. For the separate 462 type names, 103 are valid, ten invalid and 349 conditional. Each conditional result has structured prerequisites. An explicit empty PL/pgSQL variable list gives the same counts.

## Routine bodies

The [434 explicit SQL results](../2026-12-19-settings/explicit-sql-replay.json) reproduce the same rows with the table list alone. There are 160 valid, 83 invalid and 191 conditional results. The 585 direct PL/pgSQL declarations and blocks give 203 valid, 157 invalid and 225 conditional results. Two additional psql templates give one rejection and one conditional result. With the initial database the SQL counts are 163 valid, 181 invalid and 90 conditional, and the direct PL/pgSQL counts are 311 valid, 218 invalid and 56 conditional.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceRegistrations` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The local worktree based on `3bbe0db7` produced parser SHA-256 `b6a508ec1f9888c4fafe2c3e7fa678a18d4e8c0ee69cfd1e2e13fc786b0828e2`. Both clean builds produced identical hashes for all four executables. The warning-as-error build, both Lean test suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 44,787 theorems and matched 990 inputs and 985 compiled artifacts.

All 465 integration checks passed in the complete run. All 19 report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 10,833 ignored Lean intermediates. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup.
