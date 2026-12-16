# PostgreSQL 16.15 contextual literals and first use

The [checkpoint](checkpoint.json) and [definition replay](definition-replay.tsv) cover the same upstream inputs as [the preceding checkpoint](../2026-12-16-lookups/README.md). Extra comparisons use source SQL and its canonical rendering. The groups overlap the fixed populations.

## What changed

* The [literal comparisons](../../../../scripts/check_predicate_literals_cli.py) cover 128 queries or mutations, 18 SQL routines and nine PL/pgSQL routines. PostgreSQL accepted 150 query or mutation spellings and rejected 106. It accepted 16 SQL and 12 PL/pgSQL routine spellings and rejected 20 and six respectively. Predicates use Boolean input, while LIMIT and OFFSET use bigint input. When both bounds are malformed, OFFSET fails first in either written order. A missing source in a join still fails before its ON predicate.
* The [CYCLE checks](../../../../scripts/check_cycle_marks_cli.py) compare 151 pairs of queries or SQL functions. PostgreSQL accepts 81 and rejects 70 in each spelling. The [recursive query contract](../../../recursive-cte-contract-v0.31.md) covers type modifiers, input conversion and mark equality, including errors that precede recursive column checks.
* [Utility comparisons](../../../../scripts/check_supplied_utility_cli.py) include 63 standalone commands and 44 SQL bodies in two catalog states, giving 428 observations. The [contract](../../../supplied-utility-contract.md) separates validation of a final SQL result from an error at invocation. The [setting tests](../../../../scripts/check_initial_setting_domains_cli.py) also compare 368 stock descriptors and two legacy aliases.
* The [PL/pgSQL first-use checks](../../../../scripts/check_plpgsql_closed_query_cli.py) compare 96 pairs with a private server and retain 14 pairs as scope guards. They check cursor and loop targets, empty queries, null placement and an exception handler. For the block at `select_parallel.sql` line 200, normal completion follows whether the prefetch setting succeeds or the handler catches `22023`. The [contract](../../../routine-body-contract.md#relation-free-plpgsql-entry) leaves the setting value open.

## Supplied environments

* The [PL/pgSQL polymorphic checks](../../../../scripts/check_plpgsql_polymorphic_entry_cli.py) attach conditional contracts to 18 upstream functions and compare 106 native calls. The [trigger checks](../../../../scripts/check_plpgsql_trigger_branch_cli.py) cover 12 functions and 180 firings. In 124, the trigger skipped the command with a missing target. The other 56 reached it and failed with `42P01`.
* The [cursor transition theorem](../../../../SQLean/CursorContract/Requirements.lean) characterizes the missing session facts for 94 pairs. The [native comparison](../../../../scripts/check_cursor_requirements_cli.py) uses 724 observations and 16 boundary controls. [System column and row lookup](../../../../scripts/check_system_attributes_cli.py) covers 79 SELECT pairs and 135 SQL function pairs with supplied schemas.
* [Domain commands](../../../../scripts/check_domain_production_pairs_cli.py) compare 383 grammar pairs under three supplied type catalogs. A same-named domain, enum and absent object can produce different first errors. Separate [catalog checks](../../../supplied-catalog-checks.md) handle utilities and SQL routine bodies where a command option or a supplied object determines the first error.
* The [raw type-name replay](../../../../scripts/check_initial_raw_types_cli.py) uses the fresh type namespace and a separately supplied inventory. It includes a user enum that shadows a built-in type. Without a type inventory, seven formation errors can be rejected before lookup.
* [Role comparisons](../../../../scripts/check_role_prerequisites_cli.py) cover 486 production pairs. Tables alone suffice to reject 11 cases. Supplying a role directory permits 434 decisions. The full inventory still decides all 486. Native execution covers 484 pairs under two actors. The other two receive Parse checks only.
* [Relation alterations](../../../../scripts/check_relation_production_pairs_cli.py) use 234 pairs with an absent target and two ordinary heap layouts. [Relation settings](../../../../scripts/check_relation_setting_pairs_cli.py) use 98 pairs with twelve supplied catalog states. These judgments require evidence of the target and its kind.
* [Argument transformation](../../../procedure-call-contract.md#argument-errors-before-procedure-lookup) checks 96 CALL and DROP pairs and 261 body wrappers. In 87 top-level calls, the first argument error precedes procedure lookup, so an inventory is unnecessary. Earlier casts and local bindings can prevent this conclusion.
* The [routine body contract](../../../routine-body-contract.md#plpgsql-foreach-with-evaluated-arrays) describes seven FOREACH functions, fourteen dynamic cursor consumers and four inline collation commands. The comparisons cover 80 array calls, 84 cursor calls and 16 DO outcomes. Supplying only a record descriptor no longer misclassifies a declared loop target as an undeclared variable.

## Explicit table-only results

For the same [production pairs](production-pairs.json) as the preceding checkpoint, the table-only snapshot gains 128 script decisions. These include 87 argument errors, 26 CYCLE errors, eleven role decisions and four cursor errors. The snapshot classifies 557 scripts as valid and 1,471 as invalid. Another 4,176 require more information or rules and three are empty. Seven additional type names can be rejected before lookup, leaving 352 that require type information.

On the 585 direct PL/pgSQL inputs, the same snapshot classifies 200 as valid, 157 as invalid and 228 as unsupported. Of those 228, 72 now carry a conditional contract. These results concern the body under a supplied environment. The initial catalog checks registration and first use separately.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceLookups` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

The worktree based on `2f19a480` produced parser SHA-256 `e92d5d78f4f23b5b6aae4a3e4b811dd232bc4854510f27733e8773449c4dc929`. The warning-as-error build, both Lean suites, 1,563 Python tests, 89 fixture and review checks and 396 integration checks passed locally. The last count includes a same-binary rerun of the row entry check after requiring the unresolved composite-array FOREACH contract at plpgsql.sql line 4058. The trust audit included 41,148 theorems. All 836 input and 831 artifact hashes matched before cleanup.

All 21,247 prior statement records matched. A separate replay checked 13,253 SELECTs. Decision replay also preserved the 3,284 scalar and 5,514 row cases. Regenerating the checkpoint and its two indexes reproduced all three files byte for byte. Cleanup removed 9,139 ignored Lean intermediates. A second scan found none, all four executable digests matched and 252 typed smoke checks passed.
