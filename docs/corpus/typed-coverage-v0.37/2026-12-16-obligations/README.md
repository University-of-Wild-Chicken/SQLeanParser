# PostgreSQL 16.15 conditional bodies and additional statements

The [original replay](literal-statement-coverage.json) retains all 8,953 outer decisions from the [utility checkpoint](../2026-12-16-utilities/README.md). Each of the 50 deferred invocations now has a separate static contract for the parsed body. The [additional replay](additional-statement-coverage.json) gives both previously untyped scripts a typed AST and decides 116 of 157 deferred outer statements. All earlier decisions and diagnostic codes were preserved in both cohorts.

| Independent judgment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Original statements | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| Additional statements | 449 | 450 | 41 |
| Additional invocations | 1 | 0 | 3 |

A declaration may be acceptable even though its execution needs arguments. Conversely, a missing type can prevent registration of a routine whose result is independently known under stated assumptions. The implicit typed script exposes these facts under `bodyAssurance.staticContract`. Invocation status remains separate.

## Conditional bodies

The [dynamic SQL gate](../../../../scripts/check_dynamic_obligations_cli.py) checks 36 original PL/pgSQL declarations and two additional wrappers. The combined set covers 18 discarded results under handlers, two JSONB captures, two stock probes, 11 prepared statements and five temporary views. The [Lean derivation](../../../../SQLean/PLpgSQL/DynamicObligation.lean) retains the parameters, continuation and command obligations. The instantiation theorem requires the supplied command to meet the relevant result, variable and session conditions. Thirteen pairs of mutations test the exclusions.

The [collation helper](../../../../scripts/check_collation_inspection_cli.py) accounts for the third additional invocation. Four supplied queries exercise preparation, temporary view registration, attribute order and collation identity. The checker re-parses both expanded commands and relates their output columns by position. The result assumes the specified stock catalogs and privileges.

The [polymorphic derivation](../../../../SQLean/RoutineContract/PolymorphicObligation.lean) handles the 12 original SQL declarations and all 90 deferred SQL bodies in the [upstream definition index](definition-replay.tsv). It relates the body program to the concrete signature obtained after argument binding. Two original PL/pgSQL declarations have [missing signature types](../../../../SQLean/InitialCatalog/SignatureObligation.lean). Their registration error and their conditional result are recorded separately. The [upstream index of open invocations](open-obligations.tsv) includes 56 PL/pgSQL cases whose initial definitions failed. The [supplied catalog replay](plpgsql-catalog-bodies.json) records compilation and execution for those cases under its separate setup.

## Additional statements

The [additional index](../2026-12-16-utilities/additional-literals.tsv) has 1,029 distinct inputs, disjoint from the 9,067 original inputs. PostgreSQL accepted 869 scripts containing 940 statements. The two new projections cover a nested SQL function in a PL/pgSQL branch and a three-part relation name. The former was valid under its assumptions and the latter failed relation lookup.

Of the 116 previously deferred decisions, 53 were positive and 63 negative. The new controls cover 36 queries, 26 destinations, 14 table, domain and parameter declarations, 17 type and text search cases, eight operator family cases and 15 ownership changes. The [destination checks](../../../../scripts/check_initial_destination_analysis_cli.py) use Parse and Describe without population for the oversized repeat expression. The [table and parameter checks](../../../../scripts/check_additional_table_inputs_cli.py) include the first cast of a repeated parameter, declarations of later slots, domain coercions and catalog effects. The [ownership checks](../../../../scripts/check_initial_ownership_cli.py) include array companions and direct extension dependencies. Each result depends on its stated catalog and session assumptions.

## Local fixture baseline

The [file hashes](local-fixture-files.tsv) and [source locations](local-fixture-statements.tsv) freeze 9,390 more distinct inputs at 11,942 locations in 411 files. PostgreSQL received each as text for raw parsing only. The extraction excludes overlaps with the two literal sets and vendored SQL after trimming surrounding whitespace and one trailing terminator. It includes material originally written for other dialects. Each statement is interpreted as PostgreSQL with a fresh catalog, without preceding migrations or bound template parameters.

The native parser accepted 8,967 inputs. The public parser projected all of them and returned 4,212 positive, 4,374 negative and 381 deferred results. The largest group consists of 150 C-language declarations with an unexpanded module path. The source index preserves the baseline for later comparisons.

## Verification

The parser SHA-256 was `6dcfafc1d9646f56b40be46cc2cf7b5abbd88573519a70641d4df1ae605ec972`. A preliminary build exposed a checker import in the object specification. The corrected specification uses the existing type inventory. Both Lean suites, 1,562 Python tests and all 339 integration checks passed against the rebuilt candidate. The compiled trust audit covered 113,903 project declarations. All 779 inputs and 774 artifacts matched their inventories, the summary and both indexes regenerated exactly, and all 21,247 prior static comparisons and 13,253 SELECT descriptors were preserved. Cleanup removed 8,512 ignored Lean intermediates. Four executable hashes were unchanged and 252 typed smoke checks passed afterwards.
