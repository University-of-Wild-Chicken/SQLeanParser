# PostgreSQL 16.15 records, windows and routine bodies

The [checkpoint](checkpoint.json) covers 37,807 distinct SQL slices from PostgreSQL revision `f0595c3d839debdb140903621c1b44a4f4d86256`. All 37,385 accepted slices have typed ASTs. The original and rendered forms agree on native root kind and SQLSTATE. The raw trees are identical for 34,147 pairs.

| Initial static judgment | [Previous](../2026-12-15-declarations/README.md) | Current | Change |
| --- | ---: | ---: | ---: |
| Valid | 9,042 | 9,192 | +150 |
| Invalid | 27,658 | 27,687 | +29 |
| Unsupported | 685 | 506 | −179 |
| Decided | 36,700 | 36,879 | +179 |

The static contracts decide 98.65% of native acceptances in the pinned source population. The [open index](open-obligations.tsv) preserves 506 statement obligations, 90 conditional SQL bodies and 56 PL/pgSQL bodies that need additional context. Each statement has its own fresh catalog. Body counts refer to occurrences and overlap with statement counts.

## Statements

| Family | Accepted | Rejected |
| --- | ---: | ---: |
| SELECT | 80 | 4 |
| CREATE TABLE | 47 | 11 |
| ALTER TABLE | 0 | 3 |
| CREATE DOMAIN | 7 | 7 |
| Text search dictionaries | 10 | 4 |
| EXPLAIN | 6 | 0 |

The [cumulative replay](postgresql-static-progress.json) preserves all 20,562 observations from the previous checkpoint and adds 179. Each addition agrees with PostgreSQL and both public assurance modes for the source and canonical SQL. Two valid SELECTs have no target columns. The replay requires an explicit empty descriptor for these exact source and rendering pairs.

The [relation comparison](initial-relation-audit.json) follows 1,088 SELECTs that were open at the [function checkpoint](../2026-12-15-functions/README.md). Of those, 668 now succeed and 123 have matching rejections. PostgreSQL describes 224 of the 297 still open and rejects 73 during analysis. Preparation and descriptor comparisons do not execute the queries.

- The [record rules](../../../../SQLean/SelectContract/ExpressionSpec.lean) check constructor width, field positions, row comparison operands and whole-row references. [Native controls](../../../../scripts/check_record_inputs_cli.py) include JSON functions, anonymous record arrays, nested constructors and collated literals. A record OID by itself does not establish a field descriptor.
- The [window rules](../../../../SQLean/WindowContract/Spec.lean) type the original function arguments separately from the inherited partition, sort and frame clauses. [Window tests](../../../../scripts/check_named_windows_cli.py) check metadata and rows for FIRST_VALUE, LAST_VALUE, LAG, LEAD, statistical and Boolean aggregates, and ARRAY_AGG. The frame can affect the values even when the result types agree.
- The [storage comparison](../../../../scripts/check_create_table_vendored_contract_cli.py) covers all 58 previously open table shape cases and three more table declarations with money columns under initial conditions. Under a separate explicit catalog, 1,022 of 2,638 table creations succeed, 1,535 have matching errors and 81 remain open.
- The [domain rules](../../../../SQLean/InitialCatalog/Definitions.lean) require stock types, operators and a pinned collation inventory. The [dictionary replay](../../../../scripts/check_initial_objects_cli.py) checks the installed sample files, template identities, ordered options and compatible flag encodings. Installation-dependent behavior outside those assumptions remains open.

## SQL

The [definition replay](definition-replay.tsv) covers 434 declarations. Of those, 431 have typed bodies. Two malformed bodies and one two-string AS clause are represented at declaration level. Under initial conditions 163 bodies are accepted, 181 rejected and 90 need invocation types.

All 90 conditional occurrences now have output type derivations. [OutputShape](../../../../SQLean/RoutineContract/OutputShape.lean) covers 62 after binding. [GuardedOutput](../../../../SQLean/RoutineContract/GuardedOutput.lean) covers 28 with generated integer indices, caller record requirements, operation predicates or procedure output rules. Its equality, ordering, minimum, homogeneous addition, integer offset and assignment predicates are checked independently against the [call replay](sql-polymorphic-families.json). All 621 successful result descriptors and 57 first failures match over 678 argument vectors. These observations overlap the [concrete](polymorphic-source-calls.json) and [additional](sql-additional-invocations.json) calls.

The conditions matter. A date can accept an integer offset but cannot be added to another date. The predicate theorem relates each executable test to its proof premise. Neither a successful binding nor a return-type derivation establishes successful execution for arbitrary values.

## PL/pgSQL

All 509 direct programs that register or compile successfully under initial conditions have a body decision. The initial profile gives 307 positive and 222 negative results. Of the 56 others, 49 failed registration and seven failed inline compilation.

The [supplied-catalog comparison](plpgsql-catalog-bodies.json) accounts for all 56 by location and source hash. Both spellings agree on 47 registrations and seven inline compilations. Of those 54 programs, 41 ran successfully and 13 produced the predicted errors. The other two failed compilation with 42601. No execution was attempted for them.

The [routine guide](../../../routine-body-contract.md) records which checks depend on caller values, type descriptors, runtime constraints and installed extensions. Examples include a local table for the foreign trigger, an integer stand-in for an identity function and exactly one argument value for the dynamic relation name. These are supplied-environment results.

## Open assurance results

The [independent replay](open-assurance.tsv) keeps the expanded checker separate from certified decisions. The table includes all 506 remaining statements. PostgreSQL Parse and Describe observations are available for the 297 SELECTs. The other 209 statements have no such observation in this comparison.

| Expanded checker | PostgreSQL described | PostgreSQL error | Unobserved |
| --- | ---: | ---: | ---: |
| Checked | 5 | 0 | 0 |
| Rejected | 193 | 57 | 36 |
| Unsupported | 26 | 16 | 173 |

All 193 rejected queries that PostgreSQL describes remain open. The separate replay of 44 previously misclassified literals agrees on the exact SQLSTATE in both public modes.

## Local verification

The parser executable SHA-256 is `67392043e9ee1654fc12962063cde52dad88beabaa9207a751932eb1b0a37570`. The Lean 4.34.0 audit checked 99,175 declarations including 35,150 theorems. All 709 source and configuration entries and 704 compiled artifacts matched the trust inventory before cleanup. The table rules receive protected relation names as inputs so their specification remains independent of the administrative checker.

Both Lean suites, all 1,528 Python tests and 89 fixture checks passed. The application comparison retains 268 matching result descriptors, six preparation errors and two static rejections.

A separate local comparison used the same 5,514 generated row expressions on both parsers. All 24 previously false acceptances became rejections. The new parser matched 2,085 output descriptors, gave 490 matching SQLSTATEs and rejected 1,442 erroneous queries with generic diagnostics. The remaining 1,497 expressions stayed unsupported. These queries are outside the source coverage totals.

All 275 local integration checks passed with the same parser hash, including the 20,741-statement cumulative replay. A second regeneration reproduced the checkpoint and both indexes byte for byte. After removing 7,742 ignored Lean intermediates, all four executable hashes were unchanged and 206 smoke checks passed.
