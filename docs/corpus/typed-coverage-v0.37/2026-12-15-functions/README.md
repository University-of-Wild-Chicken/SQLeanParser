# PostgreSQL 16.15 catalog queries, functions and routine bodies

PostgreSQL accepted 37,385 of 37,807 distinct SQL slices in 286 upstream files. SQLean built typed ASTs for every accepted slice. The default static contracts decide **35,552 of 37,385 statements (95.10%)** in the initial catalog. The [checkpoint](checkpoint.json) identifies the parser, server and sixteen reports. The [coverage guide](../../../postgresql-16-typed-coverage.md) gives the replay commands.

## Change since the access checkpoint

| Statement result | [Previous](../2026-12-15-access/checkpoint.json) | Newly decided | Earlier results corrected or withdrawn | Current |
| --- | ---: | ---: | ---: | ---: |
| Valid | 7,768 | +335 | +124 | 8,227 |
| Invalid | 27,024 | +658 | −357 | 27,325 |
| Unsupported | 2,593 | −993 | +233 | 1,833 |

The [cumulative replay](postgresql-static-progress.json) preserves the earlier 18,421 comparisons and adds 993 from the earlier open index. For each distinct command the replay compares the original and canonical spelling with PostgreSQL 16.15. A separate [SELECT audit](initial-relation-audit.json) checks corrections to previously decided inputs. With 233 withdrawals the net gain is 760 decisions.

| Previously unsupported inputs | Valid | Invalid |
| --- | ---: | ---: |
| Object definitions, changes and removals | 69 | 425 |
| CREATE TABLE | 11 | 112 |
| COPY | 11 | 49 |
| CREATE TABLE AS and materialized views | 25 | 9 |
| Views | 0 | 33 |
| SELECT | 219 | 30 |
| Total | 335 | 658 |

The [object replay](../../../../scripts/check_initial_objects_cli.py) compares 36 creations and 33 guarded removals that leave the catalog unchanged. It verifies the stored rows or absence of changes in a rolled-back transaction. The [table checks](../../../../scripts/check_create_table_initial_cli.py) validate the first error and the database's UTF-8 collation inventory. The [transfer replay](../../../../scripts/check_initial_transfer_cli.py) includes COPY output, physical placement, populated rows and five division errors during population. A successful SELECT description alone would miss those errors.

The 249 new SELECT decisions include 136 stock calls, 36 collation cases and 77 catalog queries. The [function inventory](../../../../scripts/check_initial_functions_cli.py) checks 1,542 positional candidates and 1,570 paired calls with NULL arguments. The [system inventory](../../../../scripts/check_initial_system_relations_cli.py) checks all 1,190 attributes in 131 additional relations, including order, type, collation and nullability. All three star projections per relation are checked against PostgreSQL. The combined inventory describes 134 of 140 ordinary pg_catalog tables and views. The other six are pg_attribute, pg_statistic, pg_statistic_ext_data, pg_stats, pg_stats_ext and pg_stats_ext_exprs.

## Why earlier SELECT decisions changed

The prior checker used an empty application schema to reject references to stock relations. For example, a query reading pg_constraint can fail because a regclass literal in its WHERE clause names a missing user table. Reporting that pg_constraint was missing gave the same SQLSTATE for the wrong reason.

The [frozen binding cohort](../../../../fixtures/statement_families/postgresql-2026-12-15-bindings.json) contains 3,974 prior generic relation rejections. PostgreSQL reported 3,625 missing relations, accepted 313 queries and gave a different error for 36. The corrected checker gives 119 valid results and 3,622 matching rejections. It defers 233, including 23 with native SQLSTATE 42P01 where the checker cannot establish the failing lookup. Of the 349 prior SQLSTATE disagreements, 139 have a new matching decision and 210 remain open.

The [other SELECT cohort](../../../../fixtures/statement_families/postgresql-2026-12-15-earlier-selects.json) adds 2,532 previously decided inputs. Six BIT and VARBIT SUBSTRING expressions now have the PostgreSQL result type BIT with no length modifier. A negative length can still fail on execution. A recursive SEARCH referencing the recursive name through a local WITH clause now gives 0A000. A missing FROM relation precedes a duplicate WINDOW error. Across this cohort 2,357 descriptors and 121 exact error codes match. Another 51 generic rejections match rejection status only. Three queries mention unbound parameters. PostgreSQL's protocol infers their types while the default SQLean environment supplies no parameter bindings.

The [audit](../../../../scripts/check_initial_relation_audit_cli.py) uses protocol Parse and Describe for both spellings, without Bind or Execute. It checks both standalone assurance modes for changed decisions. Supplying an explicit schema, including an empty one, keeps the caller's catalog in control.

## Built-in language bodies

All 434 SQL registrations, 505 PL/pgSQL registrations and 82 inline compilations matched PostgreSQL on both spellings. The [definition index](definition-replay.tsv) separates definition time from invocation. Two psql template expansions account for the difference between 587 PL/pgSQL occurrences and 585 direct inputs.

| Direct body judgment | Valid | Invalid | Unsupported | Total |
| --- | ---: | ---: | ---: | ---: |
| SQL | 163 | 181 | 90 | 434 |
| PL/pgSQL | 241 | 193 | 151 | 585 |

The [first-use tests](../../../../scripts/check_initial_pl_bodies_cli.py) check 85 distinct commands at 87 locations, preserving the 50 previous occurrences. The 37 additional trigger cases have 30 successes and seven errors. Data triggers assume a BEFORE INSERT firing on a fresh public.probe with the indicated descriptor, without transition tables or other triggers. Three event-trigger loops depend on the specified event. These judgments are conditional on the firing context.

Every one of the 90 polymorphic SQL occurrences has a [family certificate](../../../../SQLean/RoutineContract/PolymorphicFamily.lean). The [native replay](sql-polymorphic-families.json) confirms all 601 certified argument vectors. Of 77 probes outside the selected domains, 14 have valid certificates and 12 have exact rejections. Of the remaining 51 PostgreSQL accepted six and rejected 45. All 22 declarations limited to the arithmetic domain have wider counterexamples. A caller still has to supply argument types and, where needed, a record descriptor. The [original calls](polymorphic-source-calls.json) and [additional calls](sql-additional-invocations.json) overlap these declarations.

## Remaining work

The [open index](open-obligations.tsv) identifies each input by population, source location, diagnostic and hashes of both spellings. The 1,833 open statements include 1,088 SELECTs, 103 CREATE TABLE commands and 80 CREATE EXTENSION commands. Of the 151 open PL/pgSQL bodies, 49 fail registration and seven fail inline compilation. The 95 successfully defined cases include 22 needing further expression analysis, 18 requiring polymorphic arguments and 15 requiring dynamic SQL. The statement and body populations overlap. The corpus measurements cannot establish completeness for arbitrary PostgreSQL programs.

## Local verification

The parser SHA-256 is `69bb08d9a5b69ec7d77415849733edaf82605e9b2204451d666b739d7c454814`. All 270 local integration checks passed on that binary, including a rerun of the explicit-schema table check. The first run of that check expected exactly 48 unindexed partitioned parents. The revised check retains their original digest and verifies the three new temporary parents separately through COMMIT. The explicit-schema cohort now has 937 certified creations, 1,517 matching rejections and 184 open cases out of 2,638.

Both Lean test executables, the compiled trust audit, 1,497 Python tests and 89 fixture and review checks passed. The application replay retained all 268 matching descriptors. An independent replay matched the 993 added comparisons and 1,986 standalone assurance results. Regenerating the checkpoint, definition index and open index produced byte-identical files.

Cleanup removed 7,643 ignored Lean intermediates (1,480,959,258 bytes). No matching intermediates remained, all four executable hashes were unchanged and 51 typed smoke checks passed after cleanup.
