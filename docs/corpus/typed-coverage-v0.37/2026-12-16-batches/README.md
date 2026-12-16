# PostgreSQL 16.15 argument binding and routine commands

The [checkpoint](checkpoint.json) compares the fixed upstream populations with the [previous replay](../2026-12-16-fixtures/README.md). All 37,385 accepted upstream scripts again have typed syntax. With the initial catalog, 9,570 pass static analysis and 27,815 have a rejection. The [definition index](definition-replay.tsv) keeps registration separate from invocation. The [146 conditional entries](open-obligations.tsv) include 90 polymorphic SQL bodies and 56 PL/pgSQL bodies. The [SQL probes](sql-polymorphic-families.json) and [PL/pgSQL checks](plpgsql-entry-contracts.json) record which inputs or prior steps each needs.

The additional replays preserve every earlier outer decision. Each report records its input hashes and comparison with the previous replay under `sinceFixtures`. The populations overlap.

| Static decisions | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

## Bodies and statements with additional context

* [SQL function commands](../../../../scripts/check_routine_commands_cli.py) cover function arguments in MERGE, including a qualified argument with the same name as a column, and EXPLAIN over the same mutation. The quoted table cases distinguish analysis of all queries from later execution of CREATE, ALTER and DROP. Native rollback checks compare the returned values, affected rows and table layouts.
* [Dynamic SQL](../../../../scripts/check_plpgsql_dynamic_cli.py) checks 76 routine cases in source and rendered form, plus DO and procedure effects and syntax controls. Batch members share USING arguments. The final command supplies INTO. A cursor requires a single plan. [First-use bindings](../../../../scripts/check_plpgsql_command_binding_cli.py) cover local command text and a restricted integer substitution.
* [Procedural queries](../../../../scripts/check_plpgsql_query_value_cli.py) and [MERGE analysis](../../../../scripts/check_merge_join_cli.py) exercise argument and column visibility, grouping, and ORDER BY with VALUES. The MERGE comparison separates 130 rollback executions, 140 Parse/Describe observations, 32 analysis errors and controls for JOIN and WHERE. A descriptor does not establish that a non-Boolean match expression executes safely.
* [SQL catalog bodies](../../../../scripts/check_catalog_sql_bodies_cli.py) compare 46 previous positive definitions, 15 formerly unresolved failures, neighboring definitions, and 32 address and log-position arithmetic examples. [Assignment checks](../../../../scripts/check_local_value_cli.py) include SQL result coercion and PL/pgSQL first-use errors. An untyped NULL projected as text cannot satisfy an integer SQL function result, even with an explicit empty table list.
* [Supplied tables](../../../../scripts/check_supplied_table_declarations_cli.py) compare 153 storage and namespace cases with PostgreSQL. Of these, 52 succeed, 100 have a rejection, and one needs the relative order of competing unique indexes. The [CREATE TABLE replay](../../../../scripts/check_create_table_vendored_contract_cli.py) independently checks 2,638 sources with explicit catalogs, including 1,025 successes and 1,613 matching rejections.

The specialized checks use their stated catalog, argument and execution assumptions. They do not establish a decision for arbitrary user code, new catalogs or unknown runtime command text.

## Verification

All 363 integration checks passed locally after correcting the explicit-schema NULL expectation and rerunning the SQL body and catalog scope checks. Both Lean suites and all 1,563 Python unit tests passed. The trust audit checked 116,790 project declarations and the input and artifact hashes matched. The cumulative replay preserved the 21,247 prior decisions. Two runs produced identical checkpoint and index files. Cleanup removed 8,622 ignored Lean intermediates. All four executable hashes matched afterward, and 252 smoke checks passed.
