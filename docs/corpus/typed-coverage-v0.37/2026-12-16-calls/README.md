# PostgreSQL 16.15 call and control-flow checks

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) compare the same inputs as the [command batch replay](../2026-12-16-batches/README.md). The [conditional entries](open-obligations.tsv) retain 90 polymorphic SQL bodies and 56 PL/pgSQL bodies. See the [SQL argument probes](sql-polymorphic-families.json) and [PL/pgSQL entry conditions](plpgsql-entry-contracts.json) for their prerequisites. The new checks below exercise calls or declarations with additional facts.

## Invocation checks

* The [read-only checks](../../../../scripts/check_readonly_invocations_cli.py) compare 640 source and rendered contexts with PostgreSQL and both assurance modes. A STABLE or IMMUTABLE function that would write or acquire row locks may still return NULL without entering the body. The check uses a supplied nullness vector for STRICT inputs. Missing vectors preserve the conditional outcome.
* The [block comparison](../../../../scripts/check_plpgsql_cli.py) covers 99 static reports and 164 SQLSTATE observations. It includes PL/pgSQL Boolean input, disabled assertions, SQL WHERE predicates, and numbered parameters with and without a corresponding quoted local.
* The [entry comparison](../../../../scripts/check_plpgsql_control_entry_cli.py) covers 24 source and rendered pairs. It separates missing relations from cursor-state errors, tests positioned updates and deletes, and checks trigger setup independently of firing. Supplied portal information can resolve a rebound cursor name.
* [Record targets](../../../../scripts/check_plpgsql_record_cli.py) distinguish an unassigned record, a known descriptor and a missing field. [PERFORM](../../../../scripts/check_plpgsql_perform_rows_cli.py), [WITH](../../../../scripts/check_plpgsql_cte_cli.py) and [query controls](../../../../scripts/check_plpgsql_query_cli.py) exercise column and argument lookup inside JOIN conditions, including ambiguous references. [Type references](../../../../scripts/check_plpgsql_type_refs_cli.py) cover collation and typmod inheritance.
* The [table controls](../../../../scripts/check_supplied_table_declarations_cli.py) supply index OID order for nine paired choices and default-partition key values for 19 cases. They check nine legal changes, nine conflicting scans and one prior structural error. The [snapshot contract](../../../table-ddl-contract.md) explains when missing metadata leaves an alteration undecided.

## Replay

The populations overlap. Each report compares its preceding decisions under `sinceBatches`. A static acceptance is conditional on its profile. A rejection in a fresh database can reflect missing objects.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream scripts](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

Local verification covered both Lean suites, 117,641 project declarations, 1,563 Python tests and 365 integration checks. One integration check passed on rerun against the same binary after updating the expected first-use results for three zero-argument routines. All 21,247 archived decisions and 13,253 earlier SELECT observations were unchanged. Both indexes reproduced byte for byte. Cleanup removed 8,644 ignored Lean intermediates, left zero matching files and preserved all four executable digests. All 252 smoke checks passed after cleanup.
