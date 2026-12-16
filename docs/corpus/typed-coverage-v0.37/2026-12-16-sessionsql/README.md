# PostgreSQL 16.15 SQL session commands and result projections

The [checkpoint](checkpoint.json) replays the inputs from the [argument and identity checkpoint](../2026-12-16-actuals/README.md). The [definition index](definition-replay.tsv) records each original declaration and its rendering. The [conditional entries](open-obligations.tsv) still contain 90 polymorphic SQL definitions and 56 PL/pgSQL programs. The new checks supply additional witnesses for specific contexts without guessing arguments or database contents.

## What changed

* The [SQL session gate](../../../../scripts/check_sql_session_commands_cli.py) checks 39 programs with fresh and supplied settings. It compares the result requirement at definition time, the first failure at invocation and the values visible before and after commit and rollback. The [Lean derivation](../../../../SQLean/RoutineContract/SessionExecution.lean) preserves command order and proves that every successful command contributes one observation.
* The [projection gate](../../../../scripts/check_initial_routine_options_cli.py) checks missing, short and wide result descriptors in quoted and SQL-standard bodies. A SELECT that produces zero rows retains its column descriptor.
* The [PL/pgSQL assignment gate](../../../../scripts/check_plpgsql_query_cli.py) checks row counts, tuple widths, empty results and entry values. The [query tests](../../../../scripts/check_plpgsql_query_value_cli.py) also exercise ordered scopes in JOIN, GROUP BY, VALUES, MERGE and PERFORM.
* The [dynamic command gate](../../../../scripts/check_plpgsql_command_arguments_cli.py) compares 49 calls and 20 guards in original and rendered form, including quoted identifiers, quoted literals and numbered arguments. [Format examples](../../../../Tests/CommandFormatting.lean) check the next implicit argument after an explicit position.
* The [procedure gate](../../../../scripts/check_procedure_call_cli.py) exercises 109 pairs of overload controls. The [initial catalog gate](../../../../scripts/check_initial_callable_cli.py) covers 52 Boolean operator pairs, 23 callable definition pairs and three catalog boundaries.

## Replay

The populations overlap. Earlier statement decisions appear under `sinceActuals` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

Build `d6768d42` passed 370 integration checks, both Lean suites and 1,563 Python unit tests. The trust audit checked 120,561 project declarations including 38,922 theorems. All 13,253 earlier SELECT decisions retained their labels and types, and all 21,247 archived decisions remained unchanged. The checkpoint and both indexes reproduced byte for byte. After removal of 8,776 Lean intermediates, the four binaries retained their digests and 252 typed smoke checks passed.
