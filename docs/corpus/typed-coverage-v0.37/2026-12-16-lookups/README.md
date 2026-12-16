# PostgreSQL 16.15 routine lookup and statement execution

The [checkpoint](checkpoint.json) and [definition replay](definition-replay.tsv) follow the same programs as [the preceding checkpoint](../2026-12-16-overloads/README.md). The examples below supply additional caller, catalog or session facts. Each pair compares the source and its canonical rendering. These groups overlap the replay populations.

## What the new inputs establish

* The [cursor checks](../../../../scripts/check_plpgsql_cursor_entry_cli.py) and [local type checks](../../../../scripts/check_plpgsql_resolved_locals_cli.py) cover 26 PL/pgSQL definitions and blocks. PostgreSQL confirmed 128 successes and 110 exact SQLSTATEs across 119 pairs. Another 47 contexts stay open. The [caller contracts](../../../routine-body-contract.md#plpgsql-first-use-with-supplied-arguments-and-type-bindings) specify parameter values, effective session settings, missing indexes, domain constraints and composite layouts.
* [SQL field lookup](../../../../scripts/check_routine_row_lookup_cli.py) now decides 162 more of 222 routine contexts. It also corrects ten false acceptances. For example, with a table alias `f` and no field named `to_json`, PostgreSQL may interpret `f.to_json` as a function on the row before considering the routine parameter. The [lookup rules](../../../../SQLean/RoutineContract/AliasProjection.lean) distinguish these interpretations. Six controls still require catalog facts.
* The [scalar overload gate](../../../../scripts/check_supplied_scalar_calls_cli.py) checks 88 SELECT pairs and 48 SQL function pairs under declared routine registries. The [selection rules](../../../../SQLean/SuppliedCall.lean) distinguish an absent schema from a missing or ambiguous signature. A further 71 controls retain their unsupported result.
* [Derived queries](../../../../scripts/check_derived_bindings_cli.py) gained 81 decisions and 20 SQL function checks. Three controls require additional metadata. For a nullable-side CTE lock, PostgreSQL can accept Parse and Describe and reject the later plan. The checker records the planning condition separately.
* [Prepared commands](../../../../scripts/check_prepared_cli.py) cover 58 session transitions and 17 executed result descriptors. [Materialization](../../../../scripts/check_prepared_materialization_cli.py) checks 290 original or rendered forms. These include integer overflow before target conversion, ignored extra operands of zero-parameter commands, EXPLAIN versus EXPLAIN ANALYZE and the effect of WITH NO DATA. See the [prepared statement contract](../../../prepared-statement-contract.md).

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceOverloads` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

Build `3f4be2ec` passed 379 integration checks, both Lean suites and 1,563 Python tests. The trust audit covered 126,002 declarations, including 40,108 theorems. All 813 proof artifacts matched the audit inventory. The 13,253 earlier SELECTs retained their outcomes, diagnostics, output columns and collations. All 21,247 archived decisions were unchanged. The checkpoint and both indexes reproduced byte for byte.

With an explicitly empty table catalog, 199 PL/pgSQL bodies were valid, 157 invalid and 229 unsupported. Two psql templates add one rejection and one unresolved body. These results exclude the supplied caller facts above.

Cleanup removed 8,941 ignored Lean intermediates. A new scan found zero, all four executables retained their hashes and 252 smoke checks passed.
