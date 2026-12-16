# PostgreSQL 16.15 overloads, windows and routine entry

The [checkpoint](checkpoint.json) and [definition replay](definition-replay.tsv) cover the same programs as [the preceding checkpoint](../2026-12-16-triggers/README.md). The checks below supply arguments and catalog entries missing from the bare scripts. They are separate comparisons and overlap the fixed statement populations.

## What the new inputs establish

* The [PL/pgSQL entry gate](../../../../scripts/check_plpgsql_concrete_entry_cli.py) checks 23 source occurrences with 21 distinct SQL hashes. Among 93 original and canonical pairs, PostgreSQL confirmed 112 successful calls and 74 SQLSTATE rejections across both spellings. Another 60 controls with insufficient caller facts retain their diagnostic. The [entry rules](../../../../SQLean/PLpgSQL/ConcreteEntry.lean) cover date input, anonymous records, recursive traversal and recovery from a missing callee. See the [input formats](../../../routine-body-contract.md#supplied-plpgsql-invocations).
* The [SQL membership gate](../../../../scripts/check_sql_membership_bodies_cli.py) checks 76 forms including two upstream definitions. The [Lean judgment](../../../../SQLean/RoutineContract/MembershipExecution.lean) follows grants and revocations in order and stops at the first failure. The graph is the effective role membership at entry.
* [Range functions](../../../../scripts/check_table_functions_cli.py) use an explicit list of names whose overloads are complete. The [selection rule](../../../../SQLean/SelectContract/Spec.lean) checks input arity, implicit conversions, preferred types, unknown arguments and literal conversion. Tests include 72 SELECT spellings and [58 SQL routine forms](../../../../scripts/check_sql_from_arguments_cli.py). The checks compare native column types, labels and collations at the contract tier. The checked tier reports type families.
* [Window tests](../../../../scripts/check_window_compositions_cli.py) compare 12 unchanged upstream queries, 70 expressions, nine grouping contexts and 31 SQL routine definitions in both spellings. They include illegal window placement in DML RETURNING. The [grouping rule](../../../../SQLean/SuppliedWindow.lean) uses declared key columns and deferrability. The tests do not invoke mutating SQL functions.
* [Writable WITH](../../../../scripts/check_writable_with_cli.py) exercises 180 supplied contexts in both spellings. Of these, 166 previously unsupported contexts gained 36 acceptances and 130 rejections. Nine retained their acceptance, with two corrected RETURNING star descriptors. Five remain guarded. The [nominal typing rules](../../../../SQLean/WithContract/NominalSpec.lean) keep schema-qualified enum identity through CTE output and assignment.

## Diagnostic changes

The [window EXPLAIN replay](window-explain.tsv) records 34 statements from the pinned [window.sql](../../../../fixtures/statement_families/sources/postgres/src/test/regress/sql/window.sql), each in two spellings. All 68 inputs still fail on a missing table. The preceding build reported `relation_binding` at the contract tier and `expanded.rejected` at the checked tier. Both tiers now report `postgresql.42P01`, matching PostgreSQL 16.15 on all 68 inputs. These EXPLAINs do not use ANALYZE. All 13,253 prior SELECT decisions kept their descriptor, diagnostic and profile.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceSessionsql` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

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

Build `91d297b1` passed 374 integration checks, both Lean suites and 1,563 Python tests. The trust audit checked 123,493 project declarations including 39,812 theorems. All 21,247 archived static decisions were unchanged. The checkpoint summary and both indexes reproduced byte for byte. The explicit empty-catalog replay still has 199 valid, 157 invalid and 229 unsupported PL/pgSQL bodies. No additional caller facts were assumed in this replay.

Cleanup removed 8,897 ignored Lean intermediates. A second scan found zero. All four executable hashes matched and all 252 smoke checks passed.
