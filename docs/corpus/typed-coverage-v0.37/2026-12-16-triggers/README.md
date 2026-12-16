# PostgreSQL 16.15 triggers, exception handlers and grouped queries

The [checkpoint](checkpoint.json) and [definition replay](definition-replay.tsv) compare the same SQL and PL/pgSQL programs as the [previous session checkpoint](../2026-12-16-sessionsql/README.md). An explicit empty catalog can now certify the scalar body of `excpt_test4()`. The first matching handler returns the message from division by zero. Seven other previously unsupported entries now have decisions. All earlier acceptances and rejections were preserved. There are 199 valid, 157 invalid and 229 unsupported bodies in this context.

## What changed

* The [handler gate](../../../../scripts/check_pl_handlers_cli.py) exercises 29 blocks, nine scalar functions and three guards. The [PL/pgSQL contract](../../../../SQLean/PLpgSQL/Spec.lean) checks all handler arms and can prove a result from the selected action when the first error is known.
* The [trigger gate](../../../../scripts/check_plpgsql_trigger_bodies_cli.py) checks 45 upstream firings, 10 additional firings, 66 row-image cases and 16 argument cases. For 23 upstream bodies with missing relation facts, the checker reports a compatible assignment descriptor. A caller still needs to supply the actual writable fields.
* The [dynamic SQL gate](../../../../scripts/check_plpgsql_command_arguments_cli.py) checks 90 calls and 21 guards in both spellings. The formatter tracks argument positions, field width in characters and total bytes independently.
* The [aggregate gate](../../../../scripts/check_aggregate_cli.py) checks 106 cases and 207 native SQLSTATE observations. Grouping can use input names, target aliases and ordinals. The [window frame gate](../../../../scripts/check_window_frames_cli.py) resolves all 214 tested key and offset combinations with 49 acceptances and 165 rejections.
* The [expression boundary gate](../../../../scripts/check_expression_boundaries_cli.py) checks 37 initial cases, 69 cases with supplied catalogs and six registry controls. The [assignment checks](../../../../scripts/check_plpgsql_subscript_store_cli.py) compare the first failure of indexed and sliced writes against PostgreSQL.
* The [prepared-statement gate](../../../../scripts/check_prepared_cli.py) checks 52 session steps in both spellings and at both assurance tiers. It compares each registry with PostgreSQL and checks 11 execution descriptors and results. The [Lean rules](../../../../SQLean/PreparedContract/Report.lean) tie each inferred parameter to the original definition and a transition on the actual prior registry.
* The [XMLTABLE checks](../../../../scripts/check_pg_xmltable_cli.py) include 52 nested scope checks. The [source judgment](../../../../SQLean/SelectContract/Spec.lean) preserves the preceding tables when the right side of a CROSS JOIN ends in XMLTABLE. The [rendering proof](../../../../SQLean/RenderContract/ValidityPreservation.lean) preserves this binding under parameter translation.
* The [mutation gate](../../../../scripts/check_mutation_contract_cli.py) checks 193 source and canonical pairs plus a case with a supplied unique index. The [subquery checks](../../../../scripts/check_nested_aggregate_cli.py) and [correlated EXISTS checks](../../../../scripts/check_correlated_exists_cli.py) track scope, aggregation and the first failing clause.

## PL/pgSQL entry checks

The [entry gate](../../../../scripts/check_plpgsql_source_entry_cli.py) exercises seven new decisions in addition to the selected division handler. An array extension would require 4,294,967,296 elements and fails with `54000`. The six positive cases cover a read-only transaction-ID query, two blocks of object-address probes, a caught null assignment, a loop with ten caught divisions and a diagnostic cast to `regprocedure`. The [Lean derivations](../../../../SQLean/PLpgSQL/SourceEntry.lean) state which cases depend on built-in signatures, a writable primary or the absence of external failures.

Six additional event functions have conditional requirements. Their direct results remain unsupported until a firing is supplied. For two of them the caller must also supply the first row and complete evidence of a missing helper or target. The gate checks the event and function OIDs against the pinned PostgreSQL version.

Among the 229 explicitly unsupported bodies, the independent initial environment gives 109 valid, 64 invalid and 56 unsupported results. Missing facts include command strings, actual arguments and trigger descriptors. These populations overlap the registration counts.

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

Build `f89e158c` passed all 371 integration checks, both Lean suites and 1,563 Python unit tests. The trust audit checked 121,908 declarations including 39,514 theorems. The checkpoint and both indexes reproduced byte for byte. All 21,247 archived decisions were preserved. All 13,253 earlier SELECTs kept their verdicts, column names and types. Sixteen scalar replay cases changed only their proof profile and external conditions. After cleanup of 8,842 Lean intermediates, all four executable digests matched and 252 typed smoke checks passed.
