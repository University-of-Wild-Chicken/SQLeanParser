# PostgreSQL 16.15 PL/pgSQL body contexts

The parser at `e4186dff` gives a conditional decision for every direct
PL/pgSQL occurrence in the pinned source sample with exactly
`{"tables":[]}`. The [181 previous deferrals](../2026-12-27-raw-catalog/remaining-plpgsql.tsv)
now have 108 valid and 73 invalid results. The [paired replay](plpgsql-body-context.json)
records the schema assumptions, first error or success, previous diagnostic,
source location and hashes of both spellings.

| Direct source occurrences | Context | Valid | Invalid | Deferred |
| --- | --- | ---: | ---: | ---: |
| 585 PL/pgSQL | Empty table list, previous | 232 | 172 | 181 |
| 585 PL/pgSQL | Empty table list, current | 340 | 245 | 0 |
| 585 PL/pgSQL | Initial database, unchanged | 311 | 226 | 48 |
| 434 SQL | Empty table list, unchanged | 291 | 143 | 0 |
| 434 SQL | Initial database, unchanged | 163 | 181 | 90 |

The PL/pgSQL sample has 505 named definitions and 80 direct DO blocks.
The 181 changed occurrences represent 179 distinct source strings.
Two psql templates are checked separately. All 181 new answers concern
named definitions. The [top-level replay](supplied-statements.json)
still reports 15,881 valid and 21,504 invalid results on 37,385
distinct PostgreSQL-accepted statements. These totals overlap.

## What the body decision means

A script's `static` result describes CREATE. Its `bodyAssurance` describes
the independent body check. Direct `--assurance contract` and
`--assurance checked` calls return the body first, with `creationAssurance`
alongside it. All earlier CREATE results are preserved.

* `staticContract` retains the symbolic prerequisites. Its unresolved
  invocation refers to the general case before choosing an environment.
* `bodyContext.kind` links the choice to the original plan.
  `priorDiagnostic` gives the earlier reason for deferral.
  `site`, `facts` and `externalConditions` specify what was checked.
* `independentOfCreation` means the enclosing CREATE result and body
  result may assume different installations. For example, a domain may
  suffice at registration while a first call requires a composite.
  A body decision alone cannot establish that the definition is installed.

| Selected check | Valid | Invalid | Scope |
| --- | ---: | ---: | --- |
| Routine call | 41 | 20 | First use under the indicated inputs |
| Data trigger | 38 | 28 | A specified firing and relation |
| Event trigger | 4 | 2 | A specified DDL event |
| Deferred compilation | 0 | 8 | Validation postponed until compilation |
| [Named arguments](../../../plpgsql-argument-invocation.md) | 19 | 0 | Every input satisfying the stated type and arithmetic conditions |
| [Standalone composite result](../../../plpgsql-row-invocation.md) | 5 | 13 | One displayed descriptor and argument list per definition |
| [Additional trigger schema](../../../plpgsql-trigger-context.md) | 1 | 0 | Compatible NEW fields after installation |
| Composite diagnostics target | 0 | 1 | GET DIAGNOSTICS requires a scalar target |
| Installed extension | 0 | 1 | The first CREATE EXTENSION encounters a duplicate |

The [stock installation check](../../../../SQLean/PLpgSQL/StandaloneInvocation.lean)
reparses the definition, binds its header and requires acceptance by the
validator before using the existing first-use rules. PostgreSQL reached
all 133 of those calls or firings on both spellings. Of these, 83 succeeded
and 50 raised the predicted SQLSTATE. The 66 data-trigger firings include
65 row-level firings and one statement-level TRUNCATE firing.

Eight other definitions, including a trigger, fail in the validator. Postponing validation permits storage and reproduces the same
failure in the compiler before any statement executes.

The other 40 could not be installed in the initial database. For instance,
a named composite can make a definition legal but still cause a read of
that name to fail with `42809`. A table of the same name can behave
differently. The [row tests](plpgsql-row-invocation.json) exercise those
differences. The [argument tests](plpgsql-argument-invocation.json) include
632 successful native calls and 44 failures outside the admitted inputs,
across both spellings and three additional variants. The [trigger tests](plpgsql-trigger-context.json)
cover 56 of the 66 stock data-trigger firings plus the separate schema
and descriptor case. These tests overlap the paired replay.

The extension case assumes a writable transaction outside parallel mode.
The same function in a read-only transaction fails with `25006` before
it can report the duplicate extension (`42710`).

## Reading a result

Consider the following routine, checked in the [signature test](../../../../scripts/check_plpgsql_signature_actions_cli.py).

```sql
CREATE FUNCTION target_count(v metric) RETURNS void LANGUAGE plpgsql AS
  'BEGIN GET DIAGNOSTICS v = ROW_COUNT; RETURN; END';
```

An empty table list does not specify what `metric` means. Under
`plpgsqlSignatureAction`, it is a domain over integer. PostgreSQL accepts
that definition and the call `SELECT target_count(11)`. The separate
`composite-target` check gives `metric` one integer field. The compiler
now rejects the record as a scalar destination with `42601`. Supplying
`bodyContext.facts.environment` as the schema reproduces that error.
Without either type, the fresh server rejects CREATE with `42704`.
The checker excludes stock names such as `oid` from this rule. PostgreSQL
finds the stock scalar before a same-named composite in public.

## Remaining limits

The [48 initial-database deferrals](initial-deferred.tsv) include 41 named
definitions and seven DO blocks. Of these, 40 named definitions are
among the new decisions. The initial environment lacks a required type
or schema. A different invocation environment can yield a different
outcome. This sample does not establish static validity for arbitrary
catalogs, dynamic SQL text or all PostgreSQL programs.

The fallback requires the standalone default checker options and exactly
the empty table list. Six comparisons per new input preserved the previous
answer for the initial database, an empty raw variable list, a declared
namespace, explicit parameter types, explicit depth and syntax-only mode.
Supplying a firing site, a type binding or invocation values continues to
use the matching explicit checker.

## Reproduction

With the pinned PostgreSQL 16.15 tools in `PG_BIN`, run from the repository root.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$PG_BIN" \
  --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_body_context_cli.py --local-bin "$PG_BIN" \
  --plpgsql-report .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_delayed_compilation_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_argument_invocation_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_row_invocation_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_trigger_context_cli.py --local-bin "$PG_BIN"
```

The [verification record](verification.json) includes executable and
test-source hashes, comparison counts and the Lean trust inventory digest.
