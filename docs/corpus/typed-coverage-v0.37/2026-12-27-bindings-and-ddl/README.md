# PostgreSQL 16.15 function bindings and DDL

The parser decides **34,733 of 37,385** accepted upstream statements
(92.9%) with an explicit empty table list. It resolves 910 of the
[previous parser's](../2026-12-27-calls-casts-and-routines/README.md)
3,562 deferrals. All 3,514 distinct ordinary CREATE TABLE statements
in this replay now have a decision. The checker reports the catalog
conditions required for each new decision.

## Static decisions with an empty table list

The [statement comparison](supplied-statements.json) checks each
distinct SQL input independently with `--postgres-typed` and
`{"tables":[]}`. Earlier declarations in the same source file have
no effect. A caller can inspect the reported bindings and other
conditions to see whether the judgment applies to their database.

| Result | Previous parser `2ca1b158` | Current parser `a46423e1` | Change |
| --- | ---: | ---: | ---: |
| Valid | 13,641 | 14,159 | +518 |
| Invalid | 20,182 | 20,574 | +392 |
| Deferred | 3,562 | 2,652 | −910 |
| Decided | 33,823 | 34,733 | +910 |

All 910 changed statements were previously deferred. The other 36,475
kept their status, first diagnostic code, output columns and collations.
The [remaining inputs by node and diagnostic](remaining-by-node.tsv)
include 614 SELECTs, of which 173 need function signatures, 81 need
type catalog entries and 34 need table function descriptors. Other
large groups include 83 renames, 82 ownership changes and 79
materialization checks for `CreateTableAsStmt`.

## Newly decided statements

The first column identifies each group by its previous diagnostic.
The valid and invalid columns count newly resolved statements only.

| Group | Previously deferred | Valid | Invalid | Still deferred |
| --- | ---: | ---: | ---: | ---: |
| [SELECT, function_signature](call-resolution.json) | 343 | 155 | 15 | 173 |
| [SELECT, table_function_descriptor](range-actions.json) | 222 | 177 | 11 | 34 |
| [CREATE TABLE, ddl_shape](table-declaration-actions.json) | 274 | 41 | 233 | 0 |
| [CREATE TABLE, environment_type](table-declaration-actions.json) | 61 | 56 | 5 | 0 |
| [Extension commands, extension.catalog](package-file-actions.json) | 101 | 46 | 55 | 0 |
| [ALTER SYSTEM, alter_system.catalog](package-file-actions.json) | 33 | 23 | 10 | 0 |
| [CREATE FUNCTION, language_routine.catalog](external-actions.json) | 86 | 20 | 63 | 3 |
| Total | 1,120 | 518 | 392 | 210 |

- [Scalar calls](../../../call-resolution.md) identify the chosen
  overloads at 249 sites, including polymorphic arguments, defaulted
  parameters and variadic inputs.
- [Table functions](../../../range-actions.md) check arguments and
  result columns under supplied declarations. PostgreSQL rejects all
  188 new queries with `42883` before the required routines are installed.
- [Table declarations](../../../table-declaration-actions.md) include
  74 registrations under supplied domain assumptions and 100 refusals
  for missing LIKE sources. Supplying the missing views makes 94 of
  those statements succeed. Across all ordinary `CreateStmt` inputs,
  1,970 are valid and 1,544 invalid. CREATE TABLE AS and CREATE FOREIGN
  TABLE have separate PostgreSQL node types.
- [Extension and configuration changes](../../../package-file-actions.md)
  distinguish available packages from installed versions and describe
  ordered edits to `postgresql.auto.conf`. Execution of the indicated
  stock extension scripts remains an external condition.
- [External routine checks](../../../external-actions.md) cover
  registration, including shell return types and missing languages.
  The tests do not call the registered functions or verify their ABI.

A separate set of 288 storage option controls checks numeric tokens and
quoted strings. PostgreSQL accepts `-0` as a false Boolean option and
rejects the quoted string `'-0'`. The new checker decides 254 controls
(126 valid and 128 invalid) and leaves 34 open. These controls are
excluded from the upstream counts.

## Other catalog assumptions and routine bodies

With a fresh PostgreSQL catalog, the same 37,385 statements yield 9,570
valid and 27,815 invalid results. Of the 910 changed inputs, 104 succeed
and 806 fail there. The most frequent errors are missing routines
(`42883`, 365), missing objects (`42704`, 249) and missing relations
(`42P01`, 106).

The body checks count definition occurrences, including repeats. All
four sets of body judgments are unchanged. Registration and execution
have separate requirements.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| SQL, explicit empty table list | 288 | 115 | 31 |
| SQL, fresh catalog | 163 | 181 | 90 |
| PL/pgSQL, explicit empty table list | 219 | 162 | 204 |
| PL/pgSQL, fresh catalog | 311 | 226 | 48 |

## Generated grammar probes

The [production pair replay](production-pairs.json) covers 18,429
generated inputs across six modes. With empty table and raw variable
lists, the 6,204 accepted nonempty scripts produce 1,001 valid, 3,722
invalid and 1,481 deferred results. A [second comparison](generated-scripts.json)
replays both parsers. All canonical spellings agree. The 99 new
decisions cover 69 table declarations, 24 extension commands and six
ALTER SYSTEM commands. The other 6,105 static results agree.

Generated witnesses exercise 3,283 source-reachable productions, with
3,200 covered by accepted typed examples. Upstream SQL and targeted
controls raise that figure to 3,273. Ten exclusions remain tracked
separately. These counts measure individual productions and leave
combinations of constructs and embedded languages to separate checks.

## Verification

The comparison uses PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. It covers 37,807 distinct
inputs across 286 files. All 37,385 accepted statements have typed trees
and canonical SQL accepted by PostgreSQL. The native raw trees match
for 34,147 inputs. Of the 422 rejected statements, 393 failed the
grammar and 29 had typed rejections.

The [local verification record](verification.json) identifies the
executable hashes, Lean inputs, fixtures and reports. An independent
replay of the two executables reproduced the statement comparison
byte for byte.

The warning-as-error Lean build, both Lean test suites, compiled trust
audit, 1,577 Python tests, 89 fixture and review checks and 59 focused
integration checks passed locally. To replay the comparison, use the
previous parser as `$BASELINE` and the [vendored PostgreSQL report](../../../../scripts/check_vendored_postgresql_cli.py)
as `$VENDORED_REPORT`.

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

After removing the Lean intermediates, all four executable hashes
matched. The retained parser passed 252 smoke checks and 944 paired
source and canonical checks. Those pairs cover the 910 newly decided
statements and the 34 deferred table function queries.
