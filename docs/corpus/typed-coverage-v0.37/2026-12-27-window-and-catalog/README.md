# PostgreSQL 16.15 window queries, catalogs and local types

The local parser `5cc57dde` decides **36,690 of 37,385** accepted upstream
statements (98.1%) with `--postgres-typed` and `{"tables":[]}`.
It resolves 288 of the [previous checkpoint's](../2026-12-27-query-and-maintenance/README.md)
983 deferred statements. The other 37,097 retained their status, first
diagnostic, output columns and collations.

| Upstream statements | Previous parser `6563ebb8` | Current parser `5cc57dde` | Change |
| --- | ---: | ---: | ---: |
| Valid | 15,555 | 15,662 | +107 |
| Invalid | 20,847 | 21,028 | +181 |
| Deferred | 983 | 695 | −288 |
| Decided | 36,402 | 36,690 | +288 |

The [statement comparison](supplied-statements.json) checks each text
independently. A decision can rely on additional catalog, privilege or
session assumptions. For example, the composite variable in a DO block
can compile and then fail an assignment when its type is installed.
In a fresh database, compilation can fail first because the type is absent.

The [695 remaining statements](remaining-by-node.tsv) include 245 SELECTs,
64 operator, aggregate and type definitions, and 39 views. All 89 previously
deferred EXPLAIN statements now have a result under the stated conditions.
The fresh database comparison, which omits the schema argument, still
reports 9,570 valid and 27,815 invalid. It has 41 successes and 247
failures on the same 288 changed inputs.

## What changed

The upstream columns count statements. The generated column counts a
separate population. Each evidence file includes the SQL, canonical
spelling, static result and native observation in the relevant environment.

| Rule | Upstream valid | Upstream invalid | Generated | Evidence |
| --- | ---: | ---: | ---: | --- |
| [Window inputs and EXPLAIN](../../../window-sources.md) | 4 | 93 | 0 | [89 EXPLAIN and eight SELECT inputs](window-sources.json) |
| [Type operations](../../../type-transitions.md) | 44 | 23 | 34 | [Composite, base and range types](type-transitions.json) |
| [Cast and transform registration](../../../conversion-transitions.md) | 43 | 5 | 59 | [Catalog changes and lookup failures](conversion-transitions.json) |
| [Foreign server lookup](../../../foreign-server-lookup.md) | 0 | 29 | 7 | [15 creations and 14 imports](foreign-server-lookup.json) |
| [Transactions](../../../transaction-lookup.md) | 1 | 22 | 6 | [Prepared transactions and constraint timing](transaction-lookup.json) |
| [Handler registration](../../../handler-registration.md) | 11 | 5 | 14 | [Access methods, conversions and languages](handler-registration.json) |
| [PL/pgSQL local types](../../../inline-types.md) | 4 | 4 | 0 | [Compilation and entry](inline-types.json) |

The [generated comparison](generated-scripts.json) checks 6,204 nonempty
native-accepted scripts with empty table and raw variable lists. It
resolves 75 as valid and 45 as invalid. The new totals are 1,712 valid,
3,912 invalid and 580 deferred. Three further accepted scripts are empty.
The full [production-pair replay](production-pairs.json) includes 18,429
probes across six modes.

## Embedded languages

These counts are by occurrence and overlap the statement results.
The eight PL/pgSQL changes cover XPath, hstore, composite variables and
two domain types. All eight compile in the displayed environments.
Two fail strict assignment with `42804` and two violate a domain check
with `23514`. The other four succeed. The SQL counts did not change.
Two additional psql templates are outside the 585 direct programs.

| Context and population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Explicit empty table list, 434 SQL bodies | 290 | 116 | 28 |
| Fresh database, 434 SQL bodies | 163 | 181 | 90 |
| Explicit empty table list, 585 PL/pgSQL programs | 232 | 168 | 185 |
| Fresh database, 585 PL/pgSQL programs | 311 | 226 | 48 |

## Scope and reproducibility

The pinned PostgreSQL source revision is
`f0595c3d839debdb140903621c1b44a4f4d86256`. Of 37,807 distinct upstream
inputs, all 37,385 accepted by PostgreSQL produced typed trees. There
were zero canonical differences in the comparable native trees.
Native-accepted generated witnesses exercise 3,200 of 3,283
source-reachable productions. Upstream examples and controls raise
this to 3,273. These counts measure observed coverage and leave
equivalence on arbitrary SQL and other catalogs open.

The [verification record](verification.json) identifies the local
executables, Lean inputs, integration scripts and evidence files. The
source state includes local changes on the listed base commit. Two full
comparisons against the preceding binary agreed byte for byte. To
repeat the comparison, set `BASELINE` to the preceding executable
and `VENDORED_REPORT` to the [vendored statement report](../../../../scripts/check_vendored_postgresql_cli.py).

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

The seven comparison scripts accept `--binary`, `--local-bin` and
`--report-json`. Use `--baseline` with the preceding executable to
check the old reports and repeat the native observations.

Both Lean suites, the trust audit, 1,577 Python tests, 89 fixture checks
and 95 integration suites passed locally. The verification record retains
earlier attempts for 15 suites. Cleanup removed 16,036 Lean intermediates.
A second scan found none. The four executable hashes matched, 252 smoke
checks passed and all 288 changed statements reproduced their results
on both spellings after cleanup.
