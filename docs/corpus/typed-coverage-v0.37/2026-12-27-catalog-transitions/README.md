# PostgreSQL 16.15 catalog transitions

With an explicit empty table list, the checker now decides **35,326 of
37,385** accepted upstream statements (94.5%). It resolves 593 of
the [previous parser's](../2026-12-27-bindings-and-ddl/README.md)
2,652 deferrals. Each new judgment describes its catalog assumptions.

## Static decisions with an empty table list

The [statement replay](supplied-statements.json) uses
`--postgres-typed` and `{"tables":[]}`. Each statement starts with
the same input. A declaration earlier in the source file has no
effect. The empty table list leaves other catalogs unspecified.
For example, an ALTER DOMAIN check can assume the named domain already
exists over integer. The report identifies that domain, its array
type and the before and after rows.

| Result | Previous parser `a46423e1` | Current parser `dca5e8a0` | Change |
| --- | ---: | ---: | ---: |
| Valid | 14,159 | 14,649 | +490 |
| Invalid | 20,574 | 20,677 | +103 |
| Deferred | 2,652 | 2,059 | −593 |
| Decided | 34,733 | 35,326 | +593 |

Every changed statement was previously deferred. The other 36,792 kept
their status, first diagnostic code, output columns and collations.
The [remaining cases](remaining-by-node.tsv) include 614 SELECTs,
146 other definitions (`DefineStmt`), 141 DROP statements and 94
EXPLAIN statements. Of the SELECTs, 173 need function signatures and
81 need type catalog entries.

## Newly decided statements

| Group | Valid | Invalid | Native comparison |
| --- | ---: | ---: | --- |
| [Renames](object-transitions.json) | 76 | 7 | Object and member identities |
| [Owner changes](object-transitions.json) | 72 | 10 | Object addresses and role bindings |
| [Roles](role-transitions.json) | 151 | 2 | Role entries, membership, attributes and stored defaults |
| [Domain creation](domain-transitions.json) | 73 | 36 | Base, modifier, collation, default and implicit array |
| [Domain alteration](domain-transitions.json) | 20 | 13 | Nullability, constraints and validation flags |
| [Materialization](materialization-transitions.json) | 69 | 22 | Query planning and relation descriptors |
| [Foreign wrappers](wrapper-transitions.json) | 29 | 13 | Function identities, ownership and ordered options |
| Total | 490 | 103 | 593 statements |

- [Renames and transfers](../../../object-transitions.md) preserve
  addresses. Each of the 165 statements fails in the initial database.
  Removing or installing a statistics object can change the result.
- [Role transitions](../../../role-transitions.md) record additional
  principals and changes to the catalog. Twenty-six registration
  cases omit credential state. The replay identifies those SQL inputs
  by hash. It makes no claim about later authentication.
- [Domain transitions](../../../domain-transitions.md) use separate
  CREATE and ALTER environments. The ALTER check certifies an earlier
  creation with no dependent values. Extra native trials exercise
  invalid values, deferred validation and a composite base type.
- [Query destinations](../../../materialization-transitions.md) cover
  79 table and materialized view definitions plus 12 EXPLAIN cases.
  All 69 successful registrations matched PostgreSQL metadata. A
  logical decoding query used planning and WITH NO DATA to avoid
  reading a replication slot. Row counts were compared in 39 cases.
  Other diagnostics still leave 32 `CreateTableAsStmt` inputs open.
- [Foreign wrappers](../../../wrapper-transitions.md) resolve the
  handler and validator before applying option edits. The tests use
  local wrapper catalogs without opening a remote connection.

## Other catalogs and embedded bodies

With the full initial PostgreSQL catalog, the same 37,385 inputs still
yield 9,570 valid and 27,815 invalid judgments. Among the 593 changed
cases, 197 succeed and 396 fail there. The most frequent failures are
missing objects (`42704`, 324), missing routines (`42883`, 33) and
missing schemas (`3F000`, 16).

Body judgments count definition occurrences, including repeats. These
results stayed unchanged across both parsers.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| SQL, explicit empty table list | 288 | 115 | 31 |
| SQL, fresh catalog | 163 | 181 | 90 |
| PL/pgSQL, explicit empty table list | 219 | 162 | 204 |
| PL/pgSQL, fresh catalog | 311 | 226 | 48 |

## Generated grammar probes

The [production pair replay](production-pairs.json) has 18,429 generated
inputs across six modes. With explicit empty table and raw variable
lists, the 6,204 accepted nonempty scripts now have **5,298 decisions**
(85.4%). Of these scripts, 1,528 are valid, 3,770 invalid and 906
deferred. The [comparison of both executables](generated-scripts.json)
found 575 new decisions covering 420 role commands, 71 renames and
owner changes, 57 domain commands, 16 query destinations and 11 foreign
wrapper commands. All canonical SQL was unchanged, and 5,629 scripts
kept the same static reports.

Generated witnesses exercise 3,283 source-reachable productions.
Accepted typed examples cover 3,200. Including upstream examples and
targeted controls raises this to 3,273, with ten tracked exclusions.
Individual production counts leave combinations of syntax and embedded
language bodies to separate checks.

## Verification

The [local verification record](verification.json) includes the prior
and current executable hashes, Lean input inventory digest, test files,
reports and reruns. PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256` supplied 37,807 distinct
inputs from 286 files. All 37,385 accepted statements have typed trees
and canonical SQL that PostgreSQL accepts. Native raw trees match in
34,147 cases. Among the 422 rejected inputs, 393 failed in the grammar
and 29 had typed rejections.

The warning-as-error build, both Lean suites, compiled trust audit,
1,577 Python tests, 89 fixture and review checks and 93 focused
integration checks passed locally. An independent replay of both
executables reproduced the upstream comparison byte for byte.

To reproduce the statement comparison, use the previous executable as
`$BASELINE` and the [vendored PostgreSQL replay](../../../../scripts/check_vendored_postgresql_cli.py)
report as `$VENDORED_REPORT`.

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

After cleanup the four executable hashes matched. The retained parser
passed 252 smoke checks and 593 paired checks of the changed source and
canonical statements. A separate scan found zero Lean intermediates.
