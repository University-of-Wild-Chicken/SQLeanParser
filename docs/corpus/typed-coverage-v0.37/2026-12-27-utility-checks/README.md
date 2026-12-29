# PostgreSQL 16.15 utility statements and procedure calls

The local parser `1139ef8b` decides **36,209 of 37,385** PostgreSQL-accepted
statements (96.9%) when given an explicit empty table list. It resolves
471 of the [preceding parser's](../2026-12-27-expression-and-catalog-checks/README.md)
1,647 deferred statements. Every new judgment states its catalog assumptions.

## Which catalog the checker used

The [statement replay](supplied-statements.json) runs `--postgres-typed`
with `{"tables":[]}` independently on each input. This closes the table
list. It leaves other catalogs open. A statement can therefore depend on
an explicitly reported assumption about a procedure signature, object
identity, extension, publication or provider.

For example, the compact check of `DROP OPERATOR === (boolean, boolean)`
describes the public operator it assumes and shows its removal. The same
statement fails with `42883` in a fresh database. The two answers apply
to different catalogs. An application that needs a judgment for its own
database should supply the corresponding inventory.

| Result | Previous parser `ec6a0711` | Current parser `1139ef8b` | Change |
| --- | ---: | ---: | ---: |
| Valid | 15,003 | 15,393 | +390 |
| Invalid | 20,735 | 20,816 | +81 |
| Deferred | 1,647 | 1,176 | −471 |
| Decided | 35,738 | 36,209 | +471 |

The other 36,914 statements kept their status, first diagnostic, output
columns and collations. The [remaining cases](remaining-by-node.tsv)
include 315 SELECTs, 94 EXPLAIN statements and 64 definitions classified
as `DefineStmt`. The largest remaining SELECT groups concern scalar
operands (62), system catalog snapshots (51) and function signatures (45).

## Checks against PostgreSQL

The following reports compare the original and canonical spellings with
native PostgreSQL 16.15 in disposable clusters. The public CLI checks
both the declarative and executable assurance levels.

| New upstream decisions | Valid | Invalid | Evidence |
| --- | ---: | ---: | --- |
| [Procedure calls and routine removal](../../../procedure-transitions.md) | 85 | 6 | [Signatures, argument slots, two SQL bodies and deletion effects](procedure-transitions.json) |
| [Replication](../../../replication-transitions.md) | 91 | 23 | [Local publications, subscriptions and options](replication-transitions.json) |
| [Object addresses](../../../address-transitions.md) | 89 | 15 | [Descriptions, extension dependencies and test labels](address-transitions.json) |
| [Operator classes and families](../../../family-transitions.md) | 85 | 22 | [Membership, method and dependency checks](family-transitions.json) |
| [Operators and aggregates](../../../operator-transitions.md) | 40 | 15 | [Selectivity functions, signature lookup and removal](operator-transitions.json) |
| Total | 390 | 81 | 471 statements |

For subscription comments PostgreSQL writes to `pg_description`, while
security labels use `pg_shseclabel`. A separate explicit inventory check
verifies the description catalog and stored value. Replication reports
use hashes for SQL text to avoid copying connection strings.

The initial database replay still gives 9,570 valid and 27,815 invalid
judgments over the same 37,385 statements. Of the 471 cases above, 72
succeed and 399 fail there. The largest refusal groups are missing objects
(`42704`, 211) and missing signatures (`42883`, 132).

## Embedded bodies

These counts are per definition occurrence, including repeats. The two
new SQL body decisions are already counted in the 471 upstream statements.
One procedure binds named and positional arguments. PostgreSQL refuses
the other with `0A000` because a SQL routine cannot call a procedure with
output parameters. Neither decision predicts execution of the routine.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| SQL, explicit empty table list | 289 | 116 | 29 |
| SQL, fresh catalog | 163 | 181 | 90 |
| PL/pgSQL, explicit empty table list | 219 | 162 | 204 |
| PL/pgSQL, fresh catalog | 311 | 226 | 48 |

## Generated grammar probes

The [production pairs](production-pairs.json) cover 18,429 generated inputs
in six modes. Of 6,204 accepted nonempty scripts with empty table and raw
variable lists, 1,572 are valid, 3,856 invalid and 776 deferred. The
[two-executable comparison](generated-scripts.json) records 122 new decisions
(44 valid and 78 invalid). The other 6,082 static reports and all canonical
SQL were unchanged. The other five modes retained their prior counts.

The generated typed examples exercise 3,200 of 3,283 source-reachable grammar
productions. Adding upstream examples and targeted controls raises that to
3,273. Ten exclusions are tracked separately. These figures count productions
reached by examples. They leave combinations of syntax, complete static
semantics and embedded-language coverage open.

## Verification

The [verification record](verification.json) identifies the four executables,
Lean source inventory, test scripts and reports. The upstream parser replay
covers 37,807 distinct inputs in 286 files. The public parser built typed
trees for all 37,385 accepted statements, with no canonical differences in
the comparison and 34,147 comparable equal raw trees. Two independent static
replays agreed byte for byte.

To repeat the comparison, provide the preceding executable as `$BASELINE`
and the [vendored statement report](../../../../scripts/check_vendored_postgresql_cli.py)
as `$VENDORED_REPORT`.

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

Both Lean suites, the trust audit, 1,577 Python tests, 89 fixture checks
and 96 focused integration suites passed locally. The verification record
includes the first attempts for three tests. Two expected shared storage
for subscription comments. The other expected the earlier unresolved
operator lookup results. All three now check the corrected outcomes and
passed on rerun.

Cleanup removed 15,904 ignored Lean intermediates. A second scan found
zero. All four executable hashes matched after cleanup. The retained
parser passed 252 smoke checks and all 471 changed statements in both
original and canonical SQL.
