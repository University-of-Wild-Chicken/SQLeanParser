# PostgreSQL 16.15 expression and catalog checks

The local parser `ec6a0711` decides **35,738 of 37,385** accepted
upstream statements (95.6%) with an explicit empty table list. It
resolves 412 of the [previous parser's](../2026-12-27-catalog-transitions/README.md)
2,059 deferred statements. Of these 412 decisions, 299 concern SELECT
expressions and 113 concern declarations or edits.

## Static decisions with an empty table list

The [statement replay](supplied-statements.json) uses
`--postgres-typed` and `{"tables":[]}`. Each statement starts independently.
The table inventory leaves other catalogs open. Each new decision
reports the additional assumptions needed to apply it. Installing a
different routine overload or starting with different token mappings
can change the result.

| Result | Previous parser `dca5e8a0` | Current parser `ec6a0711` | Change |
| --- | ---: | ---: | ---: |
| Valid | 14,649 | 15,003 | +354 |
| Invalid | 20,677 | 20,735 | +58 |
| Deferred | 2,059 | 1,647 | −412 |
| Decided | 35,326 | 35,738 | +412 |

Every changed statement was previously deferred. The other 36,973 kept
their status, first diagnostic, output columns and collations. The
[remaining cases](remaining-by-node.tsv) include 315 SELECTs, 141 DROP
statements and 94 EXPLAIN statements. The largest remaining SELECT
groups are scalar operands (62), system catalog snapshots (51) and
function signatures (45).

## Newly decided statements

| Group | Valid | Invalid | Native check |
| --- | ---: | ---: | --- |
| [Calls](call-bindings.json) | 140 | 11 | Argument positions, defaults, polymorphism and output descriptors |
| [Types and casts](type-bindings.json) | 93 | 15 | Type identity, input conversion and output descriptors |
| [Collation lookup](collation-bindings.json) | 40 | 0 | Output collation and type |
| [Collation registration](collation-bindings.json) | 26 | 14 | Host provider facts and catalog changes |
| [Text search creation](search-bindings.json) | 31 | 11 | Handler OIDs, dictionary options and copied mappings |
| [Text search edits](search-bindings.json) | 24 | 7 | Ordered dictionary chains, dependencies and rollback |
| Total | 354 | 58 | 412 paired statements |

The [call](../../../call-bindings.md) and [type](../../../type-bindings.md)
checks use PostgreSQL Parse and Describe, supplemented by catalog and
view metadata. This includes all 23 previously open named or mixed
calls. The [collation checks](../../../collation-bindings.md) use a
private locale environment. [Text search checks](../../../search-bindings.md)
verify both the original and printed SQL in isolated transactions.
Each suite checks both CLI assurance levels.

The [domain default checks](../../../domain-transitions.md#numeric-defaults)
exercise 104 additional examples. An explicit unary plus now survives
the printed SQL and the catalog display. These examples are separate
from the 412 upstream changes.

## Other catalogs and embedded bodies

The full initial database still gives 9,570 valid and 27,815 invalid
judgments over the same 37,385 inputs. Among the 412 changed cases,
72 succeed and 340 fail there. Missing objects (`42704`, 157) and
missing functions (`42883`, 141) account for most of those failures.

The body replays count definition occurrences, including repeats.
Both parsers returned the same results.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| SQL, explicit empty table list | 288 | 115 | 31 |
| SQL, fresh catalog | 163 | 181 | 90 |
| PL/pgSQL, explicit empty table list | 219 | 162 | 204 |
| PL/pgSQL, fresh catalog | 311 | 226 | 48 |

## Generated grammar probes

The [production pair replay](production-pairs.json) covers 18,429
generated inputs in six modes. With empty table and raw variable lists,
the 6,204 accepted nonempty scripts have **5,306 decisions** (85.5%).
The parser reports 1,528 valid, 3,778 invalid and 898 deferred.
The [two-executable comparison](generated-scripts.json) identifies
four missing collation sources and four unknown token types.
The other 6,196 static reports and all canonical SQL stayed unchanged.

Of 3,283 source-reachable grammar productions, accepted typed generated
examples exercise 3,200. Upstream examples and targeted controls raise
that to 3,273. Ten production exclusions are tracked separately. These
counts measure examples reaching productions. They leave combinations
of syntax and full embedded-language validation open.

## Verification

The [verification record](verification.json) identifies the local
executables, Lean input inventory, integration scripts, previous test
attempts and evidence files. PostgreSQL 16.15 at commit
`f0595c3d839debdb140903621c1b44a4f4d86256` supplied 37,807 distinct
inputs from 286 files. The public typed parser covered all 37,385
accepted statements. The comparable canonical raw trees matched in
34,147 cases. Two independent compact replays agreed byte for byte.

To rerun the comparison, provide the previous executable as
`$BASELINE` and the [vendored statement](../../../../scripts/check_vendored_postgresql_cli.py)
report as `$VENDORED_REPORT`.

```sh
python3 scripts/audit_supplied_statements.py \
  --binary .lake/build/bin/sqlean --baseline "$BASELINE" \
  --vendored-report "$VENDORED_REPORT" --report-json .lake/statement-replay.json
```

Both Lean suites, the trust audit, 1,577 Python tests, 89 fixture checks
and 81 focused integration suites passed locally. The verification record
retains earlier failed attempts for comparison. After cleanup a scan found
zero Lean intermediates and all four executable hashes matched. The
retained parser passed 252 smoke checks and all 412 paired comparisons.
