# PostgreSQL 16.15 positioned writes and missing targets

The public parser builds typed trees for **37,385 of 37,385** accepted
SQL statements in the pinned upstream corpus. The [grammar replay](#grammar-and-generated-inputs)
accounts for all 3,284 productions and 20,985 reachable adjacent pairs.
The [cursor replay](../../../plpgsql-positioned-returning.md) checks
longer combinations outside those measurements. Four
[examples with ONLY or earlier INTO](../../../postgresql-16-typed-coverage.md#positioned-writes-with-returning)
run on PostgreSQL 16.15 and still lack a typed parse.

With an explicit empty table list, the checker decides **23,984 of 37,385**
statements (64.2%). The [comparison](supplied-statements.json) records
865 new decisions and 36,520 unchanged results. It checks verdicts,
diagnostics, output columns and collations in two input orders.

## What the catalog supplies

Every statement starts from the same environment within each replay.
The initial database contains the objects installed by initdb. The
second environment supplies only `{"tables":[]}`. The rules specify
which names this table inventory must cover.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-alter-targets/supplied-statements.json) | 6,213 | 16,906 | 14,266 |
| [Empty table list, current parser](supplied-statements.json) | 6,240 | 17,744 | 13,401 |

| Newly decided statements | Valid | Invalid |
| --- | ---: | ---: |
| DROP with missing relations or parents | 11 | 449 |
| CREATE TRIGGER with missing targets | 0 | 389 |
| SQL routines under the stated argument profiles | 16 | 0 |

The [DROP rule](../../../closed-drop.md) handles missing roots and
missing parents of attached objects. In the [native comparison](../../../../scripts/check_closed_drop_cli.py),
PostgreSQL reported 296 missing relations, 126 missing objects and 27
missing schemas. Eleven unqualified IF EXISTS commands skipped every
target. Nine qualified guarded commands and three protected names still
need information about privileges or name resolution.

Of 399 trigger declarations, the [target check](../../../../scripts/check_trigger_targets_cli.py)
settles 389. PostgreSQL reported 376 missing relations and 13 missing
schemas. Nine earlier structural rejections stay unchanged. A temporary
table can shadow `pg_description`, so that lookup remains open.

## Remaining static checks

The five most frequent diagnostics account for 5,663 of 13,401 deferrals.
Resolving one dependency can expose another.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `ddl_shape` | 1,335 | 1,335 |
| `function_signature` | 1,291 | 1,291 |
| `table_function_descriptor` | 1,259 | 1,259 |
| `cast_type` | 1,054 | 1,054 |
| `role.catalog` | 724 | 724 |

## SQL and PL/pgSQL bodies

The [SQL syntax replay](../../../../scripts/check_sql_source_bodies.py)
yields 431 typed bodies and three declaration trees. With body checking
enabled, PostgreSQL rejects two malformed SQL strings with `42601`
and one two-string definition with `42P13`. The [PL/pgSQL replay](../../../../scripts/check_plpgsql_source_bodies.py)
yields 583 ordinary typed bodies and two typed compiler rejections.

The [body comparison](supplied-bodies.json) counts occurrences. The
same source can contribute both a statement and a body. Registration,
body validity and invocation have separate judgments.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 direct PL/pgSQL definitions and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 251 | 85 | 98 |
| 585 direct PL/pgSQL definitions and blocks, empty table list | 219 | 162 | 204 |

The [SQL rules](../../../sql-polymorphic-frames.md) add 16 declarations
covering arrays, conversion to text and caller-supplied record types.
All 90 polymorphic declarations have body judgments under their reported
profiles. Each retains a separate obligation at the call site. The
[native checks](../../../../scripts/check_sql_polymorphic_frames_cli.py)
compare 142 successful calls and 11 expected errors per spelling.

The 585 direct PL/pgSQL judgments are unchanged. The
[positioned write checks](../../../../scripts/check_plpgsql_positioned_returning_cli.py)
add 52 examples that previously lacked typed parses. Of these, 32 have
valid body judgments, 18 are invalid and two remain open. PostgreSQL
raises `24000` in one of the valid cases because no FETCH positioned
the cursor. A mismatched cursor origin and a wildcard over two relations
stay open. Seven more controls distinguish an unused cursor declaration,
a conflicting OPEN, a cursor loop and a locking clause without a table.
A body judgment leaves registration and runtime state separate.

Of 18 polymorphic PL/pgSQL bodies, 12 have judgments across resolved
calls, two require ordinary arrays and four remain open. See the
[PL/pgSQL proof profiles](../../../plpgsql-polymorphic-projection.md).

## Grammar and generated inputs

The [statement family replay](postgresql-typed-families.json) has typed
examples for 124 of 125 families. PostgreSQL always rejects the remaining
family, `CREATE ASSERTION`. The [production replay](typed-production-incidence.json)
accounts for all 3,284 rules. Of these, 3,273 occur in accepted typed
examples, ten lead to native parser errors and one cannot be reached
from source text. That rule requires `WITH_LA` in a position where neither
`TIME` nor `ORDINALITY` can follow.

The [grammar audit](../../../production-pair-boundary.md) covers all
[20,985 reachable positional parent–child pairs](pair-boundary.json).
Of those, 1,361 appear only on rejected inputs in the generated suite.
All 37,385 accepted upstream slices give typed parses. Rendering preserves
PostgreSQL acceptance and the top-level node type throughout that set.
PostgreSQL produces identical raw trees for 34,147 of them.
Of the 422 rejected upstream slices, 393 fail at the grammar stage.
The other 29 yield typed trees with matching rejection contracts.

The [remaining 3,238 renderings](rendering-differences.json) fall into
18 groups by the kinds of changes recorded by the
[classifier](../../../../scripts/postgresql_raw_tree_differences.py).
In 1,523 cases the only difference is an explicit ascending sort order.
For example, `SELECT 1 AS x ORDER BY x` renders as
`SELECT 1 AS "x" ORDER BY "x" ASC`. Another 454 differ only in the
representation of a comma list and a CROSS JOIN. Tree differences alone
cannot establish whether the two statements behave identically. General
equivalence for longer grammar paths and arbitrary nesting remains open.

The [generated-input replay](input-comparison.json) records 652 valid,
3,450 invalid and 2,102 deferred judgments among 6,204 nonempty scripts
with an empty table list. The 63 new decisions include 35 trigger
rejections, 16 DROP rejections and 12 guarded skips. The 462 type names
keep 103 valid, ten invalid and 349 deferred judgments. Supplying an
empty raw-mode variable list leaves these results unchanged.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-alter-targets/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `7759cd3b5f48d3950f4071a5541412e44c907d7e4d7ca44895a2a676d653bab5`. The warning-as-error build completed all 2,581 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 56,126 and 56,137 theorems each. The verifier matched 1,295 inputs and 1,290 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks that the [DROP specification](../../../../SQLean/ClosedDrop/Spec.lean) and [PL/pgSQL specification](../../../../SQLean/PLpgSQL/Spec.lean) are independent of their executable checkers. [Negative tests](../../../../scripts/test_lean_trust.py) exercise those restrictions.

An initial build accepted a SCROLL cursor with a row-locking query. PostgreSQL 16.15 rejected it at OPEN. The correction checks lock compatibility when the cursor opens or a cursor loop starts. The [cursor comparisons](../../../../scripts/check_plpgsql_positioned_returning_cli.py) include bound and unbound cursors, qualified names and literal EXECUTE. The counts here use the corrected binary throughout. A separate probe confirmed all four remaining syntax examples on PostgreSQL and reproduced the parser errors through both assurance tiers.

Of 634 local integration checks, 632 passed on the first run with this parser. The [initial catalog check](../../../../scripts/check_initial_catalog_cli.py) expected an unresolved lookup for a missing index. The revised check verifies missing targets, guarded skips and cases with the relation supplied. The [invocation check](../../../../scripts/check_invocation_supplements_cli.py) now checks the indexed-record body and its original caller obligation. Both reruns passed on the same binary. The four new checks also reproduced the preceding parser's behavior against PostgreSQL 16.15.

For each binary, replaying the SQL in source order and in hash order gave identical statuses, diagnostic codes, output columns and collations. The native checks cover all 865 changed statements. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,188 ignored Lean intermediates plus four files from the temporary static library build and four temporary Lean object files. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Another 68 public checks passed in both source and rendered form, including 12 new DROP, trigger, SQL routine and cursor cases.
