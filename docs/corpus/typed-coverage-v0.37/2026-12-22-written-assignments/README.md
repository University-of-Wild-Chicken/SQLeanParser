# PostgreSQL 16.15 grouped assignments and object lookups

The parser produces typed ASTs for all **37,385 PostgreSQL-accepted
statements** in the upstream replay. It also handles 29 more PL/pgSQL
blocks in the [assignment and destination tests](#assignment-syntax).
These results cover fixed inputs. Seven separate
[PERFORM examples](#perform-with-set-operations) still fail typed parsing.

## Static judgments by catalog

With an explicit empty table list, the checker decides **25,587 of
37,385 statements (68.4%)**. A decision establishes validity or rules
out success under the reported assumptions. Each statement starts from
the same environment within a replay. No table created by a different
statement is carried forward.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-cursor-targets/supplied-statements.json) | 6,262 | 18,786 | 12,337 |
| [Empty table list, current parser](supplied-statements.json) | 6,270 | 19,317 | 11,798 |

The [statement comparison](supplied-statements.json) finds 539 new
decisions. The other 36,846 statements retain their verdicts, diagnostic
codes, output columns and collations.

| Newly decided commands | Valid | Invalid |
| --- | ---: | ---: |
| [GRANT and REVOKE](../../../privilege-prerequisites.md#missing-named-relations) | 0 | 223 |
| [Materialization, refresh and EXPLAIN](../../../destination-prerequisites.md#required-source-and-refresh-lookups) | 0 | 133 |
| [RENAME, COMMENT and SECURITY LABEL](../../../closed-object-targets.md) | 8 | 175 |

The table list must cover every possible match in the relevant schema
or effective search path, including temporary objects. Under that
assumption a missing relation rules out a command that needs it. Other
errors may occur first. The [privilege comparison](../../../../scripts/check_privilege_targets_cli.py)
covers 173 grants and 50 revocations. PostgreSQL reports 219 missing
relations, three missing schemas and one missing grantor.

The [query destination comparison](../../../../scripts/check_destination_sources_cli.py)
covers 94 table or materialized view creations, 33 refreshes and six
EXPLAIN commands. Even when a destination already exists, PostgreSQL
analyzes the source query before a guarded skip.

The [object target comparison](../../../../scripts/check_closed_object_targets_cli.py)
finds eight successful skips for unqualified guarded renames. The 175
rejections cover 56 other renames, 71 comments and 48 labels. All 48
label commands failed during provider selection on the stock server.
With a test provider loaded, 47 reached the missing relation.

## Remaining static checks

The five most frequent first diagnostics account for 5,663 of the
11,798 deferrals. Resolving one dependency can expose another.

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

The SQL total includes two client expansions. The PL/pgSQL total
counts direct programs only. The two additional psql templates are
tracked separately.

The [body comparison](supplied-bodies.json) counts occurrences. The
same source can contribute both a statement and a body. Registration,
body validity and invocation have separate judgments.

| Body and environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 direct PL/pgSQL definitions and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 251 | 85 | 98 |
| 585 direct PL/pgSQL definitions and blocks, empty table list | 219 | 162 | 204 |

All 434 SQL and 585 direct PL/pgSQL body judgments are unchanged.

## Assignment syntax

The [PostgreSQL comparison](assignment-replay.json) includes 60 updates
and 24 destination-placement examples. All 84 original and canonical
forms execute on PostgreSQL 16.15 and have typed ASTs. The
[previous parser](../2026-12-22-cursor-targets/assignment-probe.json)
missed 19 of the updates and, separately, ten of the destination examples.

| Update context | Previous typed | Current typed | Valid | Registration deferred |
| --- | ---: | ---: | ---: | ---: |
| Standalone | 12 | 12 | 12 | 0 |
| Standalone with CURRENT OF | 12 | 12 | 12 | 0 |
| Quoted SQL function | 12 | 12 | 1 | 11 |
| PL/pgSQL block | 1 | 12 | 12 | 0 |
| PL/pgSQL block with CURRENT OF | 4 | 12 | 12 | 0 |

The update comparison supplies the tables recorded in the report.
The [assignment rules](../../../plpgsql-written-assignments.md) preserve
parenthesized targets and distinguish an explicit row from a SELECT.
Eight previously deferred standalone updates now have valid judgments.
For 11 quoted SQL functions the checker supplies a separate body analysis.
Registration still needs routine catalog facts. In each native transaction,
the test calls the function when applicable and checks that the value
in the table changed from 2 to 1 before rolling back.

The 12 pairs in `destinations` move `INTO STRICT x` within a command.
The new parses include six INSERT, three UPDATE and one DELETE.
The controls include both spellings of two SELECT queries. Every pair
has the same AST and canonical text. The [test](../../../../scripts/check_plpgsql_written_assignments_cli.py)
checks the returned integer using the PL/pgSQL block itself. This set
measures parsing and execution separately from static judgments.

## PERFORM with set operations

PostgreSQL executes this block. SQLean's grammar accepts the DO command,
then its [typed body parser](../../../../SQLean/AdvancedParser.lean)
rejects the direct set operation.

```sql
DO $$ BEGIN PERFORM 1 UNION ALL SELECT 2; END $$;
```

The [13 examples](perform-syntax.json) include the block above and
six pairs comparing a direct operation with the same operation inside
a derived table. The pairs check ROW_COUNT and FOUND in PostgreSQL.
The six direct forms fail typed parsing. The six derived-table controls
parse and execute in both source and canonical form. These deliberately
selected cases cannot estimate the frequency of such gaps in other SQL.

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

The [generated-input replay](input-comparison.json) records 683 valid,
3,575 invalid and 1,946 deferred judgments among 6,204 nonempty scripts
with an empty table list. The 98 new decisions include 47 privilege
commands, four refreshes and 47 rename, comment or label commands.
Twenty are guarded skips. The 462 type names retain 103 valid, ten
invalid and 349 deferred judgments. Supplying an empty raw-mode
variable list leaves these results unchanged.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-cursor-targets/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

Run the assignment test with a PostgreSQL 16.15 binary directory.
The same command accepts `--binary "$PRIOR" --baseline` to check the
previous parser. For each row of the PERFORM report, execute `sql` in
a fresh transaction, then compare the results of `--postgres-grammar`
and `--postgres-typed` on that text.

```sh
python3 scripts/check_plpgsql_written_assignments_cli.py --local-bin "$PG_BIN"
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `36c7e65d05d0d1f4059e5149d294b965360d06885338c434a104b81e3ea44e23`. The warning-as-error build completed all 2,615 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 56,461 and 56,472 theorems each. The verifier matched 1,312 inputs and 1,307 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [object target](../../../../SQLean/ClosedObjectTarget/Spec.lean), [privilege](../../../../SQLean/PrivilegeTarget/Spec.lean) and [PL/pgSQL](../../../../SQLean/PLpgSQL/Spec.lean) specifications. [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

Of 643 local integration checks, 641 passed on the first run. Two older checks expected deferrals on absent relations. The [table comparison](../../../../scripts/check_table_production_pairs_cli.py) now checks four missing refresh targets against PostgreSQL error 42P01. The [object comparison](../../../../scripts/check_object_prerequisites_cli.py) distinguishes eight comments on absent parent relations from unconditional errors. Both checks passed again on the same parser binary, preserving the native comparisons and the successful cases under supplied catalogs. All four new integration checks also reproduced the preceding parser's results against PostgreSQL 16.15.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 539 changes matched the three independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,375 ignored Lean intermediates, 11 temporary Lean object files and the preliminary parser executable. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks passed, along with 92 source and rendered comparisons including 12 new assignment and object target cases.
