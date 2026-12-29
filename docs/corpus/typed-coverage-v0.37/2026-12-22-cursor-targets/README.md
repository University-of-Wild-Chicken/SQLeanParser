# PostgreSQL 16.15 cursor and relation targets

All **37,385 accepted upstream SQL statements** have typed ASTs. The
[grammar replay](#grammar-and-generated-inputs) accounts for 3,284
productions and 20,985 reachable adjacent pairs. These measurements
leave longer combinations open. Two [PL/pgSQL updates with parenthesized targets](../../../postgresql-16-typed-coverage.md#positioned-writes-with-returning)
run on PostgreSQL 16.15 and still fail in SQLean.

## Static judgments by catalog

With only an empty table list supplied, the checker decides **25,048
of 37,385 statements (67.0%)**. A decision can establish validity or
rule out success under the stated assumptions. A deferral means the
checker lacks a rule or needs more information. Each statement starts
from the same catalog within a replay.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-positioned-writes/supplied-statements.json) | 6,240 | 17,744 | 13,401 |
| [Empty table list, current parser](supplied-statements.json) | 6,262 | 18,786 | 12,337 |

The [statement comparison](supplied-statements.json) records 1,064 new
decisions. The other 36,321 statements retain their verdicts, diagnostic
codes, output columns and collations.

| Newly decided statements | Valid | Invalid |
| --- | ---: | ---: |
| [ALTER on other relation kinds](../../../closed-alter.md#other-relation-targets) | 22 | 200 |
| [VACUUM, ANALYZE, REINDEX and CLUSTER](../../../maintenance-contract.md#missing-required-relations) | 0 | 402 |
| [Rewrite rules and row policies](../../../rule-policy-targets.md) | 0 | 263 |
| [COPY targets and query sources](../../../copy-prerequisites.md) | 0 | 177 |

The table list must account for all potential matches, including
temporary relations. For [ALTER](../../../../scripts/check_closed_relation_alter_cli.py),
the 22 positive judgments are unqualified `IF EXISTS` skips. PostgreSQL
reported 193 missing relations and seven missing schemas for the other
commands. Three [rule or policy lookups](../../../../scripts/check_rule_policy_targets_cli.py)
on `pg_description` stay open because a temporary table can shadow it.

A missing target rules out success without determining which error
PostgreSQL will raise first. For example, eight of the 402
[maintenance failures](../../../../scripts/check_closed_maintenance_cli.py)
reported a missing tablespace, conflicting options or an invalid buffer
size. Eighteen policy commands reported a missing role.

The [COPY comparison](../../../../scripts/check_copy_targets_cli.py)
covers 160 relation transfers, nine SELECT queries and eight mutations.
The typed checks use the original file or protocol endpoint and the
rendered statement. For the native comparison, 152 upstream commands
already used the client protocol. The test replaced file endpoints in
25 upstream commands and one generated command with client streams.
These tests check relation lookup without opening server files.

## Remaining static checks

The five most frequent diagnostics account for 5,663 of 12,337 deferrals.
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
The [additional cursor tests](../../../../scripts/check_plpgsql_cursor_targets_cli.py)
cover 64 examples outside that population. All previously lacked typed
parses. Of these, 56 now have valid body judgments, seven have typed
rejections matching SQLSTATE `42601` and one cursor over a different
table stays open. PostgreSQL reports `24000` on that last example.

The [positioned write rules](../../../plpgsql-positioned-returning.md#target-scope-and-destination-placement)
preserve the scope of `ONLY` and `*` and render the destination after
`RETURNING`. Six further tests put the only row in a child table.
The default and `*` forms update or delete that row. With `ONLY` the row
remains unchanged, `FOUND` is false and the destination is null.
These execution checks go beyond what the body judgment guarantees.

## Assignment syntax

The [60 assignment examples](assignment-probe.json) isolate a difference
between SQL and PL/pgSQL. Each context combines four targets (`t`,
`ONLY t`, `ONLY (public.t)` and `public.t *`) with three assignments
(`i = 1`, `(i) = ROW(1)` and `(i) = (SELECT 1)`). Every update returns `i`.
PostgreSQL 16.15 changed the value from 2 to 1 in all 60 tests. The
41 rendered statements had the same result. Both assurance modes
reproduced all 19 parse failures.

| Context | Typed ASTs | Parse failures |
| --- | ---: | ---: |
| Standalone UPDATE with `WHERE i = 2` | 12 | 0 |
| Standalone UPDATE with `WHERE CURRENT OF c` | 12 | 0 |
| SQL function with `WHERE i = 2` | 12 | 0 |
| PL/pgSQL block with `WHERE i = 2` | 1 | 11 |
| PL/pgSQL block with `WHERE CURRENT OF c` | 4 | 8 |

In PL/pgSQL, 16 failed examples use a parenthesized assignment target.
The other three combine `WHERE i = 2` and a modified table target.
This comparison deliberately concentrates on a known gap. Its success
rate cannot estimate coverage of arbitrary PostgreSQL syntax.

To reproduce each case, use the file's `setup` once and start a separate
transaction per row. For the `positioned` context, issue `positionedSetup`
in that transaction. Run the recorded SQL, calling `SELECT f()` after
each function definition. Check `TABLE t` for the single value 1 and
roll back. Repeat for each available canonical form. Pass the recorded
`schema` to `sqlean --postgres-typed --schema` for the parser comparison.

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

The [generated-input replay](input-comparison.json) records 663 valid,
3,497 invalid and 2,044 deferred judgments among 6,204 nonempty scripts
with an empty table list. The 58 new decisions include 13 ALTER commands,
14 maintenance commands, 16 rules and policies and 15 COPY commands.
Of these, 11 are guarded skips and 47 are rejections. The 462 type names
retain 103 valid, ten invalid and 349 deferred judgments. Supplying an
empty raw-mode variable list leaves these results unchanged.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-positioned-writes/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `4926c79943fa4a140be678d1790f82589b0513c24610fb95b7ac58fced7d2e36`. The warning-as-error build completed all 2,597 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 56,250 and 56,261 theorems each. The verifier matched 1,303 inputs and 1,298 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [ALTER](../../../../SQLean/ClosedAlter/Spec.lean), [rule and policy](../../../../SQLean/RulePolicyTarget/Spec.lean) and [PL/pgSQL](../../../../SQLean/PLpgSQL/Spec.lean) specifications. [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

Of 639 local integration checks, 635 passed on the first run. Four older checks expected deferrals for missing targets. The [stock action](../../../../scripts/check_initial_stock_actions_cli.py) and [access](../../../../scripts/check_initial_access_cli.py) cases now cover four policy commands, including two where a missing role is reported first. The [transfer](../../../../scripts/check_initial_transfer_cli.py) and [grammar context](../../../../scripts/check_initial_grammar_contexts_cli.py) checks cover two COPY queries and one CLUSTER command. Each preserves the original PostgreSQL comparisons and checks that adding the table leaves other requirements open. All four passed on the same parser binary. The five new checks also reproduced the preceding parser's results against PostgreSQL 16.15. The cursor check passed again with six additional child-table cases on the same binary.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 1,064 changes matched the four independently enumerated input sets. The native COPY comparisons used client streams for the 25 upstream and one generated file transfers described above. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,276 ignored Lean intermediates, three temporary Lean object files and the preliminary parser executable. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks passed, along with 80 source and rendered comparisons including 12 new relation and cursor cases.
