# PostgreSQL 16.15 table dependencies and routine bodies

The public parser produces typed trees for **37,385 of 37,385**
PostgreSQL-accepted SQL slices from 286 upstream files. The
[grammar replay](#grammar-and-generated-inputs) accounts for all 3,284
productions and 20,985 reachable adjacent pairs. Longer combinations,
arbitrary nesting and token values remain outside this finite check.

With an explicit empty table list, static validity has a decision for
**21,917 of 37,385** statements (58.6%).
The [comparison](supplied-statements.json) identifies 1,937 new decisions
by source and SQL hash. The other 35,448 statements retain their verdict,
diagnostic code, output columns and collations across both replay orders.

## What changed with an empty table list

Every statement starts from the same catalog. The initial database
provides the inventories installed by initdb. With `{"tables":[]}` only
the table list is supplied. Each rule states the completeness and
visibility assumptions it needs.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-signatures/supplied-statements.json) | 6,157 | 13,823 | 17,405 |
| [Empty table list, current parser](supplied-statements.json) | 6,187 | 15,730 | 15,468 |

The new judgments cover four groups of distinct statements.

| Statements | Count | Reason |
| --- | ---: | --- |
| CREATE TABLE | 1,116 | Missing parent in 932 partitions and 184 inherited tables |
| CREATE INDEX | 696 | Missing target in 488 column indexes and 208 other definitions |
| CREATE STATISTICS | 95 | Missing target table |
| SQL routines | 30 | Array and range operations satisfy the declared return contract |

The [parent proof](../../../table-creation-prerequisites.md#required-partition-and-inheritance-parents)
requires that all usable parent tables be listed. It leaves guarded
creation open when the destination might already exist. The
[stored-target proof](../../../stored-targets.md) also requires all
standalone index and statistics targets to be represented. A materialized
view omitted from a table export can violate that assumption.
`CREATE INDEX IF NOT EXISTS` still needs to resolve its target.

The [parent replay](../../../../scripts/check_table_parents_cli.py) and
[stored-target replay](../../../../scripts/check_stored_targets_cli.py)
compare both SQL spellings with PostgreSQL 16.15. Of the 1,907 failures,
1,850 report a missing relation and 57 report a missing schema.
The Lean proofs rule out successful definitions under the stated
assumptions. The order of reported errors can vary with the catalog.

## Remaining static checks

The five most common diagnostics account for 6,171 of the 15,468
remaining deferrals. The comparison records the first reason for each
statement. Satisfying it may reveal other requirements.

| Diagnostic | Previous | Current |
| --- | ---: | ---: |
| `ddl_shape` | 2,558 | 1,442 |
| `function_signature` | 1,291 | 1,291 |
| `table_function_descriptor` | 1,259 | 1,259 |
| `relation_alter.catalog` | 1,125 | 1,125 |
| `cast_type` | 1,054 | 1,054 |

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
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 213 | 85 | 136 |
| 585 direct PL/pgSQL definitions and blocks, empty table list | 216 | 162 | 207 |

The [SQL rules](../../../sql-polymorphic-containers.md) prove 31
declarations at 30 distinct texts, including three set-returning scans.
Together with 21 earlier projection proofs this covers 52 of the 90
polymorphic SQL declarations in this profile. All 90 retain the separate
caller obligations. The [native replay](../../../../scripts/check_sql_polymorphic_containers_cli.py)
compares 163 successful calls and three refused callers on each spelling.

The [PL/pgSQL rules](../../../plpgsql-record-alternatives.md) decide two
more scalar record bodies. In `make_record(n)`, the field count varies
with the integer argument. Returning an anonymous record is valid.
A caller demanding a single integer field succeeds only for selector 1.
The [native replay](../../../../scripts/check_plpgsql_record_alternatives_cli.py)
checks 38 contexts, including cases where the answer depends on the
selector. It also corrects six earlier blanket record rejections in
supplied call contexts. Two now succeed, two stay conditional and two
have proven descriptor mismatches. These are separate from the 585
direct definitions and blocks.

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

The [generated-input replay](input-comparison.json) gives 633 valid,
3,229 invalid and 2,342 deferred judgments on 6,204 nonempty scripts
with an empty table list. The 58 new rejections cover seven table
declarations, 42 indexes and nine statistics statements. The 462 type
names retain 103 valid, ten invalid and 349 deferred judgments. Supplying
an empty raw-mode variable list leaves these results unchanged.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-signatures/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `ed608b2e4d850df7d48bf016cfd44f7f3c9af6c5a353febd098a1e2219157c67`. The warning-as-error build completed all 2,547 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 55,676 and 55,687 theorems each. The verifier matched 1,278 inputs and 1,273 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the new source-binding and parent rules independently of their executable checkers. [Negative tests](../../../../scripts/test_lean_trust.py) exercise the rejected imports. Of 626 local integration checks, 624 passed on the first attempt. Two expected deferrals for index or statistics targets that the compact catalog now rules out. The [catalog checks](../../../../scripts/check_initial_catalog_cli.py) and [input checks](../../../../scripts/check_initial_catalog_inputs_cli.py) now require the closed-table rejection and keep populated-table, system and cross-database controls. Both reruns passed on the same parser binary. The four new checks also reproduced the prior parser's behavior against PostgreSQL 16.15.

For each binary, replaying the SQL in source order and in hash order gave identical statuses, diagnostic codes, output columns and collations. The native checks cover all 1,937 changed statements. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced the three files byte for byte.

The replay preserved all 21,247 cumulative statement records and all 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,001 ignored Lean intermediates plus four files from the temporary static library build. The follow-up scan found none. All four executable hashes matched and 252 typed smoke checks passed after cleanup. Another 44 public checks passed in both source and rendered form, including the new parent, target, array, range and record checks.
