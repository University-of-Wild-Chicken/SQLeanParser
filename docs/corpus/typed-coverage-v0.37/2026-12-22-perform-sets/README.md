# PostgreSQL 16.15 compound queries and relation checks

The parser builds typed trees for all **37,385 accepted statements** in
the upstream replay. Outside that corpus, two tests cover different
combinations of PL/pgSQL and SQL. The [set operation test](#compound-queries-in-plpgsql)
adds 15 previously missing parses. The [declaration test](#remaining-typed-syntax-gaps)
finds 16 accepted blocks that still fail typed parsing. These tests
target particular grammar combinations. Their success rates cannot
estimate a percentage of the whole language.

## Static judgments by catalog

With an explicit empty table list, **26,141 of 37,385 statements (69.9%)**
receive a decision. A decision either establishes a valid judgment or
rules out success under the stated assumptions. The checker evaluates
each statement independently. For example, an earlier CREATE cannot
supply the table for a later cursor declaration.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-written-assignments/supplied-statements.json) | 6,270 | 19,317 | 11,798 |
| [Empty table list, current parser](supplied-statements.json) | 6,600 | 19,541 | 11,244 |

The [statement comparison](supplied-statements.json) identifies
554 new decisions. The other 36,831 statements retain their status,
diagnostic code, output columns and collations.

| Newly decided statements | Valid | Invalid |
| --- | ---: | ---: |
| [CREATE TABLE](../../../isolated-table-create.md) | 328 | 0 |
| [DECLARE CURSOR](../../../cursor-dependencies.md) | 0 | 84 |
| [Sequence DDL](../../../cursor-dependencies.md) | 2 | 26 |
| [Publication DDL](../../../replication-prerequisites.md#required-publication-tables) | 0 | 114 |

The [table comparison](../../../../scripts/check_table_shape_obligations_cli.py)
covers 129 permanent, 193 temporary and six unlogged tables. The rule
requires one resolved, writable destination namespace with stock types
and storage defaults. The compact catalog must account for all existing
tables and their key indexes. No other object may interfere with name
allocation. Both assurance modes now give a successor table catalog.

The [cursor and sequence comparison](../../../../scripts/check_cursor_dependencies_cli.py)
uses a complete inventory of the names each lookup can reach. PostgreSQL
reports `42P01` for 84 missing cursor sources, 25 missing sequences and
one absent owner table. Two guarded sequence changes skip the missing
object and preserve the catalog.

The [publication comparison](../../../../scripts/check_publication_targets_cli.py)
covers 30 CREATE and 84 ALTER commands. Without the required tables,
none can succeed. Other failures may occur first. With referenced
schemas and the publications needed by ALTER in place, PostgreSQL
reports `42P01` for all 114 commands.

## Remaining static checks

The five most frequent first diagnostics account for 5,335 of
11,244 deferrals. A signature lookup, for instance, may require a
function catalog before the checker can examine later expressions.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `function_signature` | 1,291 | 1,291 |
| `table_function_descriptor` | 1,259 | 1,259 |
| `cast_type` | 1,054 | 1,054 |
| `ddl_shape` | 1,335 | 1,007 |
| `role.catalog` | 724 | 724 |

The [breakdown by PostgreSQL node and diagnostic](remaining-by-node.tsv)
groups 11,244 deferrals into 96 top-level node types. Of 4,594 SELECT
statements, 3,523 first need a function signature, a table function
descriptor or a cast type. For these 11,244 inputs, the initial database
gives 2,654 positive judgments and 8,590 rejections. The initial database
supplies facts that an empty list of tables alone leaves open.

## Compound queries in PL/pgSQL

The [paired comparison](perform-replay.json) revisits the
[13 PERFORM examples](../2026-12-22-written-assignments/perform-syntax.json)
and adds eight SELECT INTO blocks. Previously seven direct PERFORM blocks
and all eight SELECT INTO blocks failed typed parsing. Six derived-table
controls had typed trees but deferred static checks. All 21 now have
valid judgments, round-trip to the same typed tree and execute in both
spellings on PostgreSQL 16.15.

```sql
DO $$
DECLARE n bigint;
BEGIN
  PERFORM 1 UNION ALL SELECT 2;
  GET DIAGNOSTICS n = ROW_COUNT;
  ASSERT n = 2 AND FOUND;
END $$;
```

The [renderer](../../../plpgsql-perform-sets.md) preserves the first
SELECT of a procedural query so PERFORM can replace it. A scalar subquery
would fail on multiple rows. The [native test](../../../../scripts/check_plpgsql_perform_sets_cli.py)
also checks variable conflicts, SQLSTATEs, procedure calls and named
windows. Ordering a named window by a constant or a PL/pgSQL variable
still produces a deferral in the two tested cases.

A [second test](compound-matrix.py) combines two operators chosen from
UNION, INTERSECT and EXCEPT with and without ALL. It varies grouping,
three ordering and pagination forms, and PERFORM versus SELECT INTO.
It derives the expected row count, first value and FOUND flag by running
the corresponding SELECT on PostgreSQL. All [432 blocks](compound-matrix.json)
have valid judgments and matching typed trees after rendering. Both
spellings execute with assertions enabled.

## Remaining typed syntax gaps

The [declaration test](declarations/results.json) contains 20 anonymous
blocks. PostgreSQL executes all 20 with assertions enabled. Both SQLean
builds accept all 20 outer DO statements through the grammar API. Four
controls have typed trees and valid judgments. The typed parser still
stops within the other 16 bodies.

| [Examples](declarations/cases.sql) | Accepted by PostgreSQL | Typed controls | Missing typed bodies |
| --- | ---: | ---: | ---: |
| `%ROWTYPE` declarations, including modifiers and initial values | 10 | 2 | 8 |
| Cursor parameters, including `%TYPE` and `%ROWTYPE` references | 10 | 2 | 8 |

These two examples use only the stock database.

```sql
DO $q$ DECLARE r pg_type%ROWTYPE DEFAULT NULL;
BEGIN ASSERT r.oid IS NULL; END; $q$;

DO $q$ DECLARE n integer; c CURSOR(arg n%TYPE) FOR VALUES (arg);
BEGIN OPEN c(19); FETCH c INTO n; CLOSE c; ASSERT n = 19; END; $q$;
```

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

The [generated-input replay](input-comparison.json) records 692 valid,
3,600 invalid and 1,912 deferred judgments among 6,204 nonempty scripts
with an empty table list. Seven table creations, 24 sequence commands
and three publication changes account for the 34 additional decisions.
The 462 type names retain 103 valid, ten invalid and 349 deferred
judgments. Supplying an empty raw-mode variable list leaves the same
decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-written-assignments/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

Run the four comparisons against a local PostgreSQL 16.15 binary
directory. Each accepts `--binary "$PRIOR" --baseline` to check the
preceding parser.

```sh
python3 scripts/check_plpgsql_perform_sets_cli.py --local-bin "$PG_BIN"
python3 scripts/check_table_shape_obligations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_cursor_dependencies_cli.py --local-bin "$PG_BIN"
python3 scripts/check_publication_targets_cli.py --local-bin "$PG_BIN"
```

Run the two additional syntax tests from the repository root.

```sh
out=docs/corpus/typed-coverage-v0.37/2026-12-22-perform-sets
PYTHONPATH=scripts python3 "$out/compound-matrix.py" --local-bin "$PG_BIN"
python3 "$out/declarations/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/declarations.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `b78ada8eb90f8c8f8eb4abbcef35611da73510ec81b79db44c5eb9af491dc33a`. The warning-as-error build completed all 2,637 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 56,704 and 56,715 theorems each. The verifier matched 1,323 inputs and 1,318 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [isolated table specification](../../../../SQLean/DDLContract/IsolatedCreateSpec.lean), [cursor dependencies](../../../../SQLean/CursorContract/Dependencies.lean), [sequence obligations](../../../../SQLean/SequenceContract/TargetSpec.lean) and [PL/pgSQL specification](../../../../SQLean/PLpgSQL/Spec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

The preliminary integration run exposed two failures. A general type check hid a scalar cardinality error, and a sequence test still expected an unresolved lookup. After both corrections all 647 integration checks passed on the rebuilt parser. The [first-use tests](../../../../scripts/check_plpgsql_closed_query_cli.py) retain SQLSTATE 21000 for scalar queries with two rows. The [definition tests](../../../../scripts/check_initial_definitions_cli.py) now distinguish an absent owner from a newly created sequence that cannot own itself. All four new checks also reproduced the preceding parser's results against PostgreSQL 16.15.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 554 changes matched the three independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,496 ignored Lean intermediates, six temporary Lean object files and three temporary parser copies. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks passed, along with 104 source and rendered comparisons including 12 new set operation, table and relation checks.
