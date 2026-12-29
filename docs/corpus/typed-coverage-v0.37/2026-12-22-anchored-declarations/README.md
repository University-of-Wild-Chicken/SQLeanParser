# PostgreSQL 16.15 anchored declarations and relation lookups

All **37,385** accepted upstream statements have typed trees. Three
tests exercise combinations outside that corpus. The typed parser now
handles all **20** anchored declaration examples, up from four.
It still misses **two MERGE statements** and **12 PL/pgSQL assignments**.
These targeted examples cannot estimate a language-wide success rate.

## Static judgments by catalog

The checker decides **26,955 of 37,385 statements (72.1%)** with an
explicit empty list of tables. It evaluates each statement in isolation.
A decision establishes validity or rules out success under the stated
assumptions. A deferred judgment needs more information or a stronger
rule. Counts for the initial database and the supplied table list
use different catalog assumptions.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-perform-sets/supplied-statements.json) | 6,600 | 19,541 | 11,244 |
| [Empty table list, current parser](supplied-statements.json) | 7,176 | 19,779 | 10,430 |

The [source comparison](supplied-statements.json) identifies 814
previously deferred inputs. The other 36,571 retain their original
status, diagnostic code, output columns and collations.

| New decisions | Valid | Invalid |
| --- | ---: | ---: |
| [Table registration](../../../isolated-registration.md) | 574 | 0 |
| [Required SELECT dependencies](../../../select-dependencies.md) | 0 | 166 |
| [CREATE SCHEMA](../../../create-schema-contract.md), [CREATE FOREIGN TABLE](../../../foreign-table-prerequisites.md) and [ALTER](../../../alter-object-schema-dependencies.md#table-only-schema-moves) | 2 | 72 |

The table rules derive the physical names for a new table and its
associated objects in a writable, empty namespace. The SELECT rules
cover 78 required ranges and 88 literal inputs to `regclass`.
A missing prerequisite can rule out success even if PostgreSQL reports
a different error first. For example, in three of the SELECTs the
server reports a missing function before the relation failure.

## Remaining static checks

The [breakdown](remaining-by-node.tsv) groups the 10,430 deferred
inputs by PostgreSQL statement type and first diagnostic. There are
4,428 deferred SELECTs. A first diagnostic describes what stopped the
checker. A single statement can require several further rules.

| Most frequent diagnostic codes | Previous | Current |
| --- | ---: | ---: |
| `function_signature` | 1,291 | 1,285 |
| `table_function_descriptor` | 1,259 | 1,259 |
| `cast_type` | 1,054 | 1,001 |
| `role.catalog` | 724 | 724 |
| `type_catalog_missing` | 528 | 523 |

## Row declarations and cursor parameters

The [declaration replay](declarations.json) uses the [same twenty
blocks](../2026-12-22-perform-sets/declarations/cases.sql) and the same
table projection as the earlier parser. PostgreSQL executes each block.
The parser now produces typed trees and valid judgments for eight more
row declarations and eight more cursor declarations. All twenty render
and reparse with the same typed tree.

The [extended comparison](../../../../scripts/check_plpgsql_anchored_declarations_cli.py)
also checks 24 combinations of quoted names, modifiers and initializer
spellings, 22 scope and error cases, 11 deferrals and two stored routines.
In particular, a `NOT NULL` row rejects assignment of a whole null
through an alias, even though it can hold a row of null fields.
[Rules and limitations](../../../plpgsql-anchored-declarations.md)

## Remaining typed syntax gaps

### Field targets in MERGE

The [standalone comparison](merge-fields/results.json) tests the same
six targets in direct INSERT and in the INSERT arm of MERGE. PostgreSQL
16.15 accepts all twelve and stores 3 in the selected field or element.
The typed parser handles all six direct inserts. Inside MERGE it handles
whole values and an array subscript, but fails on `c.x` and `a[1].x`.
The raw grammar accepts all twelve statements. For example, with
`cell AS (x int)`, `demo(a cell[])` and one source row in `src`, the
following statement fails in the typed target list.

```sql
MERGE INTO demo USING src ON false
WHEN NOT MATCHED THEN INSERT (a[1].x) VALUES (3);
```

### Field assignments in PL/pgSQL

The [array experiment](array-fields/results.json) defines
`public.probe_source(id integer, tag text)`. The typed parser handles
eight controls, including assigning a complete element. The following
block is one of twelve accepted by PostgreSQL that fail in the typed
PL/pgSQL parser.

```sql
DO $$
DECLARE a probe_source[];
BEGIN
  a[1].id := 10;
  ASSERT a[1].id = 10;
END $$;
```

The outer SQL grammar accepts the block because its body is a string.
The PL/pgSQL assignment combines an array index with a field selection.
All twelve cases still fail before a typed tree or a static body
judgment is available. The [source list](array-fields/cases.sql) also
covers quoting, expression indices, updates to existing rows and loops.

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

The [generated-input replay](input-comparison.json) now records 699
valid, 3,624 invalid and 1,881 deferred judgments among 6,204 nonempty
scripts with an empty table list. There are 31 new decisions. The
462 type names retain 103 valid, ten invalid and 349 deferred judgments.
Supplying an empty raw-mode variable list gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-perform-sets/README.md)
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
python3 scripts/check_plpgsql_anchored_declarations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_isolated_registrations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_select_dependencies_cli.py --local-bin "$PG_BIN"
python3 scripts/check_schema_relation_targets_cli.py --local-bin "$PG_BIN"
```

To reproduce the three syntax comparisons from the repository root, set
`PRIOR` to the previous binary and `PG_BIN` to the PostgreSQL 16.15 bin directory.

```sh
root=docs/corpus/typed-coverage-v0.37
python3 "$root/2026-12-22-perform-sets/declarations/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/declarations.json
python3 "$root/2026-12-22-anchored-declarations/array-fields/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/array-fields.json
python3 "$root/2026-12-22-anchored-declarations/merge-fields/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/merge-fields.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `ca3aed83e06196f293e06c187910191102c2797a51c5ef6f33c660c3f772b938`. The warning-as-error build completed all 2,659 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 56,932 and 56,943 theorems each. The verifier matched 1,334 inputs and 1,329 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [registration rules](../../../../SQLean/DDLContract/IsolatedRegistrationSpec.lean), [SELECT dependencies](../../../../SQLean/SelectContract/Dependencies.lean), [shared field inventory](../../../../SQLean/PgCatalogContract/StockFields.lean) and [procedural rules](../../../../SQLean/PLpgSQL/Spec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 651 local integration checks passed on this parser. The first run exposed 7 stale checks. One read the old location of the shared catalog definitions. The other checks still expected deferrals or a prior report digest for schema and relation lookups. The new assertions preserve unchanged reports and check the new outcomes against PostgreSQL. All 7 revised checks passed on the same executable. The four new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 814 changes matched the three independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,617 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. An additional local smoke test still expected an unresolved LATERAL subquery. PostgreSQL returned 42P01 for both spellings. The test now checks the missing relation and its name. After cleanup, 252 typed smoke checks and 116 source and rendered comparisons passed, including 12 new declaration, schema, SELECT and registration checks.
