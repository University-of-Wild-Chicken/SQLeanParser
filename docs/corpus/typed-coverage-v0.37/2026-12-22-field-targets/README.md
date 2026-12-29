# PostgreSQL 16.15 field assignments and relation checks

All **37,385** accepted upstream inputs have typed trees. In separate
comparisons, both previously missed MERGE statements and all twelve
previously missed PL/pgSQL assignments now parse. Ten examples inside
COPY still fail. The test sets below answer different questions and
their counts cannot be added to estimate a language-wide percentage.

## Typed syntax

| Public typed parser on PostgreSQL successes | Previous | Current |
| --- | ---: | ---: |
| [Upstream statements](checkpoint.json) | 37,385 / 37,385 | 37,385 / 37,385 |
| [INSERT and MERGE field targets](merge-fields.json) | 10 / 12 | 12 / 12 |
| [PL/pgSQL blocks with row and array assignments](array-fields.json) | 8 / 20 | 20 / 20 |
| [Direct and wrapped mutations](grouped/results.json) | 38 / 48 | 38 / 48 |

### MERGE and PL/pgSQL

With `cell AS (x int)`, `demo(a cell[])` and one row in `src`, both
PostgreSQL and the typed parser accept this command.

```sql
MERGE INTO demo USING src ON false
WHEN NOT MATCHED THEN INSERT (a[1].x) VALUES (3);
```

The [MERGE comparison](../../../../scripts/check_merge_field_targets_cli.py)
checks the value stored by the source and rendered commands. With the
explicit composite inventory, [the new rules](../../../writable-with-contract.md#composite-targets-in-insert-and-merge)
validate the four direct and MERGE field writes. Eight whole-column
or array controls retain their earlier deferral in that mixed inventory.
The extended test checks 21 valid and 27 invalid assignments. It also
preserves the results of 169 generated and 143 upstream MERGE inputs.

The PL/pgSQL replay uses [the original twenty blocks](../2026-12-22-anchored-declarations/array-fields/cases.sql)
with `public.probe_source(id integer, tag text)`. All twenty execute in
PostgreSQL and receive valid body judgments in the supplied context.
Twelve now have typed trees. Four other blocks had typed trees but
needed a new rule to check a whole element. All twenty retain the
same AST after rendering and reparsing. [Types, scope and limits](../../../plpgsql-array-fields.md)

### Remaining COPY failures

The [new comparison](grouped/probe.py) uses three commands, four
assignment forms and four ways to submit them. PostgreSQL accepts all
48 and the typed parser handles all 36 direct, prepared and explained
variants. Two COPY commands with whole-column assignments parse.
The other ten fail before a typed tree is available.

For example, with `dst(id int PRIMARY KEY, c cell, a cell[])` and one row,
PostgreSQL streams two tab-separated integers, 2 and 3.

```sql
COPY (UPDATE dst SET (c.x, a[1].x) = ROW(2, 3)
      RETURNING (c).x, (a[1]).x) TO STDOUT;
```

The [COPY parser](../../../../SQLean/AdvancedParser.lean) delegates
non-MERGE commands to `withBody`. The [WithBody type](../../../../SQLean/AdvancedSyntax.lean)
cannot represent the richer assignment trees used by the standalone
parser. The six field or grouped assignment failures affect UPDATE and
ON CONFLICT. The other four COPY failures use a leading WITH and an
INSERT with ON CONFLICT. This comparison measures typed parsing and
native behavior of rendered SQL. It does not score static validity.

## Static judgments by catalog

With an explicit empty table list the checker decides **27,220 of
37,385 upstream statements (72.8%)**. Each statement is checked
independently. A decision establishes validity or rules out success
under the profile's assumptions. For instance, a valid table
registration can require a named destination schema to exist and be
writable. The initial database supplies additional information about
absent objects. A deferred judgment needs more information or a
stronger rule.

| Environment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous parser](../2026-12-22-anchored-declarations/supplied-statements.json) | 7,176 | 19,779 | 10,430 |
| [Empty table list, current parser](supplied-statements.json) | 7,354 | 19,866 | 10,165 |

The [source comparison](supplied-statements.json) identifies 265
previously deferred inputs. The other 37,120 retain their status,
diagnostic code, output columns and collations.

* The 178 [table registrations](../../../standalone-placement.md)
  include 21 partition roots and 32 tables with owned sequences.
  For the 59 ordinary named destinations, PostgreSQL also rejected
  each registration when the destination schema was absent.
* The 87 [SELECT rejections](../../../select-inputs.md) cover 79
  function calls that require a relation name and eight queries
  with WITH clauses. A missing dependency rules out success even
  when the server reports a different error first.

The [remaining cases](remaining-by-node.tsv) include 4,341 deferred
SELECTs. A first diagnostic identifies what stopped the checker.
A single statement can require several further rules.

| Most frequent diagnostic codes | Previous | Current |
| --- | ---: | ---: |
| `table_function_descriptor` | 1,259 | 1,241 |
| `function_signature` | 1,285 | 1,231 |
| `cast_type` | 1,001 | 1,000 |
| `role.catalog` | 724 | 724 |
| `type_catalog_missing` | 523 | 523 |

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

The [generated-input replay](input-comparison.json) records 700
valid, 3,624 invalid and 1,880 deferred judgments among 6,204 nonempty
scripts with an empty table list. The new registration covers
`CREATE TABLE witness_1 () WITHOUT OIDS`. The 462 type names retain
103 valid, ten invalid and 349 deferred judgments. Supplying an empty
raw-mode variable list gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-anchored-declarations/README.md)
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
python3 scripts/check_plpgsql_array_fields_cli.py --local-bin "$PG_BIN"
python3 scripts/check_merge_field_targets_cli.py --local-bin "$PG_BIN"
python3 scripts/check_standalone_placement_cli.py --local-bin "$PG_BIN"
python3 scripts/check_scoped_inputs_cli.py --local-bin "$PG_BIN"
```

To reproduce the three syntax comparisons, run these commands from
the repository root using the same two executables and server.

```sh
root=docs/corpus/typed-coverage-v0.37
python3 "$root/2026-12-22-anchored-declarations/array-fields/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/array-fields.json
python3 "$root/2026-12-22-anchored-declarations/merge-fields/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/merge-fields.json
python3 "$root/2026-12-22-field-targets/grouped/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/grouped.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `b892e3bf4979a40f69b3cc032b46745bc8047a3ab37acb15b38d6f8876bd0bcc`. The warning-as-error build completed all 2,679 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 57,087 and 57,098 theorems each. The verifier matched 1,344 inputs and 1,339 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [registration rules](../../../../SQLean/DDLContract/StandalonePlacementSpec.lean), [SELECT dependencies](../../../../SQLean/SelectContract/ScopedInputs.lean), [composite field contract](../../../../SQLean/MergeFieldContract/Spec.lean) and [procedural rules](../../../../SQLean/PLpgSQL/Spec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

A preliminary build treated a declared composite array as an unknown FOREACH slice target in the upstream function at `plpgsql.sql` line 4058. The checker now distinguishes a declared array requiring an invocation descriptor from an undeclared target. The supplied catalog replay validates that function in both assurance modes. The earlier build was discarded.

All 655 local integration checks passed on the rebuilt parser. The first run required updates to 5 checks. For `pg_relation_size('missing',true)` PostgreSQL reports an argument type mismatch. The checker independently identifies the missing relation required by the sole stock signature. The revised test verifies both results. This was the only changed judgment among 146 stock call cases. Four other tests now check missing relations in recursive queries and an operator example, and registration of two tables with length defaults. All retain their native comparisons. When a runner stopped after 48 completions, the restart verified the executable hashes, commands and saved results and reran every interrupted check. Each updated check passed on the same executable. The four new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 265 changes matched the two independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,727 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 128 comparisons of source and rendered SQL passed, including 12 new field assignment, SELECT and table registration checks.
