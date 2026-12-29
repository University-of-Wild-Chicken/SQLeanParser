# PostgreSQL 16.15 record loops and catalog requirements

The public parser builds a typed AST for **all 37,385** SQL statements
that PostgreSQL accepted in the [upstream replay](checkpoint.json).
A separate [24-function test](next/README.md) shows why that result
does not establish complete syntax coverage. PostgreSQL executed all
24 functions. Eight still lack typed trees.

## Typed syntax

| Input population | Previous | Current |
| --- | ---: | ---: |
| Upstream SQL accepted by PostgreSQL | 37,385 / 37,385 | 37,385 / 37,385 |
| [Standalone SQL, RETURN QUERY and record FOR](loops/README.md) | 42 / 54 | 54 / 54 |
| [Adjacent loops, cursors and non-returning writes](loops/results.json) | 12 / 26 | 26 / 26 |
| [Block labels in loops and cursor operations](next/results.json) | 8 / 24 | 16 / 24 |

These test sets exercise related syntax. Their percentages should be
read separately. A typed tree describes a program even when a later
check or invocation fails.

The [loop parser](../../../plpgsql-loop-forms.md) now recognizes field
and array assignments in UPDATE and ON CONFLICT DO UPDATE inside
record loops. For example, this loop reads the columns returned by
an assignment to a composite field and an array element.

```sql
FOR r IN UPDATE dst SET c.x = 2, a[1].x = 3
           RETURNING (c).x AS x, (a[1]).x AS y
LOOP
  vx := r.x;
  vy := r.y;
  RETURN NEXT;
END LOOP;
```

The [body checker](../../../plpgsql-loop-rows.md) validates all 16
record loops and 16 RETURN QUERY writes in the first comparison with
matching table and composite descriptions. It rejects all 32 with an
empty table list. Previously the matching catalog yielded eight valid
bodies, twelve deferred judgments and twelve missing trees.
The controls check column order, aliasing, missing fields and zero-row
behavior. With no returned row the loop never tries to read a bad field.

### A remaining syntax gap

All eight misses in the new test involve a block label in a FOR header.
Four use `FOR r IN src.cur`. Four use `FOR src.r.x, src.r.y IN`.
Removing the qualifier makes every case parse. Both failures reproduce
with a simple SELECT, and OPEN, FETCH and CLOSE already accept the
qualified cursor. The [examples and replay](next/README.md) isolate
these two PL/pgSQL cases from parsing the SQL inside the loop.

## Static judgments by catalog

With only `{"tables":[]}`, the checker decides **27,840 of the 37,385
accepted statements (74.5%)**. The [paired replay](supplied-statements.json)
finds 261 new decisions. The other 37,124 retain their status, diagnostic
code, output columns and collations.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Initial PostgreSQL 16.15 database | 9,570 | 27,815 | 0 |
| Empty table list, previous parser | 7,705 | 19,874 | 9,806 |
| Empty table list, current parser | 7,963 | 19,877 | 9,545 |

Each statement starts with the specified catalog. A statement can fail
in a fresh database because an object created earlier in a regression
script is absent. A caller who supplies only tables leaves many other
facts unspecified.

* [Role removal](../../../role-removal.md) contributes 258 conditional
  effects. Success requires an authorized actor, and an existing target
  must be inactive and free of blocking dependencies. With no targets,
  a superuser observes 230 missing-role errors and 28 IF EXISTS skips.
  The conditional result leaves the actual catalog open.
* [Recursive WITH](../../../select-requirements.md) contributes three
  rejections. Two queries disagree on the recursive column's collation.
  A third refers to a recursive write from inside a nested WITH.
* A [closed type inventory](../../../signature-inventory.md) lets the
  checker reject 64 SQL and 38 PL/pgSQL declarations with missing
  signature types. The [two assurance modes](signatures.json) agree on
  all 102 registration failures in both spellings. The 38 accompanying
  PL/pgSQL body reports are unchanged.

### SELECTs with supplied routines and types

The [combined replay](combined.json) supplies an empty public routine
registry and a complete inventory of the stock types on the effective
search path. Across 13,253 SELECTs, 3,892 change from deferred to
invalid. The other 9,361 keep their previous judgments.

| Both inventories supplied | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Previous parser | 3,963 | 4,308 | 4,982 |
| Current parser | 3,963 | 8,200 | 1,090 |

Of those 3,892 queries, 59 had deferred with each of the three
narrower inputs tested previously. The rest already had a rejection
under at least one narrower input. The two inventory replays use
different information from the empty table list above. Their gains
cannot be added to the 261.

### What remains open with only tables

The [remaining 9,545 cases](remaining-by-node.tsv) include 4,315 SELECTs,
835 object drops and 673 routine declarations. The five most common
diagnostics below describe the first missing input for each statement.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `table_function_descriptor` | 1,241 | 1,241 |
| `function_signature` | 1,213 | 1,213 |
| `cast_type` | 1,000 | 1,000 |
| `type_catalog_missing` | 523 | 523 |
| `plpgsql.creation_catalog` | 494 | 494 |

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

The [generated-input replay](input-comparison.json) records 718
valid, 3,624 invalid and 1,862 deferred judgments among 6,204
nonempty scripts with an empty table list. One role removal now carries a
conditional effect. The 462 type names retain 103 valid, ten invalid
and 349 deferred judgments. Supplying an empty raw-mode variable list
gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-procedural-mutations/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

Run the five comparisons against a local PostgreSQL 16.15 binary
directory. Each accepts `--binary "$PRIOR" --baseline` to check the
preceding parser.

```sh
python3 scripts/check_plpgsql_loop_forms_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_loop_rows_cli.py --local-bin "$PG_BIN"
python3 scripts/check_role_removal_effects_cli.py --local-bin "$PG_BIN"
python3 scripts/check_signature_inventory_cli.py --local-bin "$PG_BIN"
python3 scripts/check_select_requirements_cli.py --local-bin "$PG_BIN"
```

Use both binaries for the SELECT and syntax comparisons. From the
repository root, run the following commands.

```sh
root=docs/corpus/typed-coverage-v0.37/2026-12-23-record-loops
FIRST=.lake/build/bin/sqlean
python3 "$root/signatures.py" --baseline "$PRIOR" --binary "$FIRST" --report-json .lake/signatures.json
python3 "$root/combined.py" --baseline "$PRIOR" --binary "$FIRST" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/combined.json
for test in loops next
do
  python3 "$root/$test/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output ".lake/$test.json"
done
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `d2ebe0bcc4a1bc88d271b7c392bbf189e2bdf6f90d3c94a840fb5e72276ab93e`. The warning-as-error build completed all 2,747 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 57,795 and 57,806 theorems each. The verifier matched 1,378 inputs and 1,373 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [role effects](../../../../SQLean/RoleContract/Removal.lean), [routine lookup](../../../../SQLean/SelectContract/Requirements.lean) and [procedural writes](../../../../SQLean/PLLoopRows/Spec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 668 local integration checks passed on the rebuilt parser. The signature test now checks the successful binding that a table row type already supplied. It also distinguishes a correctly cast SQL result from an uncast NULL, which PostgreSQL rejected with `42P13` once the enum existed. The updated test passed on both versions. The five new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 261 changes with an explicit empty table list matched the two independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 15,101 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 164 additional parser checks passed, including 12 new role removal, recursive query, signature and loop checks.
