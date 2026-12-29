# PostgreSQL 16.15 block-qualified destinations and named cursors

The parser still builds typed trees for **37,385 of 37,385** upstream
SQL statements accepted by PostgreSQL. A separate PL/pgSQL test now
reproduces the behavior of all 68 functions on PostgreSQL, including
seven failures from the [preceding replay](../2026-12-23-qualified-loops/frontier/README.md).

## Typed syntax

| [Destination comparison](destinations/results.json) | Prior typed | Prior native match | Current typed | Current native match |
| --- | ---: | ---: | ---: | ---: |
| 40 functions from the previous comparison | 35 | 33 | 40 | 40 |
| 28 adjacent cases | 13 | 2 | 28 | 28 |
| Total | 48 | 35 | 68 | 68 |

A native match requires PostgreSQL 16.15 to accept the rendered
definition and reproduce the original return values and stored rows.
The [test procedure](destinations/README.md) checks the function body
as well as the outer CREATE FUNCTION statement.

For example, consider a record named `r` in a block labelled `src`.
A nested block also declares `r`. The following statement writes to the
outer record.

```sql
UPDATE cache SET val = 105 WHERE id = 1
RETURNING val INTO STRICT src.r.x;
```

The preceding parser moved `.x` into the expression and emitted
`RETURNING "val"."x" INTO STRICT "src"."r"`. Reparsing that SQL gave
the same incorrect tree. PostgreSQL reported `42P01` on invocation.
The [new parser](../../../plpgsql-qualified-destinations.md) keeps
`val` and all three components of the destination. The rendered function
returns `(20, 10, 21, 105)` and stores 105.

Across this test the preceding parser missed 20 typed trees and emitted
13 incorrect renderings. One failed at definition and 12 at invocation.
The other 35 retained their earlier behavior. These tests do not bound
the number of unexamined language combinations.

## Static judgments by catalog

With only `{"tables":[]}`, the checker decides **28,251 of 37,385
accepted upstream statements (75.6%)**. Of these, 8,374 receive
positive judgments and 19,877 receive rejections. The [comparison](supplied-statements.json)
identifies 184 new positive judgments. The other 37,201 inputs retain
their status, diagnostic code, output columns and collations.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Initial PostgreSQL 16.15 database | 9,570 | 27,815 | 0 |
| Empty table list, previous parser | 8,190 | 19,877 | 9,318 |
| Empty table list, current parser | 8,374 | 19,877 | 9,134 |

Each statement starts with the specified catalog. An object created by
an earlier statement in the original script can therefore be absent.
Only the initial database profile fixes all the bootstrap assumptions.
A caller who supplies tables alone leaves other session and catalog
facts open. Of the 9,134 inputs deferred with tables alone, the initial
database accepts 1,579 and rejects 7,555. These are the same statements
evaluated with different assumptions.

### Named cursor operations

The [cursor contract](../../../cursor-scan-effects.md) now describes the
conditional effects of 142 FETCH, 12 MOVE and 30 CLOSE statements. A
successful operation requires a live session and an unambiguous ready
cursor. The current position and scrollability determine which scans
are allowed. Named CLOSE removes the selected portal. The certificate
preserves the other entries in order.

A positive conditional judgment does not establish that the named
cursor exists. With no state supplied, the report omits the successor
registry and the result descriptor of FETCH. The [native comparison](../../../../scripts/check_cursor_scan_effects_cli.py)
checks both spellings and multiple portal states. Among 1,840 trials,
1,136 succeeded, 368 failed on an absent cursor and 336 on an
impermissible scan. The 13 previously deferred DECLARE statements
remain open with only tables supplied.

### Nested PL/pgSQL bodies

The [body comparison](bodies.json) reuses the original 40 functions
and adds 52 controls. Each input defines an outer and inner record.
The controls give each record a distinct field and exercise writes
and reads that name either field. Eight controls reverse or mix
multiple destinations. These 92 examples overlap the syntax test.

| Body environment | Valid | Invalid | Deferred | Missing tree |
| --- | ---: | ---: | ---: | ---: |
| Matching table, previous parser | 0 | 14 | 58 | 20 |
| Matching table, current parser | 68 | 24 | 0 | 0 |
| Empty table list, previous parser | 0 | 18 | 54 | 20 |
| Empty table list, current parser | 52 | 40 | 0 | 0 |

The [checker](../../../plpgsql-scoped-destinations.md) resolves each
target against the declaration selected by the block label or nearest
scope. With `public.cache(id int NOT NULL, val int NOT NULL)`, all 24
rejections are missing record fields. Cases 20, 59, 89 and 90 previously
failed on a relation reference introduced by the parser. Case 62 had
the same spurious reference and now reports the missing record field.
With no tables, 20 bodies fail on a missing relation and 20 on a missing
field. These judgments concern the body. Registration still needs the
application namespace and routine registry.

### What remains open with only tables

The [remaining 9,134 statements](remaining-by-node.tsv) span 94
statement types. They include 4,311 SELECTs, 673 routine declarations
and 612 object drops. Among the SELECTs, 3,371 first defer on a table
function descriptor, a function signature or a cast type.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `table_function_descriptor` | 1,241 | 1,241 |
| `function_signature` | 1,213 | 1,213 |
| `cast_type` | 998 | 998 |
| `type_catalog_missing` | 521 | 521 |
| `plpgsql.creation_catalog` | 494 | 494 |

### Which catalog facts change the decision?

The [catalog comparison](catalogs.json) replays the same 9,134 deferred
inputs four times. Each run starts with the empty table list and adds
the facts shown below. The routine registry contains no definitions in
`public`. The type catalog closes `pg_catalog` and `public` without any
additional enums or relations. The last profile supplies the namespaces
`public` and `pg_temp` and allows creation in both.

| Additional facts | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Routine registry | 4 | 2,655 | 6,475 |
| Type catalog | 0 | 1,496 | 7,638 |
| Routine registry and type catalog | 1 | 3,890 | 5,243 |
| Namespaces, creation rights and routine registry | 427 | 114 | 8,593 |

At least one profile decides 4,514 distinct inputs. That includes
430 positive judgments, some conditional, and 4,084 rejections. No
input received both judgments. Profiles overlap, and a checker may
require a particular combination of supplied facts. Adding a catalog
can also change which checker applies. The combined count describes
four runs and cannot be used as the decision rate of any one catalog.

For example, supplying both the routine registry and the type catalog
rejects 3,847 of the 4,311 deferred SELECTs. The remaining 464 SELECTs
defer in all four profiles. In total, 4,620 inputs across 92 statement
types defer in all four. These include 557 object drops, 392 of which
originally reported `object_drop.catalog`.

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

The [initial database index](open-obligations.tsv) identifies why these
138 body occurrences remain open.

* PostgreSQL accepts all 90 SQL definitions (86 distinct texts). Their
  polymorphic bodies depend on the argument types at invocation. The
  [comparison with concrete calls](sql-polymorphic-families.json) covers
  the same 90 source locations. Of 678 calls, 621 succeeded and 57 failed.
* PostgreSQL reports an undefined object (`42704`) for 45 PL/pgSQL
  occurrences and a missing schema (`3F000`) for three. These errors arise
  while creating 41 routines and compiling seven inline blocks. They
  account for the top-level rejections, leaving open how the bodies
  would behave with those dependencies present.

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

The [generated-input replay](input-comparison.json) records 781
valid, 3,624 invalid and 1,799 deferred judgments among 6,204
nonempty scripts with an empty table list. Named cursor effects account for
59 new decisions, including 42 FETCH, 16 MOVE and one CLOSE. The 462 type names retain 103 valid, ten invalid
and 349 deferred judgments. Supplying an empty raw-mode variable list
gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-23-qualified-loops/README.md)
binary as `$PRIOR`. The [comparison script](../../../../scripts/audit_supplied_statements.py)
checks the pinned SHA-256 of the accepted input set. The vendored report
is the output of `scripts/check_vendored_postgresql_cli.py`.

```sh
python3 scripts/audit_supplied_statements.py --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

Run the three comparisons against a local PostgreSQL 16.15 binary
directory. Each accepts `--binary "$PRIOR" --baseline` to check the
preceding parser.

```sh
python3 scripts/check_plpgsql_qualified_destinations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_scoped_destinations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_cursor_scan_effects_cli.py --local-bin "$PG_BIN"
```

With psycopg 3 available, run the [body comparison](bodies.py),
[destination replay](destinations/probe.py) and [catalog comparison](catalogs.py)
from the repository root.
The saved reports include hashes of both binaries. Exact file comparisons
require those binaries.

```sh
root=docs/corpus/typed-coverage-v0.37/2026-12-23-destinations
FIRST=.lake/build/bin/sqlean
python3 "$root/bodies.py" --baseline "$PRIOR" --binary "$FIRST" --report-json .lake/scoped-bodies.json
python3 "$root/destinations/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output .lake/destinations.json
python3 "$root/catalogs.py" --binary "$FIRST" --workers 2 \
  --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/catalogs.json
cmp "$root/catalogs.json" .lake/catalogs.json
cmp "$root/bodies.json" .lake/scoped-bodies.json
cmp "$root/destinations/results.json" .lake/destinations.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `0cd6784c39fba0df66fea680f1b8e09fff476a33f0217ecd39b25e7f6d0fa58c`. The warning-as-error build completed all 2,785 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 58,241 and 58,252 theorems each. The verifier matched 1,397 inputs and 1,392 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [cursor effect](../../../../SQLean/CursorContract/Scan.lean) and [lexical destination](../../../../SQLean/PLScopedDestinations/Spec.lean) specifications. [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 676 local integration checks passed on the rebuilt parser. The three new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 184 changes with an explicit empty table list matched the independently enumerated named cursor input set. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 15,310 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 188 additional parser checks passed, including 12 new destination and cursor checks.
