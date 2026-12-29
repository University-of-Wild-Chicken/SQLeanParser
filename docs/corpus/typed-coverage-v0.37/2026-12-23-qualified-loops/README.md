# PostgreSQL 16.15 qualified loops and routine registration

The public parser constructs typed trees for **37,385 of 37,385**
SQL statements accepted in the [upstream replay](checkpoint.json).
The [qualified loop test](qualified/README.md) now passes all 40
functions, including eight previously missed in the original study.
These are results for specific inputs. A grammar rule can appear in
a successful example while another use of that rule still fails.

## Typed syntax

| Input population | Previous | Current |
| --- | ---: | ---: |
| Upstream SQL accepted by PostgreSQL | 37,385 / 37,385 | 37,385 / 37,385 |
| [Original block labels and cursor operations](../2026-12-23-record-loops/next/README.md) | 16 / 24 | 24 / 24 |
| [Adjacent cursor arguments, shadowing and loop targets](qualified/results.json) | 6 / 16 | 16 / 16 |

PostgreSQL 16.15 created and invoked all 40 functions. The new
[typed loop forms](../../../plpgsql-qualified-loops.md) distinguish a
qualified cursor (`FOR r IN src.cur`) from a list of qualified targets
(`FOR src.r.x, src.r.y IN SELECT 2, 3`). When two cursors have the
same name in nested blocks, the local cursor in the example returns
`(8, 9)` and the outer cursor returns `(2, 3)`.

### A remaining syntax gap

The separate [destination matrix](frontier/README.md) places ten kinds
of statement in nested blocks. Each writes to a local scalar, an outer
scalar, a local record field or an outer record field. PostgreSQL ran
all 40 originals.

| Nested destination test | Previous | Current |
| --- | ---: | ---: |
| Typed trees returned | 33 / 40 | 35 / 40 |
| Same result after rendering and invoking | 31 / 40 | 33 / 40 |
| Typed trees with a different native outcome | 2 | 2 |
| Missing typed trees | 7 | 5 |

The two gains are dynamic FOR and FOREACH. Five forms still lack a
typed tree for `src.r.x` as a destination. They involve SELECT INTO,
EXECUTE INTO, FETCH and both CURRENT and STACKED diagnostics.

The other two failures are easy to miss in a parser round trip. The
[parser](../../../../SQLean/AdvancedParser.lean) reads only the first two
parts of the destination in `RETURNING val INTO STRICT src.r.x`. It
attaches `.x` to `val` and leaves `src.r` as the destination. The same
shift occurs in a SELECT over a data-modifying CTE. Reparsing the rendered SQL
produces the same incorrect tree. Invoking the rendered function
raises `42P01` because PostgreSQL treats `val` as a table name.
The [replay](frontier/results.json) preserves these counterexamples.
All seven failures also occur with the preceding binary.

### Checking loop bodies

The [body tests](../../../plpgsql-qualified-rows.md) reuse cases from
the syntax test and add controls. With matching table and composite
definitions, all 48 core cases are valid. Previously 40 deferred and
eight lacked typed trees. With an empty table list, the same 12 reads
are valid and all 36 writes are rejected.

Of 46 additional cases, 19 are valid, 21 invalid and six deferred
with matching catalogs. The six involve nested record scopes, array
FOREACH and an integer range. PostgreSQL executed these cases and
the parser constructed typed trees for them.

## Static judgments by catalog

With only `{"tables":[]}`, the checker decides **28,067 of 37,385
accepted statements (75.1%)**. The [paired replay](supplied-statements.json)
finds 227 new positive judgments. The other 37,158 inputs retain their
status, diagnostic code, output columns and collations.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Initial PostgreSQL 16.15 database | 9,570 | 27,815 | 0 |
| Empty table list, previous parser | 7,963 | 19,877 | 9,545 |
| Empty table list, current parser | 8,190 | 19,877 | 9,318 |

Each upstream statement starts with the specified catalog. In the
initial database, a reference can fail because an earlier statement
in its original script would have created the object. Supplying only
tables leaves many other facts unspecified.

* [Routine removal](../../../routine-removal-effects.md) adds 223
  conditional effects for 216 FUNCTION, six PROCEDURE and one ROUTINE
  statements. The result specifies which signature to remove if lookup,
  authority and dependency checks succeed. It leaves the actual registry
  open. With no matching definition, PostgreSQL reports 216 errors
  and skips seven removals guarded by IF EXISTS.
* Four [SELECTs](../../../select-obligations.md) gain positive judgments
  for tuple identifiers, a namespace cast and calls with stock relation
  names. Their native comparisons use Parse and Describe. They never
  execute the upstream queries.

### SELECTs with supplied routines and types

The [combined replay](combined.json) checks 13,253 SELECTs with an
empty public routine registry and a closed stock type inventory on the
effective search path. The 626 new decisions comprise 406 positive
judgments and 220 rejections.

| Both inventories supplied | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Previous parser | 3,963 | 8,200 | 1,090 |
| Current parser | 4,369 | 8,420 | 464 |

The table-only profile already decided 622 of those 626 SELECTs.
The other four are the same four listed above. Adding the two gains
would count inputs more than once.

### PL/pgSQL registration in an application schema

The [registration replay](registration.json) checks 494 upstream
declarations with a [supplied namespace and routine registry](../../../plpgsql-fresh-registration.md).
The prior parser deferred on all 494 in this environment. PostgreSQL
created 420 functions and five procedures and rejected 69 declarations.
The checker agrees on all 494. Each native creation ran under an ordinary
role in its own rollback transaction. The test never called the routines.
The separate body reports remain at 160 valid, 128 invalid and 206
deferred in this environment.

### What remains open with only tables

The [remaining 9,318 statements](remaining-by-node.tsv) include 4,311
SELECTs, 673 routine declarations and 612 object drops. For 2,434 of those queries the checker now describes a necessary
binding, such as a minimum number of columns returned by a function.
These queries still count as deferred. The five most frequent diagnostics
below identify the first missing input for each statement.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `table_function_descriptor` | 1,241 | 1,241 |
| `function_signature` | 1,213 | 1,213 |
| `cast_type` | 1,000 | 998 |
| `type_catalog_missing` | 523 | 521 |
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

The [generated-input replay](input-comparison.json) records 722
valid, 3,624 invalid and 1,858 deferred judgments among 6,204
nonempty scripts with an empty table list. Four routine removals now have
conditional effects. The 462 type names retain 103 valid, ten invalid
and 349 deferred judgments. Supplying an empty raw-mode variable list
gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-23-record-loops/README.md)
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
python3 scripts/check_routine_removal_effects_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_fresh_registration_cli.py --local-bin "$PG_BIN"
python3 scripts/check_select_obligations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_qualified_loops_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_qualified_rows_cli.py --local-bin "$PG_BIN"
```

Run the following commands from the repository root to compare
registration, SELECTs and loop syntax. The [destination test](frontier/README.md)
includes its own reproduction command.

```sh
root=docs/corpus/typed-coverage-v0.37/2026-12-23-qualified-loops
FIRST=.lake/build/bin/sqlean
python3 "$root/registration.py" --baseline "$PRIOR" --binary "$FIRST" --report-json .lake/registration.json
python3 "$root/combined.py" --baseline "$PRIOR" --binary "$FIRST" --vendored-report .lake/postgresql-vendored-statements.json --report-json .lake/combined.json
python3 "$root/qualified/probe.py" --prior "$PRIOR" --first "$FIRST" --local-bin "$PG_BIN" --output .lake/qualified.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `9c534c3fbb282576e7e255fe0838e66e80d004c2c8c180ddee72b7bcd199e1ea`. The warning-as-error build completed all 2,773 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 58,103 and 58,114 theorems each. The verifier matched 1,391 inputs and 1,386 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [routine removal](../../../../SQLean/CallContract/Removal.lean), [SELECT obligations](../../../../SQLean/SelectContract/Obligations.lean) and [qualified loop checks](../../../../SQLean/PLQualifiedRows/Spec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 673 local integration checks passed on the rebuilt parser. Five initial-catalog checks passed on the same binary after updating their expectations. The procedure test now checks conditional removal with an open registry, rejection with an empty registry and the original PostgreSQL error. The three SELECT tests check 60, 4 and 7 reports with new binding details. They also reproduce the previous digests after excluding only those details. The system relation test separately checks four stock projections, including the conservative nullability of the supplied profile. The five new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 227 changes with an explicit empty table list matched the two independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 15,244 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 176 additional parser checks passed, including 12 new routine removal, SELECT, registration and qualified loop checks.
