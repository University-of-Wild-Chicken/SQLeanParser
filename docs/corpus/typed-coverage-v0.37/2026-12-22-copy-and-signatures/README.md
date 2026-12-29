# PostgreSQL 16.15 COPY and SELECT inputs

The public typed parser covers every accepted statement in the upstream
corpus and all 48 grouped writes from the previous comparison. A new
test combines mutations with SQL and PL/pgSQL bodies. Of 108 statements
accepted by PostgreSQL, 38 still lack typed trees. All 38 are PL/pgSQL
forms. Grammar rules and adjacent rule pairs do not bound the number
of longer combinations a parser might miss.

## Typed syntax

| PostgreSQL successes with typed ASTs | Previous | Current |
| --- | ---: | ---: |
| [Distinct upstream SQL slices](checkpoint.json) | 37,385 / 37,385 | 37,385 / 37,385 |
| [Direct, prepared, explained and COPY writes](grouped.json) | 38 / 48 | 48 / 48 |
| [Direct, SQL and PL/pgSQL commands](combined/results.json) | 70 / 108 | 70 / 108 |

### COPY with grouped targets

The [typed COPY subject](../../../copy-contract.md) now retains the
mutation tree for field writes and WITH commands. For example, on the
[fixture](../2026-12-22-field-targets/grouped/probe.py) below, the source
and rendered statements both stream `2`, a tab, `3` and a newline.

```sql
CREATE TYPE cell AS (x int);
CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[]);
INSERT INTO dst(id) VALUES (1);
COPY (UPDATE dst SET (c.x, a[1].x) = ROW(2, 3)
      RETURNING (c).x, (a[1]).x) TO STDOUT;
```

All 48 outputs reparse to the same typed tree. The [static comparison](../../../../scripts/check_copy_mutation_targets_cli.py)
checks all twelve COPY forms as valid with matching tables, composite
descriptors, key and privileges. All twelve fail with an empty table
list. Thirty additional COPY examples now parse. With the supplied
inputs, 16 are valid, nine invalid and five deferred. The deferred
cases include references to the target and EXCLUDED, a conditional
update and a boolean-to-integer assignment. The gate also replays
69 generated and 267 upstream COPY spellings, including raw rejections.

### Mutations in language bodies

The [108-case test](combined/README.md) crosses 16 mutations and two
read controls with six ways of using the command. All 54 direct and
SQL-function examples parse. The PL/pgSQL parser accepts all six read
controls and ten mutations. It misses all 16 writes submitted through
RETURN QUERY, plus eleven INTO STRICT forms in each of a function and
a DO block. The following is one missing example on the same tables.

```sql
CREATE FUNCTION mutation_probe() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
BEGIN
  RETURN QUERY UPDATE dst SET c = ROW(2), a = ARRAY[ROW(3)::cell]
    RETURNING (c).x, (a[1]).x;
END
$$;
```

All 70 renderings give the expected PostgreSQL behavior. Of these, 58
preserve the exact AST and twelve change only the retained source text
of a quoted SQL function. The typed body is unchanged. These are syntax
and execution checks on a fixed fixture.

## Static judgments by catalog

The compact profile decides **27,352 of 37,385 upstream statements
(73.2%)**. Each statement is checked independently. A valid judgment
can carry explicit prerequisites. For example, a role named in a
CREATE SCHEMA header must exist and the actor must be able to assume
it. A rejection can establish a missing prerequisite even if a
different server error would occur first.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Initial database](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Empty table list, previous](../2026-12-22-field-targets/supplied-statements.json) | 7,354 | 19,866 | 10,165 |
| [Empty table list, current](supplied-statements.json) | 7,484 | 19,868 | 10,033 |

The [132 changes](supplied-statements.json) affect only previous
deferrals. The other 37,253 retain their status, first diagnostic,
output columns and collations.

* The 112 [CREATE SCHEMA headers](../../../schema-creation-effects.md)
  receive conditional effects. Six PostgreSQL environments exercise
  creation, guarded skips and errors on these headers and 16 generated
  cases. A skip preserves the existing owner.
* The twenty [SELECTs](../../../stock-call-inputs.md) include eighteen
  projections with stock function resolution and two malformed argument
  lists. A supplied routine inventory can change overload selection.

### Additional SELECT inputs

The [profile comparison](select-profiles.json) uses one environment
per row. The last column counts changes that still defer when only
tables are supplied. The two malformed argument lists are already
decided in the compact profile.

| Additional inputs | Tested | New decisions | Still deferred with just tables |
| --- | ---: | ---: | ---: |
| [Closed type inventory](../../../required-cast-types.md) | 1,444 | 1,382 invalid | 1,382 |
| [Routine registry](../../../stock-call-inputs.md) | 1,239 | 1,202 invalid | 1,200 |
| [Text search inventory](../../../stock-call-inputs.md) | 152 | 151 invalid | 151 |
| [Type inventory and XML content mode](../../../stock-call-inputs.md) | 60 | 36 valid | 36 |

Across the four replays, 2,769 distinct SELECTs need those additional
inputs to receive these decisions. The checker does not automatically
combine inventories. For example, `SELECT 'a'::citext = 'A'::citext`
needs information about the type. Closing the path to the stock types
and an empty public schema proves the name absent. Listing the type
removes that proof. Operator lookup can still require more information.

The [remaining compact cases](remaining-by-node.tsv) include 4,321
SELECTs. Each code describes the first unresolved obligation.

| Most frequent diagnostic codes | Previous | Current |
| --- | ---: | ---: |
| `table_function_descriptor` | 1,241 | 1,241 |
| `function_signature` | 1,231 | 1,213 |
| `cast_type` | 1,000 | 1,000 |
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

The [generated-input replay](input-comparison.json) records 716
valid, 3,624 invalid and 1,864 deferred judgments among 6,204
nonempty scripts with an empty table list. The new decisions cover
16 schema headers. The 462 type names retain 103 valid, ten
invalid and 349 deferred judgments. Supplying an empty raw-mode
variable list gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-field-targets/README.md)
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
python3 scripts/check_copy_mutation_targets_cli.py --local-bin "$PG_BIN"
python3 scripts/check_required_types_cli.py --local-bin "$PG_BIN"
python3 scripts/check_schema_creation_effects_cli.py --local-bin "$PG_BIN"
python3 scripts/check_stock_call_inputs_cli.py --local-bin "$PG_BIN"
```

Use both parsers for the supplied SELECT inventories and syntax
comparisons. Run these commands from the repository root.

```sh
root=docs/corpus/typed-coverage-v0.37
python3 scripts/audit_select_inputs.py --baseline "$PRIOR" --report-json .lake/select-profiles.json
python3 "$root/2026-12-22-field-targets/grouped/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/grouped.json
python3 "$root/2026-12-22-copy-and-signatures/combined/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/combined.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `0f4f1617dd371c0a3e83251508eefa85d47e8041743649d72657820422b9fce4`. The warning-as-error build completed all 2,703 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 57,414 and 57,425 theorems each. The verifier matched 1,356 inputs and 1,351 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [schema effects](../../../../SQLean/SchemaCreation/Spec.lean), [cast prerequisites](../../../../SQLean/NominalContract/RequiredTypes.lean), [stock calls](../../../../SQLean/SelectContract/StockCalls.lean) and [COPY field rules](../../../../SQLean/CopyContract/FieldSpec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 659 local integration checks passed on the rebuilt parser. The first run required updates to 3 checks. The new cast check now pairs its two installed-enum controls with the two corresponding source statements. The original harness paired those results with all nine missing-type controls.
An existing call-resolution test now checks the duplicate argument refusal in both modes while retaining the original PostgreSQL undefined-column observation.
The initial definitions check now compares conditional effects on three CREATE SCHEMA headers and preserves their original server outcomes, including the duplicate public schema. Each updated check passed on the same executable. The four new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 132 compact changes matched the two independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,859 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 140 comparisons of source and rendered SQL passed, including 12 new cast, COPY, SELECT and schema checks.
