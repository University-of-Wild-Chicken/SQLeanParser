# PostgreSQL 16.15 procedural writes and role creation

The public parser now builds typed trees for all 108 accepted
statements in the [combined mutation comparison](combined/README.md).
The last checkpoint missed 38 of them. All 38 were PL/pgSQL commands
that returned rows or assigned them with INTO STRICT.

## Typed syntax

| Input population | Previous | Current |
| --- | ---: | ---: |
| [Upstream SQL accepted by PostgreSQL](checkpoint.json) | 37,385 / 37,385 | 37,385 / 37,385 |
| Direct mutations, SQL functions and read controls | 54 / 54 | 54 / 54 |
| PL/pgSQL RETURN QUERY | 2 / 18 | 18 / 18 |
| PL/pgSQL function INTO STRICT | 7 / 18 | 18 / 18 |
| DO block INTO STRICT | 7 / 18 | 18 / 18 |

The [parser](../../../plpgsql-mutation-forms.md) retains the mutation
tree, RETURNING list and destination. For example, this previously
missed function returns the updated values through RETURN QUERY.

```sql
CREATE FUNCTION mutation_probe() RETURNS TABLE (vx int, vy int)
LANGUAGE plpgsql AS $$
BEGIN
  RETURN QUERY UPDATE dst SET c = ROW(2), a = ARRAY[ROW(3)::cell]
    RETURNING (c).x, (a[1]).x;
END
$$;
```

The [body checker](../../../plpgsql-mutation-rows.md) accepts 48 writes
with matching target tables and composite descriptors. With an empty
table list it rejects all 48, including 44 new missing-target decisions.
The native tests also cover 32 result or descriptor mismatches. In
16 further tests PostgreSQL raises `P0003` when strict assignment
receives too many rows. The static result does not guarantee a
particular number of affected rows. Checking the body of a function
leaves its registration in the caller's catalog as a separate question.

### A remaining syntax gap

A [separate 54-case comparison](loops/README.md) places 18 commands in
standalone SQL, RETURN QUERY and a record loop. PostgreSQL executes
all 54. Typed coverage rose from 26 to 42. The loop still misses
twelve writes to fields and array elements, split evenly between
UPDATE and ON CONFLICT DO UPDATE. For instance, the parser stops at
the field selection in the following PL/pgSQL loop.

```sql
FOR r IN UPDATE dst SET c.x = 2, a[1].x = 3
           RETURNING (c).x AS x, (a[1]).x AS y
LOOP
  vx := r.x;
  vy := r.y;
  RETURN NEXT;
END LOOP;
```

The [raw observations](loops/results.json) include all successful
controls. This comparison shares some forms with the 108-case test.
The two totals should be read separately.

## Static judgments by catalog

With only `{"tables":[]}`, the checker decides **27,579 of 37,385
accepted upstream statements (73.8%)**. A decision may depend on
explicit prerequisites. A known failure can also exclude success
without determining which error a live server will raise first.

| Catalog | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Initial PostgreSQL 16.15 database | 9,570 | 27,815 | 0 |
| Empty table list, previous parser | 7,484 | 19,868 | 10,033 |
| Empty table list, current parser | 7,705 | 19,874 | 9,806 |

The [paired replay](supplied-statements.json) records 227 new decisions.
The other 37,158 statements preserve status, diagnostic code, output
columns and collations. Every statement starts from the same fixed
catalog. In particular an object created by an earlier statement is
absent from a fresh database. An invalid judgment in that database
can still be a well-formed SQL statement.

* [Role creation](../../../role-creation.md) accounts for 220 conditional
  effects and four reserved names. The 220 need a free name and a
  suitably authorized creator. If the caller supplies the initial role
  names, 230 unguarded drops can also be excluded. These drops remain
  deferred with only the empty table list.
* [Recursive queries](../../../required-calls.md) account for three
  decisions. A forward reference to a VALUES query succeeds. Mutual
  recursion and a recursive COUNT(*) fail in the checked forms.
* With a [separately supplied routine registry](select-profiles.json),
  600 of 702 SELECTs change from deferred to invalid. These 600 remain
  deferred with an empty table list alone and are excluded from the
  227 changes above.

The [remaining cases](remaining-by-node.tsv) include 4,318 SELECTs.
This table groups the five most frequent outstanding diagnostics by
the first missing input reported by the checker.

| First diagnostic | Previous | Current |
| --- | ---: | ---: |
| `table_function_descriptor` | 1,241 | 1,241 |
| `function_signature` | 1,213 | 1,213 |
| `cast_type` | 1,000 | 1,000 |
| `type_catalog_missing` | 523 | 523 |
| `role.catalog` | 724 | 500 |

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

The [generated-input replay](input-comparison.json) records 717
valid, 3,624 invalid and 1,863 deferred judgments among 6,204
nonempty scripts with an empty table list. CREATE GROUP now carries a
conditional effect. The 462 type names retain 103 valid, ten invalid
and 349 deferred judgments. Supplying an empty raw-mode variable list
gives the same decisions.

## Reproduction

Use the [preceding checkpoint](../2026-12-22-copy-and-signatures/README.md)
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
python3 scripts/check_plpgsql_mutation_forms_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_mutation_rows_cli.py --local-bin "$PG_BIN"
python3 scripts/check_role_creation_effects_cli.py --local-bin "$PG_BIN"
python3 scripts/check_required_calls_cli.py --local-bin "$PG_BIN"
```

Use both parsers for the routine lookup and syntax comparisons.
Run these commands from the repository root.

```sh
root=docs/corpus/typed-coverage-v0.37
python3 scripts/audit_select_inputs.py --required-calls --baseline "$PRIOR" --report-json .lake/select-profiles.json
python3 "$root/2026-12-22-procedural-mutations/combined/probe.py" --prior "$PRIOR" --first .lake/build/bin/sqlean --local-bin "$PG_BIN" --output .lake/combined.json
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `30cb70df0792582e410b31be6597b81e5c0819eebe1b4cf610ad5f9c10045215`. The warning-as-error build completed all 2,723 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 57,619 and 57,630 theorems each. The verifier matched 1,366 inputs and 1,361 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [role effects](../../../../SQLean/RoleContract/Creation.lean), [routine lookup](../../../../SQLean/SelectContract/RequiredCalls.lean) and [procedural writes](../../../../SQLean/PLMutationRows/Spec.lean). [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 663 local integration checks passed on the rebuilt parser. The four new comparison scripts also reproduced the preceding parser's results.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 227 compact changes matched the two independently enumerated input sets. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 14,969 ignored Lean intermediates. The temporary build tree and parser copies were removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 152 comparisons of source and rendered SQL passed, including 12 new role, recursive query and procedural checks.
