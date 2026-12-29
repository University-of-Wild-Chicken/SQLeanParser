# PostgreSQL 16.15 object removal and type lookup

All **37,385** upstream statements accepted by PostgreSQL still produce
typed trees. With an empty table list as the only catalog input, the
checker now decides **28,639** of them (76.6%). The 388 new judgments
describe the conditions under which a DROP succeeds. A concrete outcome
can change with the schema, privileges or dependency graph.

## Typed syntax

| Population | Evidence | Limit |
| --- | --- | --- |
| [125 SQL statement families](postgresql-typed-families.json) | 124 have typed examples | PostgreSQL always rejects CREATE ASSERTION |
| [3,284 SQL grammar productions](typed-production-incidence.json) | 3,273 occur on typed, accepted inputs | Ten occur only on rejected inputs and one cannot arise from SQL text |
| [20,985 reachable adjacent rule pairs](pair-boundary.json) | 19,624 occur on accepted inputs | 1,361 occur only on rejected inputs in these tests |
| [37,807 distinct SQL slices](checkpoint.json) from 286 upstream files | All 37,385 accepted slices have typed ASTs | Of the 422 native rejections, 393 fail the grammar check and 29 have typed rejection contracts |
| [250 PL/pgSQL grammar alternatives](../../../../fixtures/plpgsql_grammar/README.md) | Compiler probes enter every alternative and complete 244 | Six actions always report syntax errors |

The unreachable SQL production requires `WITH_LA` in a position where
neither `TIME` nor `ORDINALITY` can follow. The [lexer](../../../../SQLean/PostgresGrammar/Lexer.lean)
assumes UTF-8 and `standard_conforming_strings=on`. A successful
[Lean grammar derivation](../../../../fixtures/postgresql_grammar/README.md)
certifies the supplied token sequence. The interpreter can exhaust its
fuel. [Pair coverage](../../../production-pair-boundary.md) leaves
longer paths, literal values, arbitrary nesting and combinations of
embedded language actions open.

PostgreSQL accepted all 37,385 rendered statements with the same
top-level node type. It returned equal raw trees for 34,147. The
[3,238 differences](rendering-differences.json) fall into 18 groups.
Of these, 1,523 differ only by explicit ascending order and 454 only
by comma list versus CROSS JOIN representation. Tree comparison alone
cannot establish behavioral equivalence.

### Confirmed gaps outside the upstream corpus

The [SQL probe](new-sql-probe.json) and [PL/pgSQL probe](new-pl-probe.json)
found **19 accepted examples without typed trees**. Both PostgreSQL
16.15 and SQLean's raw SQL grammar accepted all 32 positive examples.
The probes deliberately vary suspected problem cases. Their pass rate
cannot estimate how often users will encounter a failure.

| Positive examples | PostgreSQL executed | SQLean typed | Missing typed tree |
| --- | ---: | ---: | ---: |
| CREATE TABLE identity options | 13 | 3 | 10 |
| ALTER TABLE actions | 13 | 7 | 6 |
| PL/pgSQL MOVE counts | 6 | 3 | 3 |
| Total | 32 | 13 | 19 |

The following two SQL examples run independently in a fresh database.

```sql
CREATE TABLE t (x integer GENERATED ALWAYS AS IDENTITY (SEQUENCE NAME t_s));
```

PostgreSQL creates the sequence `public.t_s`. The [typed parser](../../../../SQLean/AdvancedParser.lean)
handles START, INCREMENT and CYCLE here. It expects INCREMENT at the
start of SEQUENCE NAME. Other failures include MINVALUE, MAXVALUE,
CACHE and persistence options. The [source grammar](../../../../fixtures/postgresql_grammar/source/src/backend/parser/gram.y)
uses a more general sequence option list.

```sql
CREATE TABLE t (x int GENERATED ALWAYS AS IDENTITY, y int);
ALTER TABLE t ALTER x DROP IDENTITY, ALTER y SET STATISTICS 5;
```

SQLean types either action alone. It fails to type the combined statement
in either order. PostgreSQL removes the identity and sets the statistics
target to five. The probe checks both fields in `pg_attribute` after
execution.

```sql
CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$
DECLARE c CURSOR FOR VALUES (10), (20);
        n int;
BEGIN
  OPEN c;
  MOVE abs(-1) FROM c;
  FETCH c INTO n;
  CLOSE c;
  RETURN n;
END $$;
```

On PostgreSQL, `SELECT p()` returns 20. SQLean's `plCursorMotion` only
tries a count without a direction when the first token is a number,
a sign or an opening parenthesis. The call above, a CASE expression
and a cast from a string all fail to type. Adding FORWARD or parentheses
around the call succeeds. A seventh probe declares a local integer
named `abs`. PostgreSQL then treats it as a cursor name and rejects
the definition with `42804`. This negative control shows why the
[PL/pgSQL compiler](../../../../fixtures/plpgsql_grammar/pl_gram.y)
also needs the local namespace to distinguish the two forms.

The [SQL reproducer](new-sql-probe.py) checks catalog changes after each
command. The [procedural reproducer](new-pl-probe.py) checks creation
and invocation as an ordinary role with body checking enabled. Both
reparse every successful rendering and repeat the native observation.

## Static judgments by catalog

These counts refer to the same 37,385 accepted SQL slices. A positive
judgment can carry prerequisites that the caller still needs to supply.
A rejection counts as a decision. A deferral leaves the question open.

| Input to the checker | Positive | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| [Previous parser](../2026-12-23-destinations/README.md), `{"tables":[]}` | 8,374 | 19,877 | 9,134 |
| [Current parser](supplied-statements.json), `{"tables":[]}` | 8,762 | 19,877 | 8,746 |
| [Initial database](checkpoint.json), either parser | 9,570 | 27,815 | 0 |

The initial database fixes the installed objects and permissions.
Of the 388 new conditional decisions, 42 have positive judgments in
that database and 346 are rejected. Among the remaining 8,746 table-only
deferrals the initial database gives 1,537 positive judgments and 7,209
rejections. A missing object at creation can settle the outer statement
while leaving its function body unresolved.

### What changed for DROP

The preceding parser deferred 392 commands on `object_drop.catalog`.

* [379 conditional deletion effects](../../../object-removal-effects.md)
  cover 16 catalogs. Each records the ordered names and the conditions
  for skipping, authorizing and deleting objects. The successor catalog
  remains unspecified until lookup and the dependency graph justify it.
* [Nine guarded drops](../../../closed-drop.md) have absent relation or
  attachment targets. An absent schema or an accessible schema permits a
  skip. A schema that denies USAGE can instead produce `42501`.
* Four still defer on this diagnostic. Two mention `pg_description`,
  one names `public.pg_attrdef` and one names `pg_temp.stats_ext_temp`.

The [object removal test](../../../../scripts/check_object_removal_effects_cli.py)
runs both spellings of each command. With missing targets, 33 skip,
271 encounter an undefined object and 75 a missing schema. The test
also checks 347 live deletions and 347 authorization failures. It omits
installation of 32 extensions in the live setups. Twelve controls include
the preinstalled PL/pgSQL extension. Together these give 2,170 native
executions. The [qualified DROP test](../../../../scripts/check_qualified_drop_cli.py)
records 68 skips and 28 permission errors in 96 executions.

The [closed type test](../../../closed-type-drop.md) gives concrete
outcomes for a subset of the 379 commands. With `pg_catalog` and `public`
closed and accessible, 125 DROP TYPE or DROP DOMAIN commands fail with
`42704` and two skip. Adding `no_such_schema` and `testns` with USAGE
gives 126 rejections and four skips. The last of 131 commands names
`_comptype`, which can denote a generated array. These comparisons
include 524 executions across the two setups and both spellings.

### Which deferred statements depend on the catalog?

The [remaining 8,746 cases](remaining-by-node.tsv) span 94 statement
types. They include 4,311 SELECTs, 673 routine declarations, 343 table
creations, 299 DefineStmt commands, 252 variable settings and 224
DropStmt commands. In 3,371 SELECTs the first obstacle is a table
function descriptor, function signature or cast type.

The [catalog comparison](catalogs.json) holds the **previous 9,134**
deferrals fixed to measure the change under four additional sets of
facts. The registry has no definitions in `public`. The type inventory
closes `pg_catalog` and `public` with no extra enums or relations.
The final profile provides `public` and `pg_temp` with creation rights.

| Additional facts | Positive | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| Routine registry | 4 | 2,655 | 6,475 |
| Type catalog | 2 | 1,621 | 7,511 |
| Routine registry and type catalog | 3 | 4,015 | 5,116 |
| Namespaces, creation rights and routine registry | 427 | 114 | 8,593 |

Each profile containing the type catalog gains the same 127 concrete
decisions. At least one of the four profiles now decides 4,641 distinct
inputs, up from 4,514. Among the **current 8,746** deferrals the four
profiles decide 4,514 distinct cases and leave 4,232 open in every
profile, including 464 SELECTs. No case received conflicting decisions
in those four runs. These totals describe overlapping experiments.

### The 224 remaining DropStmt commands

Three tests supply inventories from a fresh PostgreSQL cluster. They
cover disjoint subsets of the same 224 deferred commands. Each test
checks source and rendered SQL under both the bootstrap role and an
ordinary role. The two roles yielded the same results in these setups.

| Test | Commands | Skipped | Rejected | Deferred |
| --- | ---: | ---: | ---: | ---: |
| [Routine, signature and object lookup](lookup.json) | 135 | 6 | 127 | 2 |
| [Casts and transforms](conversions.json) | 16 | 6 | 8 | 2 |
| [Operators, aggregates, classes and families](operators.json) | 73 | 8 | 56 | 9 |
| Per role | 224 | 20 | 191 | 13 |

Every concrete decision matches the native SQLSTATE. The 13 deferrals
include two lookups in `pg_temp`, two qualified casts, six aggregates
and three operators. The tests use different inventories from those in
the four-profile comparison.

For example, PostgreSQL skips the following command when the schema is
absent.

```sql
DROP CAST IF EXISTS (INTEGER AS no_such_schema.bar);
```

If the schema exists and denies access, PostgreSQL reports `42501`.
After a USAGE grant it skips the command again. With access established
the checker resolves both qualified casts and decides all 16 conversion
commands.

## SQL and PL/pgSQL bodies

The [SQL replay](../../../../scripts/check_sql_source_bodies.py) gives
431 typed bodies and three declarations without ordinary body trees.
PostgreSQL rejects two malformed SQL bodies with `42601` and one
two-string definition with `42P13` when validation is enabled. The
[PL/pgSQL replay](../../../../scripts/check_plpgsql_source_bodies.py)
gives 583 ordinary programs and two typed compiler rejections. The SQL
cohort includes two client expansions. The PL/pgSQL cohort counts direct
programs and excludes two separately tested client templates.

| [Body judgments](supplied-bodies.json) | Positive | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| 434 SQL declarations, initial database | 163 | 181 | 90 |
| 585 direct PL/pgSQL definitions and blocks, initial database | 311 | 226 | 48 |
| 434 SQL declarations, [empty table list](explicit-sql-replay.json) | 251 | 85 | 98 |
| 585 direct PL/pgSQL definitions and blocks, empty table list | 219 | 162 | 204 |

The body judgments are unchanged. The [initial database index](open-obligations.tsv)
lists 90 polymorphic SQL definitions at 86 distinct texts. The body can
depend on the argument types at invocation. Across [678 concrete calls](sql-polymorphic-families.json)
at those locations, 621 succeeded and 57 failed. The 48 PL/pgSQL
occurrences have missing dependencies, with 45 undefined objects and
three missing schemas. Those errors occur while creating 41 routines
or compiling seven inline blocks. They leave the behavior with those
dependencies present open. Body counts overlap the outer statements.

## Generated inputs

The separate [generated replay](input-comparison.json) gains 39 decisions
among 6,204 nonempty scripts with an empty table list. It now gives 820
positive judgments, 3,624 rejections and 1,760 deferrals. The 462 type
names retain 103 positive judgments, ten rejections and 349 deferrals.
Supplying an empty raw-mode variable list gives the same results.

## Reproduction

Run from the repository root with Python, psycopg 3 and the local
PostgreSQL 16.15 binaries in `$PG_BIN`. Set `$PRIOR` to the
[preceding binary](../2026-12-23-destinations/README.md) and use the
vendored report generated by [the upstream replay](../../../../scripts/check_vendored_postgresql_cli.py).
The [catalog comparison](catalogs.py) checks both binary hashes. The
[lookup](lookup.py), [conversion](conversions.py) and [operator](operators.py)
tests pin their own source and rendering pairs.

```sh
set -eu
root=docs/corpus/typed-coverage-v0.37/2026-12-23-object-removal
current=.lake/build/bin/sqlean
rows=.lake/postgresql-vendored-statements.json
python3 scripts/audit_supplied_statements.py --binary "$current" --baseline "$PRIOR" \
  --vendored-report "$rows" --report-json .lake/supplied-statements.json
python3 "$root/catalogs.py" --binary "$current" --prior "$PRIOR" --workers 2 \
  --vendored-report "$rows" --report-json .lake/catalogs.json
for test in lookup conversions operators new-sql-probe new-pl-probe
do
  python3 "$root/$test.py" --binary "$current" --local-bin "$PG_BIN" \
    --vendored-report "$rows" --report-json ".lake/$test.json"
done
for test in object_removal_effects qualified_drop closed_type_drop
do
  python3 "scripts/check_${test}_cli.py" --binary "$PRIOR" --local-bin "$PG_BIN" --baseline
  python3 "scripts/check_${test}_cli.py" --binary "$current" --local-bin "$PG_BIN"
done
```

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `8b5e4743d2d14acb7b3f9f0bcc3e023e763f399b9c78f7b94cadde3eccaf7867`. The warning-as-error build completed all 2,795 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 58,454 and 58,465 theorems each. The verifier matched 1,402 inputs and 1,397 compiled artifacts.

The [import audit](../../../../scripts/check_lean_trust.py) checks the dependencies of the [deletion effect](../../../../SQLean/ObjectDropContract/Effect.lean), [type lookup](../../../../SQLean/ObjectDropContract/Nominal.lean) and [relation lookup](../../../../SQLean/ClosedDrop/Spec.lean) specifications. [Negative tests](../../../../scripts/test_lean_trust.py) exercise the import restrictions.

All 679 local integration checks passed on the rebuilt parser. Two tests initially expected deferral for three DROP controls with an explicit empty table list. The corrected checks require the exact kind, catalog, target and absence policy of the conditional effect, preserve the native initial database comparisons and passed on the same binary. The three new integration checks also reproduced the preceding parser's results. Three runs of each additional syntax probe produced byte-identical reports, including the 19 known gaps.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 388 changes with an explicit empty table list matched the independently enumerated set of object removal and qualified lookup cases. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 15,365 ignored Lean intermediates, the temporary build tree and parser copies. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 200 additional parser checks passed, including 12 new object removal and type inventory checks.
