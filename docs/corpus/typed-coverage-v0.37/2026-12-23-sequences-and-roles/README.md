# PostgreSQL 16.15 identity sequences, statistics, cursors and roles

SQLean produces a typed AST for **all 37,385 accepted upstream statements**.
It also handles the 19 cases missed in the preceding comparison. A
follow-up test found **11 more accepted inputs without typed trees**.
These examples prevent a claim of full PostgreSQL 16 syntax coverage.

With only an empty table list, the checker gives a static decision for
**28,798 of 37,385** accepted upstream statements (77.0%). All 159 new
judgments describe the conditions for a named role change. Under the
initial database assumptions, 153 of those commands fail.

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

### Rechecking earlier misses

The [comparison](syntax.json) starts from the [previous SQL](../2026-12-23-object-removal/new-sql-probe.json)
and [PL/pgSQL](../2026-12-23-object-removal/new-pl-probe.json) records.
PostgreSQL 16.15 accepted all 32 original statements and all 32
renderings. Every rendering produced the same typed tree on reparse.
The [reproducer](syntax.py) checks the observed catalog fields or
returned value in a disposable database under an ordinary role.

| Accepted examples | Previously typed | Now typed |
| --- | ---: | ---: |
| [Identity sequence options](../../../identity-sequence-options.md) | 3 | 13 |
| [ALTER TABLE with SET STATISTICS](../../../mixed-alter-statistics.md) | 7 | 13 |
| [PL/pgSQL MOVE counts](../../../plpgsql-motion-counts.md) | 3 | 6 |

The default CLI catalog gives 19 positive judgments and 13 rejections.
The 13 ALTER TABLE statements require a table that the native test
creates first. The empty table list alone gives 13 positive judgments,
13 rejections and six deferred routine registrations. A PL/pgSQL
control with a local integer named `abs` fails with `42804` on PostgreSQL.

The [sequence test](identity-sequence-options.json) checks 84 cases
across integer widths, invalid values, conflicting options and lookup
dependencies. The [cursor test](plpgsql-motion-counts.json) covers 44
successful functions and 23 errors. The current parser types all 44
successful functions, up from 15. With a routine registry and schema
rights, 41 registrations succeed and three defer. The
[ALTER test](../../../../scripts/check_mixed_alter_statistics_cli.py)
also checks state transitions and rejections with an existing table.

### Confirmed gaps outside the upstream corpus

The following tests deliberately target combinations near the earlier
failures. The [ALTER test](alter-composition.json) has 12 native
successes, including two controls from the earlier set. The
[cursor test](labelled-cursor-probe.json) has 11 native successes and
two syntax errors. Across these tests and the earlier 32 cases there
are 53 distinct native successes. This selection cannot estimate the
fraction of the PostgreSQL language covered.

| Follow-up test | Accepted by PostgreSQL | Typed | Missing a typed tree |
| --- | ---: | ---: | ---: |
| ALTER TABLE combinations | 12 | 7 | 5 |
| Label-qualified PL/pgSQL cursors and controls | 11 | 5 | 6 |

```sql
CREATE TABLE t (x int, y text);
ALTER TABLE t ALTER x SET NOT NULL, ALTER y SET STORAGE MAIN;
```

Both actions work alone. In the [combined test](alter-composition.py)
PostgreSQL sets the nullability flag and the storage mode. SQLean's raw
grammar accepts the statement, but the typed parser fails in both
orders. Three more misses combine `SET NOT NULL` with `SET COMPRESSION`,
`ENABLE ROW LEVEL SECURITY` or `REPLICA IDENTITY FULL`. The seven typed
controls have a missing-table rejection in the initial catalog.

```sql
CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$
<<src>>
DECLARE
  select CURSOR FOR VALUES (10);
  n int;
BEGIN
  OPEN select;
  FETCH src.select INTO n;
  CLOSE select;
  RETURN n;
END src
$$;
```

PostgreSQL returns 10 from `SELECT p()`. SQLean types `src."select"`
but fails on the [unquoted spelling](labelled-cursor.sql). Other misses
include the cursor names `fetch` and `limit`, and references in OPEN,
CLOSE and a cursor FOR loop. Of the five [typed controls](labelled-cursor-probe.py),
four have a valid body and one defers. All five registrations defer
for the original SQL under the supplied routine registry. In the
unqualified `FETCH select` control, registration succeeds on the
rendering. Both spellings produce the same typed tree and native result.
The difference in the static judgment remains open.

## Static judgments by catalog

A positive judgment can include conditions that the caller must check.
A rejection also counts as a decision. A deferred result leaves the
question open. Each row below uses the same 37,385 accepted SQL inputs.

| Input to the checker | Positive | Rejected | Deferred |
| --- | ---: | ---: | ---: |
| [Previous parser](../2026-12-23-object-removal/README.md), `{"tables":[]}` | 8,762 | 19,877 | 8,746 |
| [Current parser](supplied-statements.json), `{"tables":[]}` | 8,921 | 19,877 | 8,587 |
| [Initial database](checkpoint.json), either parser | 9,570 | 27,815 | 0 |

Only 159 decisions changed. The [named identity rule](../../../named-identity-effects.md)
covers 78 SET ROLE and 81 SET SESSION AUTHORIZATION statements.
Name lookup comes first. PostgreSQL checks SET ROLE against the session
user and session authorization against the original login. The conditional
rule describes the success effect and error order without inventing a
session state. The [paired replay](named-identity-effects.json) uses five
identity configurations and 11 additional statements. It compares both
spellings and tests rollback and commit across 2,380 native executions.

Of the 159 new decisions, six have positive judgments and 153 are
rejected in the initial database. Among the 8,587 [remaining table-only
deferrals](remaining-by-node.tsv), that database gives 1,531 positive
judgments and 7,056 rejections. SELECT accounts for 4,311 deferrals,
including 3,371 involving function signatures, table function result
descriptors or cast types. CREATE FUNCTION accounts for another 673.

With additional catalog facts, the [operator and aggregate rule](../../../operator-drop-lookup.md)
now resolves three of nine pending cases in the earlier test of 73
removals. With a closed schema inventory it resolves all nine. The
[replay](operator-drop-lookup.json) gives 14 guarded skips and 59
rejections in the latter setup. All 73 remain deferred with only the
empty table list, so this improvement adds nothing to the 159 above.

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

The [generated replay](input-comparison.json) gains four decisions
among 6,204 nonempty scripts with an empty table list. It gives 824
positive judgments, 3,624 rejections and 1,756 deferrals. The 462 type
names retain 103 positive judgments, ten rejections and 349 deferrals.
Supplying an empty raw-mode variable list gives the same results.

## Reproduction

Use Python with psycopg 3 and PostgreSQL 16.15 binaries in `$PG_BIN`.
From the repository root, set `$PRIOR` to the [preceding executable](../2026-12-23-object-removal/README.md).
The [upstream replay](../../../../scripts/check_vendored_postgresql_cli.py)
produces the input to the statement comparison. The three syntax tests
below need the current CLI and the archived inputs.

```sh
set -eu
root=docs/corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles
current=.lake/build/bin/sqlean
export PYTHONPATH=scripts
for name in syntax alter-composition labelled-cursor-probe
do
  python3 "$root/$name.py" --binary "$current" --local-bin "$PG_BIN" \
    --report-json ".lake/$name.json"
  cmp ".lake/$name.json" "$root/$name.json"
done
python3 scripts/audit_supplied_statements.py --binary "$current" --baseline "$PRIOR" \
  --vendored-report .lake/postgresql-vendored-statements.json \
  --report-json .lake/supplied-statements.json
```

The reports include binary hashes. A different build can produce the
same judgments with a different binary hash. The five additional
integration checks are listed in the [workflow](../../../../.github/workflows/ci.yml).

## Verification

The local worktree based on `3bbe0db7` produced parser SHA-256 `29f92c51c6f3e1be97aebe9937e118f74d0258a8241a9144c7adc671eaf54081`. The warning-as-error build completed all 2,797 jobs. Both Lean test suites, 1,577 Python tests and 89 fixture and review checks passed. The four entry point audits checked between 58,536 and 58,547 theorems each. The verifier matched 1,403 inputs and 1,398 compiled artifacts.

The [trust audit](../../../../scripts/check_lean_trust.py) checks the compiled entry points and their dependencies. This pass covers the [role changes](../../../../SQLean/SessionGucContract/Spec.lean), [identity sequences](../../../../SQLean/DDLContract/StorageProperties.lean) and [operator lookups](../../../../SQLean/OperatorObjectContract/Spec.lean) described above.

All 684 local integration checks passed on the rebuilt parser. Seven checks passed on rerun after test updates. Two table checks now expect an explicit schema condition on identity sequences. The registration fields were unchanged. One operator check supplies the full schema inventory and checks deferral without it. Four settings checks now verify the conditional role effects. The separate prerequisites check also needed an update before its successful workflow replay. All reruns used the same parser binary. All five new checks also ran against the preceding parser. The recheck of earlier syntax misses produced identical reports twice. Independent repeats of each follow-up probe reproduced all 11 new misses.

For each parser, replaying the 37,385 statements in source order and hash order gave identical statuses, diagnostic codes, output columns and collations. The 159 changes with an explicit empty table list matched the independently enumerated set of named role and session authorization assignments. All 20 fresh report digests matched. Regenerating the checkpoint and both indexes reproduced all three files byte for byte.

The replay preserved 21,247 cumulative statement records and 13,253 earlier SELECT decisions and descriptors. All 3,284 scalar and 5,514 row cases matched the preceding checkpoint. Cleanup removed 15,376 ignored Lean intermediates including compiled modules and build traces. Temporary parser copies were also removed. The follow-up scan found no intermediates. All four retained executable hashes matched. After cleanup, 252 typed smoke checks and 212 additional parser checks passed. The latter include 12 new checks on identity sequences, role changes, statistics and cursor motion.
