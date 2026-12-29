# PostgreSQL 16.15 relation commands and name resolution

The [frozen survey](literal-contexts.tsv) contains 11,026 typed statement
occurrences from 8,891 raw-accepted scripts. Of the [246 previously open
occurrences](../2026-12-27-routine-analysis/open-statements.json), 86 now
have all their required checks in both initial profiles. The [160 still
open](open-statements.json) span 23 AST kinds.

The [change index](literal-contexts-changes.tsv) contains 130 new outer
verdicts. A single occurrence can need a verdict in both profiles.
Of the 59 fresh decisions, 10 succeed and 49 reject the command.
Of the 71 explicit decisions, 21 succeed and 50 reject it. The replay
preserves all earlier verdicts and first diagnostics.

| PostgreSQL comparison | Occurrences | New fresh verdicts | New explicit verdicts | Direct CLI checks |
|---|---:|---:|---:|---:|
| [Table creation](stock-table-analysis.json) | 15 | 11 | 15 | 104 |
| [Relation changes](stock-relation-analysis.json) | 19 | 14 | 19 | 152 |
| [Maintenance](stock-maintenance-analysis.json) | 12 | 12 | 2 | 144 |
| [Target lookup and related commands](stock-target-analysis.json) | 40 | 22 | 35 | 228 |
| **Total** | **86** | **59** | **71** | **628** |

Each comparison checks source and canonical spellings against a private
PostgreSQL 16.15 cluster. The direct checks exercise the contract and
checked modes separately. The four drivers also replay the input with a
richer supplied environment, retaining the previous results there.

## Where the first error occurs

[Table analysis](../../../../SQLean/InitialCatalog/TableAnalysis.lean)
distinguishes a missing creation schema from an invalid column or key.
For example, an unnamed primary key and an identical unnamed unique key
on the same column can share one index. Successful declarations project
the resulting columns, primary key and inheritance link where applicable.
Allocation of physical OIDs and storage remains external.

[Relation changes](../../../../SQLean/InitialCatalog/RelationAnalysis.lean)
check the database name before a guarded absence. For example,
`ALTER TABLE IF EXISTS elsewhere.public.vacant SET LOGGED` fails with
`0A000` in database `postgres`. A missing schema in the current database
can instead permit a skip. The check distinguishes protected system
tables and indexes from objects of the wrong kind.

[Target analysis](../../../../SQLean/InitialCatalog/TargetAnalysis.lean)
tracks the lookup required by each command. In a backend with no
temporary namespace, `GRANT SELECT ON pg_temp.t TO PUBLIC` reports
`3F000`, while a cursor query reading the same name reports `42P01`.
`DROP INDEX IF EXISTS pg_temp.idx` succeeds without a catalog edit.
The [native test](../../../../scripts/check_stock_target_analysis_cli.py)
also creates a temporary table and confirms that the grant and cursor
then succeed. It checks installation of a DELETE rule on `pg_settings`
and verifies the inferred parameter types of a prepared statement.

[Maintenance analysis](../../../../SQLean/InitialCatalog/MaintenanceAnalysis.lean)
checks CLUSTER, REINDEX and ANALYZE. In an empty public schema,
`REINDEX SCHEMA public` succeeds at top level. Running it inside an
explicit transaction fails with `25001`. The comparison checks both
transaction contexts and the selected CLUSTER index marker.

## Profile boundaries

Each statement starts from the same snapshot. The fresh profile uses the
initial database. An explicit empty table list can receive a conditional
answer when the relevant stock assumptions are recorded. These include
the default search path, bootstrap privileges, no prior application DDL
and no initialized temporary namespace. A supplied table list by itself
cannot establish those facts. The [public parser](../../../../Main.lean)
preserves earlier catalog prerequisites and records the original
diagnostic under `priorDiagnostic` or `snapshotObligation`.

The transaction premise is command-specific. LOCK runs as a standalone
statement, while DECLARE uses an open transaction. A supplied application
catalog can describe a different state, including a foreign server.
For that reason the two profiles can legitimately disagree. Only a
previously open profile is refined.

| Profile | Outer valid | Outer invalid | Outer open | Body valid | Body invalid | Body open |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 4,572 | 6,398 | 56 | 143 | 34 | 8 |
| Explicit | 5,143 | 5,816 | 67 | 116 | 27 | 8 |

The [unresolved outer and body checks](literal-contexts-deferred.tsv)
cover 75 occurrences needing a statement verdict and eight needing a
body verdict. [Invocation checks](literal-contexts-stages.tsv) alone
remain for 77 other occurrences, including 39 dynamic SQL cases and 29
polymorphic invocations. This survey measures a fixed input population.
It does not establish total coverage of the PostgreSQL language.

## Reproduction

The [verification record](verification.json) identifies the executables,
test sources and report hashes. From the repository root, set `PG_BIN` to
the pinned PostgreSQL 16.15 binary directory and `PRIOR` to the preceding
parser. Use the built parser and the CI Python environment.

```sh
for group in table relation maintenance target
do
  python3 "scripts/check_stock_${group}_analysis_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/stock-${group}-analysis.json"
done
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" \
  --inventory docs/corpus/typed-coverage-v0.37/2026-12-27-routine-analysis/literal-contexts.tsv \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --changes .lake/literal-contexts-changes.tsv \
  --report-json .lake/literal-contexts.json
python3 scripts/index_open_literal_contexts.py --replay-dir .lake --report-json .lake/open-statements.json
```
