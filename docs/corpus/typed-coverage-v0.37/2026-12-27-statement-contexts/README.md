# PostgreSQL 16.15 statement contexts

Both initial catalog profiles now decide **all 5,239 raw-accepted texts**
in the [additional statement survey](additional-comparison.json).
The [49 previously open texts](../2026-12-27-catalog-rules/additional-comparison.tsv)
gained 58 static judgments. Nine texts needed a judgment in both profiles.
The [resolved index](resolved.tsv) records the previous diagnostics,
the new decisions and the hashes of both reports for each text.

## What changed

| Rule | Distinct texts | Fresh valid | Fresh invalid | Explicit valid | Explicit invalid |
|---|---:|---:|---:|---:|---:|
| [Queries and expressions](../../../../SQLean/InitialCatalog/ContextQueries.lean) | 20 | 1 | 3 | 6 | 13 |
| [Routine lookup and registration](../../../../SQLean/InitialCatalog/ContextRoutines.lean) | 13 | 1 | 4 | 3 | 10 |
| [Replication, extensions and session settings](../../../../SQLean/InitialCatalog/ContextSession.lean) | 8 | 3 | 1 | 2 | 3 |
| [Prepared statements and utility commands](../../../../SQLean/InitialCatalog/ContextCommands.lean) | 8 | 0 | 1 | 3 | 4 |
| **Total** | **49** | **5** | **9** | **14** | **30** |

The [native comparison](initial-statement-contexts.json) covers all 49
source and canonical pairs. The [driver](../../../../scripts/check_initial_statement_contexts_cli.py)
runs each spelling in an isolated transaction on PostgreSQL 16.15, checks
the first SQLSTATE or output columns, and exercises the two assurance
levels 232 times. It also checks that previous decisions and results with
a supplied application table stay unchanged.

For example, PostgreSQL infers a single integer parameter for
`PREPARE repeat_arg AS SELECT $1::int, $1::text`. The test checks its type
and both outputs when called with 17. A missing prepared statement in
`EXPLAIN CREATE TABLE AS EXECUTE` fails with `26000` before the argument
can divide by zero. The session checks include a PL/pgSQL exception
handler that catches `22023` and leaves `effective_io_concurrency` at 1.
Other checks inspect serial sequences and the registered internal handler.

## Scope of the decisions

The [survey](../../../../scripts/audit_additional_statement_inputs.py)
finds 5,557 distinct strings in 243 test drivers. PostgreSQL's raw parser
accepted 5,239. All have typed trees. Of the 318 excluded strings, SQLean
rejected 245 at the grammar level, reported three as typed-unavailable and
refuted the other 70 after building typed trees.

| Catalog profile | Valid | Invalid | Unsupported | Body valid | Body invalid | Body unsupported |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 1,237 | 4,002 | 0 | 55 | 36 | 0 |
| Explicit empty tables | 1,710 | 3,529 | 0 | 46 | 35 | 0 |

Fresh omits the schema argument. Explicit supplies `{"tables":[]}`.
The new rules state their additional stock catalog and session assumptions
and keep the original prerequisite in the report. A separate body decision
can depend on a binding or first use. The table counts only the separate
body checks that each profile emitted. The [open index](additional-comparison.tsv)
has no remaining rows for this survey.

## Wider search for unsupported statements

The [new survey](../../../../scripts/audit_cli_literal_contexts.py) collects
ordinary Python string literals beginning with a SQL command in
`check_*.py` and excludes the two earlier catalog inventories by whole
string. The [inventory](literal-contexts.tsv) has 11,455 strings from
806 drivers. It includes setup commands and template fragments. For
example, a literal `%s` is sent unchanged to the raw parser. No driver
substitution, setup or execution occurs. Statements within a script use
the same starting snapshot independently.

For the fresh profile, 163 of the 217 occurrences deferred for
`system_catalog_snapshot` come from strings containing literal `%s`
markers. A test driver may supply parameters when it runs the original
test. Those values are absent here.

PostgreSQL accepted 8,891 scripts, including 695 with multiple statements.
SQLean produced typed ASTs for 8,890 scripts and **11,025 of 11,026
statement occurrences**. The remaining script is `SELECT $0::int`.
PostgreSQL accepts its raw syntax and reports `42P02` during analysis.
SQLean currently rejects the parameter at the typed parsing stage.

| Profile | Valid | Invalid | Unsupported | Body valid | Body invalid | Body unsupported |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 4,470 | 6,107 | 448 | 135 | 24 | 26 |
| Explicit empty tables | 5,013 | 5,603 | 409 | 69 | 18 | 56 |

Across profiles, 597 typed occurrences need an outer judgment and 71
need a body judgment. Fourteen need both. The [open index](literal-contexts-deferred.tsv)
therefore contains 654 typed occurrences in 641 scripts plus the single
syntax gap. Ordinals start at one within each script. Zero marks a
script that could not be typed.

The [additional checks](literal-contexts-stages.tsv) record 116 unresolved
inline compilation or invocation judgments on 85 occurrences. Forty
of those occurrences have both outer and body checks settled wherever
reported. Counting each script and ordinal once across all stages leaves
**694 typed occurrences** with some open judgment. The [full summary](literal-contexts.json)
gives the counts by profile and diagnostic. These figures describe the
literal inventory and cannot measure the fraction of PostgreSQL syntax
covered.

## Verification and reproduction

The [verification record](verification.json) identifies the local build,
source hashes, checks and PostgreSQL revision. Both the fresh and
[explicit empty-table replay](supplied-statements.json) retain the results
for 37,385 raw-accepted upstream statements. The [fixed catalog](catalog-comparison.json)
and [utility controls](utility-coverage.json) retain their previous
decisions. Different surveys can contain the same statements.

From the repository root, set `PG_BIN` to the PostgreSQL 16.15 binary
directory and `PRIOR` to the previous parser identified in the record.

```sh
python3 scripts/check_initial_statement_contexts_cli.py \
  --local-bin "$PG_BIN" --report-json .lake/initial-statement-contexts.json
python3 scripts/audit_additional_statement_inputs.py \
  --local-bin "$PG_BIN" --prior-binary "$PRIOR" \
  --report-json .lake/additional-comparison.json \
  --index .lake/additional-comparison.tsv --resolved-index .lake/resolved.tsv
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --inventory docs/corpus/typed-coverage-v0.37/2026-12-27-statement-contexts/literal-contexts.tsv \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --report-json .lake/literal-contexts.json
```
