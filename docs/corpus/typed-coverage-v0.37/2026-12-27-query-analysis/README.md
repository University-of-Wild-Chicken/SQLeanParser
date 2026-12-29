# PostgreSQL 16.15 query analysis

All **134 previously open queries** in the [literal inventory](literal-contexts.tsv)
now have a static decision in both starting catalogs. PostgreSQL's Parse and
Describe steps returned output descriptors for 56 and errors for 78.
Every new decision matched the first SQLSTATE or the ordered output names
and type OIDs for both the original and canonical SQL. The comparison
did not execute the queries.

Across the 11,026 typed statement occurrences in the survey, **340
occurrences still have an open check**, down from
[474 in the previous replay](../2026-12-27-parameters-and-catalog/README.md).
The [open statements](open-statements.json) include their SQL, AST kinds,
test drivers and the specific checks remaining in each catalog profile.

## How the checks work

The [Lean judgment](../../../../SQLean/InitialCatalog/QueryAnalysis.lean)
uses the earlier diagnostic to select applicable rules. A certificate
connects the query AST to the rule and the resulting descriptor or error.
It also establishes that two certificates for the same obligation agree.
The [public parser](../../../../Main.lean) preserves existing judgments and
reports the additional catalog assumptions with each new decision.

| Rule | Fresh decisions | Explicit decisions |
|---|---:|---:|
| [Registry inputs and casts](../../../../SQLean/InitialCatalog/RegistryInputs.lean) | 32 | 29 |
| [Stock calls](../../../../SQLean/InitialCatalog/StockCalls.lean) | 33 | 31 |
| [Grouping and aggregate resolution](../../../../SQLean/InitialCatalog/GroupedInputs.lean) | 1 | 26 |
| [Expressions, bindings and ranges](../../../../SQLean/InitialCatalog/ExpressionInputs.lean) | 28 | 36 |
| **Total** | **94** | **122** |

The 216 new judgments cover 82 occurrences in both profiles, 12 only in
the fresh profile and 40 only with explicit empty tables. The
[comparison](stock-query-analysis.json) also checks that 52 earlier
judgments and all 134 reports with a supplied application table are
unchanged. The [regression driver](../../../../scripts/check_stock_query_analysis_cli.py)
uses the [previously recorded observations](../2026-12-27-parameters-and-catalog/remaining-queries.json)
and rechecks each spelling against a private PostgreSQL 16.15 server. It
performs 864 direct checks through the contract and checked CLI modes.

For example, the rules now distinguish these analysis steps.

* A CTE named `t` can bind a table reference. It does not install a
  relation for `'t'::regclass`. A bare string cast to regclass performs
  lookup during analysis. A cast from an already typed text expression
  can defer that conversion until execution.
* PostgreSQL resolves `f1(ROW(1,2))` to the first anonymous record field.
  Calling a schema-qualified routine follows a different lookup path.
* `AVG(NULL)` has ambiguous stock overloads and reports `42725`.
  For the unknown argument in `MAX('z')`, PostgreSQL chooses text.
* A malformed JSONB input can fail before subscript expressions are
  transformed. A valid JSONB input can reach a missing function in a
  seventh subscript. The SQL array dimension limit does not govern JSONB.
* An unresolved WHERE call can fail before DISTINCT needs a comparison
  operator for an array of JSON values.

The fresh profile supplies no schema file. The explicit profile supplies
`{"tables":[]}`. These rules additionally assume a stock database,
the default search path and no user or temporary objects. Each statement
uses the same starting snapshot. Earlier commands in a script do not
modify that snapshot. The descriptor covers names and type OIDs.
Nullability is conservative. Runtime values, side effects and permissions
remain outside the judgment.

## What remains

The [replay summary](literal-contexts.json) covers 11,455 strings in 806
test drivers. PostgreSQL's raw parser accepted 8,891 scripts, 695 of which
contain more than one statement. The [change index](literal-contexts-changes.tsv)
records each changed judgment by script hash, ordinal and profile. No
previously typed AST, canonical spelling or decided judgment changed.

| Profile | Outer valid | Outer invalid | Outer open | Body valid | Body invalid | Body open |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 4,549 | 6,342 | 135 | 136 | 24 | 25 |
| Explicit | 5,082 | 5,728 | 216 | 108 | 18 | 17 |

The [statement and body index](literal-contexts-deferred.tsv) contains
260 occurrences in 247 scripts. Of these, 242 need an outer decision and
32 need a body decision, with 14 in both groups. The [additional stage
index](literal-contexts-stages.tsv) contains 156 open checks on 86
occurrences. Six overlap the first index. The union of 340 spans 45 AST
kinds, including 145 routines, 22 role commands, 15 table definitions
and 12 inline blocks. Embedded queries can still require analysis
inside other statements.

Of the 145 routines, 43 have an open check on the definition alone,
18 on the body alone and 8 on both. The remaining 76 have open checks
only at invocation. For 39 of those, the unresolved check is dynamic
SQL in PL/pgSQL. For example, a function can declare an argument
`cmd text` and run `EXECUTE cmd`. Its definition supplies no command
text to parse. The worklist records that obligation separately so it
can be checked when the caller supplies the SQL.

The separate [variant replay](query-variants.json) changes argument
types, grouping keys, bounds and spellings across 230 queries. It adds
124 fresh and 169 explicit decisions on 175 distinct texts. Each new
judgment matches native analysis. **Nine variants remain open** in both
profiles. The report lists their SQL and the observed native outcomes.
All involve `regtype` inputs. These include an unqualified alias such as
`'integer'::regtype` and a quoted type name followed by an OID cast.
The variant sample and the main survey have different populations.
Neither measures the fraction of all PostgreSQL syntax covered.

## Verification

The [verification record](verification.json) identifies the parser,
source hashes, PostgreSQL revision, Lean trust inventory and local
test results. The 37,385 accepted upstream statements retain their
fresh and [explicit](supplied-statements.json) results. The [catalog
sample](catalog-comparison.json), [additional survey](additional-comparison.json)
and [utility checks](utility-coverage.json) retain their results on
2,801, 5,239 and 169 texts respectively.

From the repository root, use the built parser with the Python test
dependencies. Set `PG_BIN` to the PostgreSQL 16.15 binary directory
and `PRIOR` to the preceding executable identified in the verification
record.

```sh
python3 scripts/check_stock_query_analysis_cli.py --local-bin "$PG_BIN" \
  --report-json .lake/stock-query-analysis.json
python3 scripts/audit_stock_query_variants.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" --report-json .lake/query-variants.json
python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" \
  --inventory docs/corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog/literal-contexts.tsv \
  --index .lake/literal-contexts.tsv --deferred .lake/literal-contexts-deferred.tsv \
  --stages .lake/literal-contexts-stages.tsv --changes .lake/literal-contexts-changes.tsv \
  --report-json .lake/literal-contexts.json
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json
```
