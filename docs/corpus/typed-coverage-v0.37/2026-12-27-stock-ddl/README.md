# PostgreSQL 16.15 stock DDL and routine checks

**All 2,801 typed inputs in the [catalog sample](../2026-12-27-catalog-inputs/inputs.tsv)
now have static decisions in both profiles.** This pass resolves the 248
distinct SQL texts left open by the [previous comparison](../2026-12-27-catalog-inputs/README.md).
Of those, 15 needed decisions in both profiles. The parser already produced
a typed AST for each of the 248.

| Profile | Previously open | Newly valid | Newly invalid | Total valid | Total invalid | Still open |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fresh PostgreSQL 16.15 database | 18 | 11 | 7 | 1,165 | 1,636 | 0 |
| Explicit `{"tables":[]}` | 245 | 96 | 149 | 1,128 | 1,673 | 0 |

The [comparison](catalog-comparison.json) and [263 profile decisions](catalog-comparison.tsv)
cover a frozen selection of SQL literals in 70 test drivers. Of 2,819
candidates, 18 failed the grammar, including incomplete test fragments.
The denominator excludes those 18. The 27 separately reported body
judgments in each profile remain at 11 valid and 16 invalid. They do not
increase the statement count.

## When a decision applies

The fresh profile assumes an unmodified cluster, database `postgres`,
and bootstrap superuser `sqlean_test`. An explicit empty table list
provides no inventory of operators, procedures, roles or extensions.
The new rules use specific stock facts disclosed in `externalConditions`
when the statement and the previous diagnostic match. Supplying richer
catalog state bypasses this fallback. Each command starts from the same
snapshot. A projected registration does not provide a full successor
catalog for running another command.

| Area | Newly decided with empty tables | Newly decided in fresh database | Evidence |
| --- | ---: | ---: | --- |
| Object lookup, ownership, casts and dependencies | 94 | 0 | [Object checks](initial-standalone-objects.json) |
| Operator classes, families and estimators | 42 | 7 | [Operator checks](initial-standalone-operators.json) |
| Language declarations, PL/pgSQL creation and first utility | 48 | 6 | [Routine checks](initial-standalone-routines.json) |
| Roles, callable definitions and other DDL | 61 | 5 | [DDL checks](initial-standalone-ddl.json) |

The rows above count changes within the fixed sample. Integration
drivers also exercise controls outside the sample and both SQL spellings.

- PostgreSQL verified the stock object lookups with 91 rollback pairs,
  two concurrent index commands checked through description and ordinary
  peers, and one parameterized call checked at Parse. Ten of the 40
  successful judgments leave the catalog unchanged.
- Operator checks compare catalog rows, dependencies and lookup errors.
  GIN registration alone gives no guarantee about index behavior.
- Routine checks separate registration, body validation and entry.
  The driver examines stock catalog and package facts for external
  languages, using safe substitute declarations where needed. It never
  loads a requested unknown library or invokes an untrusted routine.
  A missing export remains conditional on the dependency search scope.
- The DDL driver checks the text aggregate's transition and combine
  functions, sort operator and parallel mode. It checks the date
  operator's operand and result types and self-commutator. The four
  role controls compare login and whether a credential is absent in a
  rolled-back cluster. No credential is exposed by the projection.
  Clearing an absent password leaves the catalog unchanged. For the
  other DDL rules, the driver compares the selected effect or SQLSTATE
  with the fresh judgment and replays earlier prerequisite checks.

## Additional statement controls

The [wider audit](additional-comparison.json) selected 5,557 distinct
literal strings from 243 other test drivers. The PostgreSQL 16.15 raw
parser accepted 5,239 and SQLean constructed typed ASTs for all of
them. The 318 native rejections include test fragments. SQLean rejected
245 at the grammar and three at typed construction. For the remaining
70 it built typed trees and returned the same error SQLSTATE as
PostgreSQL in both catalog profiles.

| Profile | Native-accepted texts | Valid | Invalid | Deferred statements | Deferred bodies |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fresh database | 5,239 | 1,171 | 3,850 | 218 | 11 of 88 |
| Explicit empty tables | 5,239 | 1,600 | 3,375 | 264 | 1 of 68 |

The two profiles can stop at different points in registration. Only
reports exposing a separate body judgment enter the body columns.
The fresh profile still needs ten polymorphic invocation checks and
one PL/pgSQL fallthrough check. The explicit profile also defers that
fallthrough check.

The previous executable deferred 92 additional-sample texts newly
decided here. Of those, 45 also occur in the fixed catalog sample.
Counting each SQL text once, **248 + 92 − 45 = 295** texts gained
decisions. One previously invalid SQL declaration has updated
registration evidence and the same error code. This wider comparison
checks the original spelling. The raw parser receives each string as
data. It provides a syntax comparison only.

The [remaining 364 texts](additional-comparison.tsv) are indexed by
source hash and test constant, with each profile's diagnostic and
any nested body result. None occurs in the original catalog sample.
The largest fresh-database groups involve sequences (50), settings
(43) and conversions (26). These are existing controls discovered by
widening the search. No statement gained an unsupported result.

## Regression checks and limits

The [verification record](verification.json) pins the local executables,
implementation files, integration drivers and PostgreSQL build.
All 37,385 native-accepted SQL slices from 286 upstream files retain
their earlier decisions in the fresh and [explicit](supplied-statements.json)
profiles. The separate definition replays cover 434 SQL and 585 PL/pgSQL
definitions. The [169 utility and settings controls](utility-coverage.json)
retain their earlier decisions.

All source and canonical AST hashes match their counterparts from the
previous build. Three existing source-to-rendered AST differences are
listed in `differentRenderedAst`. Two quoted SQL bodies preserve source
spelling. A range subtype renders `character varying` as `varchar`.
All three have stable canonical SQL and the same decisions across
spellings.

The measurements cover these particular inputs and assumptions.
Other command combinations, catalog histories, language handlers and
runtime-dependent body paths remain outside this result.

### Diagnostic boundary in a supplied extension catalog

In a separate [closed extension catalog](absent-extension.json) with
no package named `witness_1`, the old and new checkers both reject
[four duplicate-option declarations](extension-diagnostics.json)
as `extension.unavailable`. PostgreSQL 16.15 rejects them earlier for
conflicting options with SQLSTATE `42601`. This affects the first
diagnostic for that richer input. The fresh and empty-table results
above use their own assumptions.

To reproduce the supplied-state result from the repository root, run

```sh
printf "%s\n" "CREATE EXTENSION IF NOT EXISTS witness_1 CASCADE CASCADE" |
  .lake/build/bin/sqlean --assurance contract \
    --schema docs/corpus/typed-coverage-v0.37/2026-12-27-stock-ddl/absent-extension.json
```

## Replay

Run the [catalog audit](../../../../scripts/audit_initial_catalog_inputs.py)
from the repository root. Set `PRIOR_BINARY` to the previous executable
for the comparison, or omit `--prior-binary` to inspect the current
inventory. The audit reads Python syntax trees and uses only the typed
CLI. The [additional audit](../../../../scripts/audit_additional_statement_inputs.py)
uses the PostgreSQL raw parser in a private cluster. It discovers the current
test literals, so compare its candidate and accepted-set hashes before
comparing counts across revisions. The four integration drivers also
use private PostgreSQL 16.15 clusters.

```sh
python3 scripts/audit_initial_catalog_inputs.py --prior-binary "$PRIOR_BINARY" \
  --report-json .lake/catalog-comparison.json --index .lake/catalog-comparison.tsv
python3 scripts/audit_additional_statement_inputs.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR_BINARY" --report-json .lake/additional-comparison.json \
  --index .lake/additional-comparison.tsv
for area in objects operators routines ddl
do
  python3 "scripts/check_initial_standalone_${area}_cli.py" \
    --local-bin "$PG_BIN" --report-json ".lake/initial-standalone-${area}.json"
done
```
