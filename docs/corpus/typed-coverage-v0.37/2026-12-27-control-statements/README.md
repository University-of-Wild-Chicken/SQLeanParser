# PostgreSQL 16.15 static decisions for additional statement inputs

**171 of the 364 previously open SQL texts now have decisions in both
profiles.** The [remaining 193](additional-comparison.tsv) all have typed
ASTs. The largest groups involve table definitions (25), object renames
(19), type definitions (12) and role commands (11). The index uses
the SHA-256 of each SQL text and identifies its source test constants.

## Scope and counting

The [survey](../../../../scripts/audit_additional_statement_inputs.py)
extracted the same 5,557 distinct literal inputs from 243 test drivers as
the [previous comparison](../2026-12-27-stock-ddl/README.md#additional-statement-controls).
PostgreSQL's raw parser accepted 5,239. SQLean typed all 5,239. Both
executables also typed 70 raw rejections and reported the corresponding
SQLSTATE in both contexts. Those rejections are outside the table below.
The survey submits strings to the raw parser as data. It runs none of
the SQL or setup code from those drivers.

| Profile | Valid | Invalid | Open | Separate bodies valid | Separate bodies invalid | Open bodies |
|---|---:|---:|---:|---:|---:|---:|
| Fresh database | 1,208 | 3,936 | 95 | 55 | 36 | 0 |
| Explicit empty tables | 1,653 | 3,435 | 151 | 46 | 35 | 0 |

Fresh means no schema argument. The explicit profile supplies
`{"tables":[]}`. The profiles may select different conditional
derivations. Each row counts one outer judgment per accepted input.
Only reports with a separate body judgment contribute to the last
three columns. A statement is open if either judgment is unsupported.
There are 53 texts open in both profiles, so 95 + 151 − 53 = 193.
This measures coverage of these inputs under the stated assumptions.
It does not establish complete coverage of PostgreSQL syntax or semantics.

The [parser comparison](additional-comparison.json) checks all 5,309
typed inputs for stable ASTs and canonical SQL. The [resolved index](resolved.tsv)
shows the earlier and current judgments, diagnostic codes and report
hashes for each of the 171 texts. All 193 remaining rows match their
previous entries. The [separate catalog sample](catalog-comparison.json)
retains exactly the earlier reports for 2,801 typed inputs and 27
nested bodies, and all [169 utility inputs](utility-coverage.json) retain
their decisions. These populations can overlap.

## New outer decisions

| Rule group | Distinct SQL texts | Fresh valid | Fresh invalid | Explicit valid | Explicit invalid |
|---|---:|---:|---:|---:|---:|
| [Sequence definitions](initial-control-sequences.json) | 56 | 4 | 46 | 10 | 9 |
| [Casts and transforms](initial-control-conversions.json) | 44 | 5 | 21 | 6 | 24 |
| [Session settings](initial-control-settings.json) | 43 | 24 | 19 | 18 | 18 |
| [Record predicates](initial-control-records.json) | 14 | 0 | 0 | 5 | 9 |
| [Function registration](initial-control-bodies.json) | 14 | 4 | 0 | 14 | 0 |
| **Total** | **171** | **37** | **86** | **53** | **60** |

The decision columns count previously unsupported outer judgments only.
Some statements already had an outer decision in one profile. For ten
SQL functions, the earlier fresh profile had registered the function
and deferred the body. The new rules preserve that registration.

- Sequence checks use the initial absence of the target, integer type lookup,
  option processing, persistence rules and guarded ALTER behavior.
- Cast and transform checks use a projected inventory. PostgreSQL checks
  the target type before the language when creating a transform. In the
  fresh profile a transform on `void` with a missing language now reports
  `42809` instead of `42704`. Both results reject the command. This is
  the sole correction to an existing outer diagnostic in the survey.
  The driver also tests 26 stock pseudo-types.
- Setting checks cover unit conversion, rounding, timeout inputs, PL/pgSQL
  options, time zones and other stock settings. Any required locale or
  time-zone inventory is explicit. Numeric-looking time zones that may
  parse as POSIX specifications remain outside the numeric rule.
- Record checks use PostgreSQL Parse and Describe for both spellings of
  membership, range and distinctness predicates. They check the first error
  or the Boolean output descriptor. A separate [broader replay](../../../../scripts/check_record_inputs_cli.py)
  covers 1,077 record pairs, including 564 earlier explicit-profile deferrals.
  These pairs are outside the counting method of the table.

## Registration and invocation

The [routine driver](../../../../scripts/check_initial_control_bodies_cli.py)
checks the 14 functions in both spellings against PostgreSQL 16.15.
All 28 registrations succeed. The 168 calls yield 38 successes and
130 expected errors. Each profile reports five valid and nine invalid
body judgments over the 14 definitions.

- Two SQL functions issue `RESET ALL` or `SET NAMES 'utf8'` on a backend
  with the stated initial settings.
- Eleven polymorphic SQL definitions use integer, bigint, numeric, boolean,
  text, JSON and date as element bindings. The report distinguishes
  uniform failures from conditional results. A valid partition can
  include failed calls. For example, the variadic maximum accepts five
  specializations and rejects boolean and JSON with `42883`.
- In the PL/pgSQL function an explicit empty ELSE permits fallthrough.
  The NULL witness reaches the end without a scalar return and yields
  `2F005`. Inputs 1, 2 and 4 return normally. Omitting ELSE instead
  raises CASE_NOT_FOUND when no arm matches.

The [body implementation](../../../../SQLean/InitialCatalog/ControlBodies.lean)
retains the symbolic obligations where provided. Richer schemas and
explicit invocation arguments continue through their own checkers.
The body driver checks 28 richer inputs and 168 explicit input reports.

## Supplied extension catalog

In the [previous closed catalog](../2026-12-27-stock-ddl/absent-extension.json)
the package is unavailable. All [four disputed duplicate-option cases](extension-diagnostics.json)
now reject conflicting options before looking up the package, matching
PostgreSQL's `42601`. A single CASCADE with incomplete package information
still defers. These supplied-state cases are separate from the two
survey profiles.

## Verification

The [verification record](verification.json) identifies the local executable,
previous executable, Lean toolchain, PostgreSQL source revision, driver hashes
and test results. The [empty-table regression replay](supplied-statements.json)
covers 37,385 raw-accepted PostgreSQL statements. The catalog conclusions
are conditional on the inventory supplied or assumed at each call.

To repeat the wider comparison with the previous executable available,
set `PG_BIN` to the PostgreSQL 16.15 binary directory and `PRIOR` to
the saved executable identified in the record. Run from the repository root.

```sh
python3 scripts/audit_additional_statement_inputs.py \
  --local-bin "$PG_BIN" --binary .lake/build/bin/sqlean \
  --prior-binary "$PRIOR" --report-json .lake/additional-comparison.json \
  --index .lake/additional-comparison.tsv --resolved-index .lake/resolved.tsv
for group in sequences conversions settings records bodies; do
  python3 "scripts/check_initial_control_${group}_cli.py" \
    --local-bin "$PG_BIN" --binary .lake/build/bin/sqlean \
    --report-json ".lake/initial-control-${group}.json"
done
```
