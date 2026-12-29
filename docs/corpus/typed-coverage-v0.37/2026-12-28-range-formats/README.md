# PostgreSQL 16.15 numeric and temporal range input

The [previous audit](../2026-12-28-literal-inputs/range-formats.json)
saved 1,997 unsupported range and multirange casts. The
[new replay](range-formats.json) resolves all of them. For example,
PostgreSQL accepts `SELECT '[0.001,1_2]'::numrange` because the upper
bound is 12. It rejects `SELECT '[0x10,1_5]'::numrange` with `22000`
because 16 exceeds 15.

## Changes on the same inputs

Each row compares the previous parser with this build under both the fresh
stock catalog and an explicit empty schema. Counts are per profile. The
[comparison](range-transitions.json) checks that the three focused suites
and the stress sample have disjoint source texts. It compares typed ASTs
and canonical SQL across revisions. The stress audit also checks every
prior static report, including the 26,366 previously decided cases.

| Population | Distinct sources | Newly valid | Newly invalid | Corrected | Unchanged |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Generated ranges](range-formats.json) | 28,363 | 254 | 1,743 | 0 | 26,366 |
| [NUMERIC and numeric ranges](numeric-range-formats.json) | 1,560 | 473 | 1,047 | 4 | 36 |
| [Temporal ranges](temporal-range-formats.json) | 336 | 180 | 149 | 0 | 7 |
| [SQL, PL/pgSQL and DO](range-literal-bodies.json) | 182 | 77 | 105 | 0 | 0 |
| **Total** | **30,441** | **984** | **3,044** | **4** | **26,409** |

The 4,028 new decisions include 3,976 outer judgments and 52 PL/pgSQL
body judgments. Of the four corrected numeric results, two inputs with
leading ASCII whitespace succeed. Two excessive exponents followed by
junk fail with `22003` during exponent scanning. All four previously
produced `22P02`.

## Conversion and comparison

[NumericInput](../../../../SQLean/SelectContract/NumericInput.lean)
shares decimal, binary, octal and hexadecimal conversion between numeric
casts and range bounds. It checks separators, exponent errors, storage
weight and display scale. Significands and powers preserve ordering without
rounding to a machine float. Lean proves reflexivity and reversal of the
comparator. The numeric tests include explicit TEXT casts, whose eventual
runtime conversion is separate from analysis of a string literal.

[DateTimeFields](../../../../SQLean/SelectContract/DateTimeFields.lean)
scans the entire input before
[TemporalBound](../../../../SQLean/SelectContract/TemporalBound.lean)
decodes the fields. Under the stock MDY setting, the supported forms
include compact and ordinal dates, BC years, fractional seconds, UTC and
signed offsets. In `2023-2-29 12:00:00+16`, the offset fails with
`22009` before the invalid calendar day is checked. The timestamp
comparison uses microseconds and applies the offset only to zoned values.

The scanner defers non-ASCII, NUL and inputs over 4,096 bytes. Relative
dates, Julian labels, regional time zones and finite local timestamps
requiring a session offset can remain unsupported. The new temporal
rules apply to range and multirange bounds. These samples measure static
input conversion under the stated assumptions. They do not establish
complete PostgreSQL syntax or static validity.

## Routine checks

The [body driver](../../../../scripts/check_range_literal_bodies_cli.py)
uses 26 constant expressions in each of seven forms. PostgreSQL 16.15
runs the original and rendered programs in separate rolled-back transactions
with body validation enabled. SQL string and SQL-standard definitions
are checked on creation. Of 104 SQL definitions, 44 succeed and 60 fail.
All 52 PL/pgSQL definitions register successfully. On first call, 22
succeed and 30 fail. All 26 anonymous blocks compile, then 11 succeed
and 15 fail. Each spelling therefore has 96 actual routine calls.
The explicit empty schema retains conditional PL/pgSQL installation
requirements. The fresh catalog supplies an installed routine descriptor.

The two focused cast drivers compare SQLSTATEs and result descriptors
via Parse and Describe, then exercise 952 direct CLI checks across
assurance levels, spellings and profiles. The executable scalar checker
reports the wider numeric family. Its diagnostic format and coverage for
casts from TEXT differ from the declarative contract.

## Other checks

The [SQL family control](../../../../scripts/check_sql_family_context_cli.py)
also exercises `SELECT x WHERE false` and `SELECT coalesce(x,x)` on
integer, bigint, numeric, boolean, text, JSON and date arguments. Both
parsers issued the same finite judgments. The test now checks these
bindings and the absence of a symbolic program. PostgreSQL returns
NULL for the first function and the argument for the second in these
non-null examples.

The [frozen script inventory](literal-contexts.json) preserves all 11,026
outer judgments. The [78 caller-dependent occurrences](../2026-12-28-literal-inputs/open-statements.json)
keep the same obligations. The [supplied calls](../2026-12-28-literal-inputs/supplied-invocations.json)
also retain their decisions in all 145 tested contexts. The
[explicit schema replay](supplied-statements.json) preserves all 37,385
accepted vendored inputs, with 15,881 valid and 21,504 invalid. The
fresh catalog decides the same inputs differently, with 9,570 valid and
27,815 invalid. These inventories are separate from the table above.
The [verification report](verification.json) records the local executable
hashes, tests and broader corpus results.

## Reproduction

Build the public CLI and set `PG_BIN` to the PostgreSQL 16.15 binary
directory. The focused tests run with the current parser. For the two
comparisons set `PRIOR` to the executable identified by the
[previous checkpoint](../2026-12-28-literal-inputs/verification.json).

```bash
for group in numeric_range_formats temporal_range_formats range_literal_bodies; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
python3 scripts/audit_range_formats.py --local-bin "$PG_BIN" \
  --prior-binary "$PRIOR" --require-decisions --report-json .lake/range-formats.json
python3 scripts/audit_range_input_transitions.py --prior-binary "$PRIOR" \
  --report-json .lake/range-transitions.json
```
