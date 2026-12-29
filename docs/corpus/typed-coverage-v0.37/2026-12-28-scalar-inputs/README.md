# Array dimensions, integer casts and scalar input

The previous parser deferred 22,410 judgments in this sample. The new
parser agrees with PostgreSQL 16.15 on 6,389 successes and 16,021 errors
at the corresponding stage. Of these judgments, 22,242 are statements
and 168 are PL/pgSQL bodies whose declarations were already valid.

The [two-executable comparison](scalar-transitions.json) checks that
the 23,619 scalar and range programs and 1,704 array programs have
distinct source texts. Counts are per profile. The fresh stock catalog
and an explicit empty schema give the same counts. The comparison
preserves typed ASTs and canonical SQL and checks the earlier reports
for both source and rendered forms.

| Population | Sources | Newly valid | Newly invalid | Corrected | Same verdict |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Floating-point casts](float-input.json) | 796 | 240 | 376 | 40 | 140 |
| [Dates and timestamps](temporal-scalar.json) | 820 | 331 | 311 | 46 | 132 |
| [Julian dates and zoned ranges](zone-julian-ranges.json) | 1,858 | 1,174 | 580 | 0 | 104 |
| [Ordinal and compact dates](ordinal-dates.json) | 19,956 | 4,158 | 14,616 | 0 | 1,182 |
| [Scalar inputs in routines and DO](scalar-literal-bodies.json) | 189 | 98 | 91 | 0 | 0 |
| [Array functions in queries, routines and DO](array-dimensions.json) | 1,704 | 388 | 47 | 0 | 1,269 |
| **Per catalog profile** | **25,323** | **6,389** | **16,021** | **86** | **2,827** |

## Array signatures and checks inside routines

The [array replay](../../../../scripts/check_array_dimensions_cli.py)
uses 213 expressions in eight settings each. These include constant
arrays, NULL and empty arrays, multidimensional values, nondefault
lower bounds, malformed values and nonarray arguments.
`array_ndims` and `cardinality` return a nullable integer when the
element type is known. Static validation does not need the array shape.
`array_dims`, `array_length`, `array_lower` and `array_upper` provide
additional controls. PostgreSQL rejects a concrete integer in the
array position with `42883`.

There are 321 new statement decisions and 114 new PL/pgSQL body
decisions. For 21 previously decided SELECTs, direct argument checks
now supply the same result as the earlier catalog conditions. These
are counted under the same verdict. The other 1,248 reports match
unchanged. PostgreSQL made 1,170 routine calls per spelling in
rolled-back transactions. The executable checker also runs each of the
213 standalone queries in both spellings and both profiles, for 852
checks. A rejected projection can retry with exact argument types in
the same schema. For example, the checker accepts
`cardinality(ARRAY[true])` and rejects `cardinality(1)` with `42883`.

The [overload controls](../../../../scripts/array_dimension_overloads.py)
use a supplied routine registry and a separate PostgreSQL cluster.
An exact match such as `public.cardinality(boolean[])` can win over
`pg_catalog.cardinality(anyarray)` even when PostgreSQL looks in
`pg_catalog` first. The public parser defers an unqualified dimension
call when a visible function has the same name. This conservative
check also defers calls where overload resolution could eliminate
the competitor. In 50 contexts, 19 calls defer and 31 controls retain
the stock results. Both spellings pass 100 typed checks and 200
checks at the contract and executable levels. These controls are
separate from the table above.

## Integer widths in the executable checker

The [cast replay](stock-cast-aliases.json) is separate from the table.
It includes 396 checked reports from the prior binary.
The contract already resolved the 99 direct cases. Before reducing
types to output families, the executable checker now retains the integer
width when checking casts to and from boolean or bit strings. For example,
`true::int4` succeeds and `true::int8` fails. In each profile and spelling,
11 previous acceptances became rejections, 34 rejections became
acceptances, 27 diagnostics changed and 27 reports stayed identical.
Eight more controls check expressions involving unary plus, coalesce,
abs and addition using the exact descriptor.

## Why previous answers changed

[FloatInput](../../../../SQLean/SelectContract/FloatInput.lean) compares
decimal and hexadecimal input with the exact binary32 and binary64
rounding thresholds. For example, `'0x1p-150'::real` rounds to zero
and raises `22003`. The next tested value, `'0x1.000001p-150'::real`,
rounds to a nonzero subnormal and succeeds. Among 40 inputs that used
to return `22P02`, PostgreSQL accepts ten and reports `22003` for 30.
An overflowing numeric prefix can trigger this error before trailing
junk is checked. The contract assumes the C locale and glibc. It leaves
oversized unsigned NaN payloads conditional because library versions
can differ in their handling of overflow.

[TemporalBound](../../../../SQLean/SelectContract/TemporalBound.lean)
now decodes scalar dates and timestamps as well as range endpoints.
[TimeFraction](../../../../SQLean/SelectContract/TimeFraction.lean)
models binary64 conversion and scaling. A fractional Julian day
truncates the product to microseconds. A fractional clock second rounds
it to the nearest microsecond, with ties to even.

Of the 46 temporal corrections, 17 former `22008` results now succeed,
14 former successes report `22008`, and 15 report `22007` in place of
`22008`. The first two groups cover carry into the next day and time
zone adjustment at the timestamp limits. In the last group PostgreSQL
detects a malformed or conflicting field before checking the calendar.

The temporal rows include 30 wide-year probes. PostgreSQL's compact
date decoder uses `atoi` on the digits preceding the month and day.
With the pinned LP64 glibc behavior, the year in `42949692960101`
narrows to 2000. Rejecting all oversized prefixes would lose that date.
The probes include six accepted casts, 21 calendar overflows, and three
invalid offsets which take precedence over calendar validation.

The [ordinal replay](../../../../scripts/check_ordinal_dates_cli.py)
covers 19,698 casts, 18 century controls and 240 ordering probes.
PostgreSQL converts an ordinal through a signed Julian day and then
uses unsigned 32-bit adjustments to get calendar fields. For example,
`4801.001 BC` maps to `4560-06-19 BC`. PostgreSQL accepts day 59 of
that ordinal year and rejects day 60. After conversion, day 255 of
`4843 BC` or `4943 BC` gives an invalid February 29. The range probes
check equality and both orders against PostgreSQL's neighboring calendar
days or microseconds. Six unzoned casts require the explicit UTC premise
at the timestamp limits.

## What depends on the session

The [range driver](../../../../scripts/check_zone_julian_ranges_cli.py)
tests all 145 fixed abbreviations in the PostgreSQL 16.15 default set.
For each, it compares the local timestamp with its UTC equivalent and
the two neighboring seconds. It tests both orders in ranges and
multiranges. The other cases cover Julian dates, invalid fields,
unbounded ranges and local timestamps far enough apart to order safely.

When the UTC offset is unknown, the checker allows an eight-day margin
per endpoint. Lean proves that each strict ordering it returns for two
local timestamps survives independent offsets within those margins.
A missing opposite endpoint needs no ordering, and identical spellings
denote the same instant within a statement.

Six additional controls remain conditional. For example, the lower
bound of `[J0,)` in a `tstzrange` is representable at UTC−06 and
overflows at UTC+06. In two other controls, the choice of offset reverses
the order of the endpoints. The driver checks both outcomes on PostgreSQL
and requires SQLean to defer without that session information.

Twelve additional [stock call checks](../../../../SQLean/InitialCatalog/ScalarBoundaries.lean)
cover both timestamp arguments of `date_bin` and the first argument of
`date_add`. The checker can use UTC to resolve a boundary under an
explicit external condition. For instance, the unzoned date
`294276-12-30` is valid in UTC and overflows with the POSIX zone
`ABC120`. These checks cover analysis of the arguments and result type.
They make no claim about execution of the functions.

The floating-point, temporal scalar and zone drivers compare Parse and Describe results on both
spellings and make 2,080 direct CLI checks at the contract and checked
assurance levels. A further six alias controls make 24 checked calls.
They verify that `timestamptz` and `pg_catalog.timestamptz` have the
stock meaning and that a missing `public.timestamptz` produces `42704`.

## SQL and PL/pgSQL

The [body driver](../../../../scripts/check_scalar_literal_bodies_cli.py)
places 27 expressions in each of seven forms. With body validation
enabled, PostgreSQL accepts 56 SQL functions and procedures at creation
and rejects 52. All 54 PL/pgSQL routines register successfully. On first
call, 28 succeed and 26 fail. All 27 anonymous blocks compile, then
14 succeed and 13 fail. The driver makes 110 calls per spelling in
rolled-back transactions and keeps registration, inline compilation
and body outcomes separate.

## Independent replays and remaining cases

The [previous range sample](range-formats.json) preserves all 28,363
reports. The [frozen script inventory](literal-contexts.json) retains all
11,026 statement decisions per profile, with 78 occurrences that still
need caller or catalog facts at a later stage. The [one changed report](literal-contexts-changes.tsv)
in each profile rejects `cardinality(1)` before catalog lookup. In the
separate fresh grammar replay, `TIMESTAMP 'value_1'` still gives `22007`
in PL/pgSQL expression mode. The literal checker supplies the error
directly. All other typed reports in that replay are unchanged.

The [explicit schema](supplied-statements.json)
keeps 15,881 valid and 21,504 invalid results among 37,385 accepted
vendored SQL inputs. In the fresh catalog 9,570 are valid and 27,815
are invalid. The [verification record](verification.json) identifies
the executables, tests and regression reports.

In a [separate probe](array-json-bodies.json) PostgreSQL accepts all
424 programs in both spellings and makes 318 routine calls per spelling.
The parser resolves 270 in each profile. All 53 standalone queries pass.
There are 88 open SQL definitions, 22 open anonymous blocks and 44
open PL/pgSQL body judgments after successful registration. The
[probe](../../../../scripts/audit_array_json_bodies.py) identifies 35
per function for `array_cat`, `array_replace`, `to_json` and `to_jsonb`,
and seven each for `jsonb_set_lax` and `jsonb_insert`. These open
judgments concern function signatures.

The comparison covers a finite sample. Historical zone rules, dynamic
SQL text and caller-dependent polymorphic bindings can still require
additional context or input rules.

## Reproduction

Build the CLI, set `PG_BIN` to the PostgreSQL 16.15 binary directory and
set `PRIOR` to the parser identified in the
[previous verification record](../2026-12-28-range-formats/verification.json).

```bash
for group in float_input temporal_scalar zone_julian_ranges scalar_literal_bodies ordinal_dates; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
for group in array_dimensions stock_cast_aliases; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --prior-binary "$PRIOR" --report-json ".lake/${group//_/-}.json"
done
python3 scripts/audit_scalar_input_transitions.py --local-bin "$PG_BIN" --prior-binary "$PRIOR" \
  --report-json .lake/scalar-transitions.json
python3 scripts/audit_array_json_bodies.py --local-bin "$PG_BIN" \
  --report-json .lake/array-json-bodies.json
```
