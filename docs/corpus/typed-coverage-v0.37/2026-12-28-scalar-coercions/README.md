# Implicit scalar casts in PostgreSQL 16.15

The [paired replay](transitions.json) compares **5,244 distinct source
programs** on two parser binaries. It checks each source and its canonical
rendering. Each row below counts one decision per source in each catalog
profile. The driver verifies the three sets are disjoint.

| Test population | Programs | Newly decided in a fresh database | Newly decided with an explicit empty table list |
| --- | ---: | ---: | ---: |
| Calls in statements and bodies | 3,856 | 2,359 | 2,359 |
| Implicit casts | 1,314 | 1,113 | 526 |
| Cast targets and collations | 74 | 58 | 58 |
| **Total** | **5,244** | **3,530** | **2,943** |

Five previously accepted malformed inputs now receive the native error.
These corrections are separate from the new decisions.

## Calls in statements and bodies

The counts below apply to the 3,856 programs in the first row. Original
and canonical SQL produced the same transitions in both profiles.

| Previously deferred check | Valid | Invalid | Total |
| --- | ---: | ---: | ---: |
| Statement, including SQL definitions and DO | 944 | 799 | 1,743 |
| PL/pgSQL function or procedure body | 334 | 282 | 616 |
| **Combined** | **1,278** | **1,081** | **2,359** |

For example, PostgreSQL can coerce an integer to double precision for
`sin(VARIADIC 1)`. In `to_char(NULL, NULL)` several overloads remain
possible, so the checker reports ambiguity (`42725`). A boolean format
argument in `to_char(NULL, TRUE)` rules out every overload (`42883`).

The 1,081 new rejections comprise 693 missing overloads, 45 ambiguous
calls, 312 invalid text representations, 16 invalid parameter values and
15 numeric overflows. Among the 1,497 previously decided programs, 1,376
reports stayed identical. Another 105 SELECTs retained their descriptors
and verdicts with different evidence. Sixteen `to_date` rejections now
give the PostgreSQL code `42883`.

## What the replay checks

Each of 482 expressions appears in eight forms. They are SELECT, quoted
SQL function and procedure bodies, SQL RETURN, an SQL procedure with
BEGIN ATOMIC, PL/pgSQL functions and procedures, and DO. The comparison
preserves registration when a PL/pgSQL body changes and checks inline
compilation separately for DO. The drivers use a private PostgreSQL
16.15 cluster and distinguish parse analysis from execution.

| Test | Source programs | Main question |
| --- | ---: | --- |
| [Original screen](scalar-coercion-calls.json) | 192 | Did all 160 open cases gain decisions and all 32 earlier decisions survive? |
| [Trigonometric and logarithmic calls](trig-coercions.json) | 2,576 | Which numeric inputs and unknown literals select a signature? |
| [Formatting and string calls](format-coercions.json) | 1,280 | How do overloaded formatting calls, encoding and prefix tests coerce their arguments? |

The latter two tests each contain 96 programs from the original screen.
The 3,856 total counts those shared programs once. Separate controls
test 116 argument lists at the 100 and 101 argument boundary and 921
name resolution contexts. In 404 contexts a competing declaration still
requires further overload analysis.

## Implicit cast inventory

The [cast replay](scalar-cast-paths.json) starts with 37 fixed signatures
for 29 names. PostgreSQL lists 34 implicit casts to their 10 argument
types, including casts from a type to itself. The driver takes the product
of the possible inputs for each declaration, then removes duplicates
across overloads. Each of the 657 resulting vectors appears with and
without the explicit VARIADIC marker. These 1,314 SELECTs are disjoint
from the 3,856 programs above.

A temporary view provides the selected function OID, result type, type
modifier and collation. The driver checks both SQL spellings without
reading rows from the statistics catalogs. Lean tests use the same
[selection fixture](../../../../fixtures/functions/implicit_calls.tsv)
to check the expected argument and result types for the selected OID.

| Catalog assumption | Valid | Missing relation | Newly decided |
| --- | ---: | ---: | ---: |
| Fresh stock database | 1,314 | 0 | 1,113 |
| Explicit empty table list | 716 | 598 | 526 |

The 598 field references use `pg_attrdef` and `pg_statistic_ext_data`.
Only the fresh profile provides those tables. Its 1,113 new decisions
include 587 previously deferred catalog checks.

## Cast targets and collations

The [74 controls](collated-cast-inputs.json) use PostgreSQL Parse and
Describe on both spellings. SQL allows an unknown literal to pass through
COLLATE before conversion. For example, PostgreSQL rejects the first query
during analysis. The second prepares successfully because its input
already has type text and conversion can wait until execution.

```sql
SELECT ('bad' COLLATE "C")::pg_catalog.numeric IS NULL AS v;
SELECT ('bad'::text COLLATE "C")::pg_catalog.numeric IS NULL AS v;
```

Of the 74 controls, 32 changed from deferred to valid and 26 from deferred
to invalid. Six were already valid. The five corrected acceptances cover
numeric, date, bytea and JSONB literals. Each corrected query and SQLSTATE
appears in the `projections` section of the [comparison](transitions.json).
Five cases involving an absent collation still require catalog evidence.
PostgreSQL reports `42704` on the test server. The static contract leaves
them open, and the executable tier returns a generic rejection.

An explicitly qualified cast to `pg_catalog.text` has a known identity.
A routine can still have a result type named `text` that resolves to a
domain earlier in the search path. The declaration checker retains the
catalog lookup and the tests compare argument and result OIDs.

## Remaining catalog work

The [broader inventory](catalog-screen.json) changes one argument of a
generated scalar signature at a time. Its [SQL index](catalog-screen.tsv)
lists the native observation and both parser results. PostgreSQL accepted
6,116 of the 6,122 projections and rejected six ambiguous calls. Of the
6,122 inputs, 4,434 remain deferred in the fresh profile and 4,333 with
an explicit empty table list. This separate, overlapping survey measures
specific implicit casts across 607 names. The largest open groups in the
fresh profile are `in_range` (130 programs), `regexp_replace` (98) and
`overlaps` (96). For example, PostgreSQL accepts
`pg_catalog.age(CAST(NULL AS DATE))` and reports ambiguity for
`pg_catalog.pg_size_pretty(CAST(NULL AS SMALLINT))`. Both still defer.
This inventory cannot establish a percentage
of PostgreSQL syntax or static semantics covered.

The [verification record](verification.json) identifies the executable
hashes, local source changes, PostgreSQL revision and regression checks.
The [catalog](catalog-comparison.json), [additional statements](additional-comparison.json)
and [literal inventory](literal-contexts.json) compare older inputs.
The [five evidence changes](scalar-coercion-evidence.json) pin the earlier
and current reports for two ambiguous calls, two calls of an absent
routine and one query over system relations. Their native SQLSTATEs and
output types are unchanged. One ambiguous call also occurs in the
additional statement inventory.

The upstream replay retained all 37,385 verdicts in each profile.
The 3,121 extension statements and 2,339 isolation statements retained
their verdicts too. In two adminpack definitions, the explicit profile
now resolves `NULL::pg_catalog.text` directly before rejecting a missing
three-argument overload of `pg_file_rename` with `42883`. The verification
record includes both report hashes. Each statement is checked against
the initial snapshot, without installing the extensions.

## Reproducing the comparison

Use a PostgreSQL 16.15 installation with the pinned catalog and a copy of
the [previous executable](../2026-12-28-scalar-variadic/verification.json).
Set `PG_BIN` to the server binary directory and `PRIOR` to the path of that
executable. Run the following from the repository root after building.

```sh
for suite in scalar_coercion_calls trig_coercions format_coercions scalar_cast_paths
do
  python3 "scripts/check_${suite}_cli.py" --local-bin "$PG_BIN" --prior-binary "$PRIOR"
done
python3 scripts/check_collated_cast_inputs_cli.py --local-bin "$PG_BIN"
python3 scripts/audit_scalar_coercion_transitions.py --prior-binary "$PRIOR" --report-json .lake/transitions.json
python3 scripts/audit_scalar_catalog_casts.py --local-bin "$PG_BIN" --report-json .lake/catalog-screen.json --index .lake/catalog-screen.tsv
```
