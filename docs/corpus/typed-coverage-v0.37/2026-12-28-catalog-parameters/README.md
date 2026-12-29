# PostgreSQL 16.15 catalog queries, parameters and routine calls

Both queries in the [previous open list](../2026-12-28-session-queries/session-open.json)
now have static decisions. The [three changed judgments](session-literals-changes.tsv)
cover two catalog profiles for the parameterized query and the fresh catalog
for the raw metadata template. The parser also validates creation for
852 supplied composite caller contexts and resolves 68 more calls under
explicit routine registries.

## Numbered parameters

Run the following after building `sqlean`.

```sh
.lake/build/bin/sqlean --assurance contract 'SELECT pg_my_temp_schema(), current_schemas($1)'
.lake/build/bin/sqlean --assurance contract --param-types bool 'SELECT pg_my_temp_schema(), current_schemas($1)'
```

Both commands describe an `oid` and a `name[]` with the array collated
under `C`. The first command infers `boolean` for the first parameter.
The second starts with that type supplied. A supplied `text` input fails
lookup with SQLSTATE `42883`.

The [Lean rule](../../../../SQLean/InitialCatalog/SessionParameters.lean)
tracks type assignments in query analysis order. For each successful
description it checks that the positional vector covers every numbered
parameter and retains the supplied prefix. It distinguishes these cases.

| Expression in the target list | Parse result |
|---|---|
| `current_setting($2, $1)` | `$1` is boolean and `$2` is text |
| `current_setting($1, $1)` | `42P08` because two initially unknown arguments need incompatible types |
| `current_setting($1), current_schemas($1)` | `42883` because the first call has already assigned text |
| `current_schemas($2)` | `42P18` because the first slot lacks a type |

The [comparison](session-parameters.json) deduplicates 82 focused inputs
and 1,455 generated inputs into 1,518 distinct queries. Both spellings
go through PostgreSQL Parse and Describe without binding or executing
the queries. The [driver](../../../../scripts/check_session_parameters_cli.py)
also checks ten supplied parameter vectors and preserves 3,036 earlier
reports with a richer application context. Each of the two starting
catalogs has the same breakdown.

| Earlier result | Valid now | Invalid now |
|---|---|---|
| Unsupported function signature | 496 | 972 |
| Missing parameter binding | 13 | 8 |
| Already diagnosed by PostgreSQL error code | 0 | 29 |
| Total | 509 | 1,009 |

The 21 former binding errors now use inferred signatures or the first
PostgreSQL analysis error. Inference applies when parameter declarations
are absent. An explicitly supplied incomplete list stays outside this
extension. Actual argument values and execution effects are external.

## Domain metadata

The [catalog rule](../../../../SQLean/InitialCatalog/DomainMetadata.lean)
checks the two sides of a `pg_type` join, including the ranges visible to
a correlated `array_agg(pg_get_constraintdef(...))` over `pg_constraint`.
In the [original template](../2026-12-28-session-queries/session-open.json)
the fragment `t.typname=%s` reaches the server verbatim. PostgreSQL parses
`=%` as an operator and tries to bind the column `s`. That fails with
`42703` before operator lookup. The source with a literal domain name
has a valid seven-column descriptor. The explicit empty table list still
produces its earlier relation lookup error on the original query.

Of 52 [focused pairs](domain-metadata.json), the fresh catalog resolves
28 previously unsupported queries. Twenty have valid descriptors and
eight have analysis errors. The check preserves 256 complete reports
across the other cases and supplied snapshots.

## Composite declarations and explicit callers

The [composite rule](../../../../SQLean/PLpgSQL/CompositeRegistration.lean)
checks a single supplied public table or standalone composite, its field
positions and types, its associated array and the routine's compiled
signature. The descriptor represents an already installed type. The
rule assumes no previous routine and the stock PL/pgSQL validator with
`check_function_bodies` enabled. OIDs 17000 and 17001 are symbolic
identities for the supplied row and its array.

The [registration comparison](composite-registration.json) covers four
declarations in 66 layouts across 852 input contexts. PostgreSQL checked
132 installations and 1,704 calls across source and canonical spellings.
All 852 creation judgments are valid. The 557 standalone composite
contexts and 295 table contexts retain all earlier body results, including
631 successes, 185 overflows and 36 divisions by zero.

The [registry check](../../../../SQLean/RoutineContract/ConcreteInvocation.lean)
selects a unique declaration in a complete supplied registry with the
stock catalog first. Extra routines must have disjoint names absent
from the caller, declaration and body. Dynamic SQL blocks this extension
because it can construct a reference at runtime. The [target list rule](../../../../SQLean/RoutineContract/TargetList.lean)
uses the selection for each supported call in order. Additional
registry entries are assumed to be installed. The rule does not certify
their bodies or guarantee runtime evaluation order.

The [caller comparison](visible-invocation.json) covers 85 contexts
based on 29 declarations. It resolves 29 individual calls with unrelated
entries, 36 repeated target lists and three mixed cases. Seventeen still
require rules for explicit variadics (12), PL/pgSQL target lists (2),
multiple body failures (2) or mixed named and positional targets (1).
Fourteen additional controls check that unsupported registry changes
stay outside this rule.

## Replay boundaries

| Statement occurrences | Fresh valid / invalid / open | Explicit empty valid / invalid / open |
|---|---|---|
| [Main 11,026](literal-contexts.json) | 4,605 / 6,421 / 0 | 5,180 / 5,846 / 0 |
| [Follow-up 104](additional-literals.json) | 47 / 57 / 0 | 35 / 69 / 0 |
| [Session 37](session-literals.json) | 23 / 14 / 0 | 20 / 17 / 0 |
| [New 18](parameter-literals.json) | 7 / 10 / 1 | 2 / 15 / 1 |

These are outer statement decisions. In both profiles, the main sample has
[one corrected verdict](literal-contexts-changes.tsv) for
`SELECT current_setting($1,$2) AS v`. PostgreSQL 16.15 infers parameter
OIDs 25 and 16 and returns a text column named `v`. The earlier parser
reported a missing binding. The comparison requires an exact match for
both report hashes, the profile, syntax and statement identity. The other
11,025 occurrences preserve their complete reports in each profile.

The separate [fixture comparison](fixture-parameters.json) shows two
corrections among 8,967 local fixture statements. Both `current_schemas($1)`
and its explicitly cast variant have a Boolean input and return `name[]`.
One nearby query still has a known false rejection. For fixture `t5689`,
`SELECT current_schemas($1) @> ARRAY['pg_catalog'::NAME] AS v`, PostgreSQL
infers a Boolean parameter and Boolean result. SQLean still reports
`parameter_binding`. A decided status alone does not establish agreement
with the server.

The new inventory contains 19
strings, 17 of which parse, including one two-statement script. The
[remaining query](parameter-open.json) asks for collations of three
`current_setting` calls. The four input inventories have distinct script
digests. Their statement occurrences can overlap the focused tests above.

Without caller input, [78 occurrences](open-statements.json) retain
[146 conditional invocation checks](invocation-contracts.json) across
the two profiles. With specific caller inputs, the [previous 145 contexts](supplied-invocations.json)
retain 138 successful and seven failing calls or blocks, including 116
separately reported valid registrations. These results are specific to
the supplied inputs.

## Further session queries

The [boundary sample](session-boundaries.json) contains 189 distinct
queries covering nested calls, collation introspection, array comparisons
and containment. Both starting profiles produce the following breakdown.
Each input and its canonical SQL were described independently on 16.15.
Each record gives the PostgreSQL SQLSTATE, parameter OIDs and output
fields in that order under `native`.

| Parser judgment | Queries | PostgreSQL comparison |
|---|---:|---|
| Valid | 27 | All 27 passed Parse |
| PostgreSQL error | 11 | All 11 SQLSTATEs matched |
| Other error diagnostic | 9 | All nine failed Parse with `42883` |
| Missing parameter binding | 84 | 48 passed Parse and 36 failed |
| Unsupported | 58 | 45 passed Parse and 13 failed |

Eighteen of these reports changed in each profile. PostgreSQL confirmed
12 valid signatures and six specific errors. The other 171 reports in
each profile are unchanged. The discovery sample overlaps the parameter
tests and the fixture comparison. Its counts are separate from the
frozen statement inventories.

## Reproduction

Use the local PostgreSQL 16.15 installation and server headers matching the
[verification manifest](verification.json). Set `PG_BIN` to its binary
directory and `PRIOR` to the executable from the previous checkpoint.
The focused checks use private clusters. The routine drivers execute
only their reviewed fixtures.

```bash
dir=docs/corpus/typed-coverage-v0.37/2026-12-28-catalog-parameters
for group in session_parameters domain_metadata composite_registration visible_invocation; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
for sample in literal-contexts additional-literals session-literals parameter-literals; do
  review=()
  if [[ $sample == literal-contexts ]]; then
    review=(--reviewed-bindings "$dir/literal-contexts-changes.tsv")
  fi
  python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" "${review[@]}" \
    --inventory "$dir/$sample.tsv" --prior-binary "$PRIOR" \
    --index ".lake/$sample.tsv" --deferred ".lake/$sample-deferred.tsv" \
    --stages ".lake/$sample-stages.tsv" --changes ".lake/$sample-changes.tsv" \
    --report-json ".lake/$sample.json"
done
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json --invocations-json .lake/invocation-contracts.json
python3 scripts/audit_supplied_invocations.py --prior-binary "$PRIOR" \
  --report-json .lake/supplied-invocations.json
```
