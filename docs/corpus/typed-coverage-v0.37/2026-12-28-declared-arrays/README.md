# Array predicates, declared parameters and PL/pgSQL registration

For a query such as

```sql
SELECT $1 = ANY($2);
```

PostgreSQL compares the left operand with one **element** of the right
operand. With both types unknown, text equality fixes the parameters to
`text` and `text[]`. The output is Boolean. If the same parameter replaces
both operands, PostgreSQL reports conflicting type deductions (`42P08`).
The [Lean checks](../../../../Tests/SessionParameters.lean) cover both cases.

The [parameter analysis](../../../../SQLean/InitialCatalog/SessionParameters.lean)
also follows `SOME`, `ALL`, nested array constructors and casts. It checks
each expression in transformation order, even when the only array or
session function appears in `WHERE`, `ORDER BY`, `OFFSET` or `LIMIT`.
The stock array rules cover Boolean, `integer`, `bigint`, `name`, `text`
and `oid`. A subquery on the right or a user-defined operator requires
separate analysis.

## Inferred types

The [comparison](quantified-parameters.json) contains 1,998 quantified
comparisons, 2,199 constructor and operator queries, and 77 expressions
without parameters. The [driver](../../../../scripts/check_quantified_parameters_cli.py)
submits the original and canonical SQL to PostgreSQL 16.15. It describes
prepared statements without executing them. The following counts apply
separately to a fresh catalog and an explicit empty table list
(`{"tables":[]}`).

| Previous contract | Now valid | Now invalid | Changed |
|---|---:|---:|---:|
| Unsupported | 208 | 471 | 679 |
| Missing parameter binding | 1,236 | 2,337 | 3,573 |

The other 22 reports stayed unchanged. Across all 4,274 queries,
1,452 successful descriptions matched, 2,809 rejections matched the
PostgreSQL SQLSTATE and 13 rejections retained a more general diagnostic.
All 4,274 reports for a schema with an extra variable kept their previous
digest. The driver also made 208 direct assurance checks.

In a [separate clause sample](session-clauses.json), 39 of 53 query pairs
changed in each catalog. Seven had been unsupported and 32 had reported
missing bindings. PostgreSQL accepted 24 and rejected 15. The independent
checker now also accepts two valid predicates in `WHERE`. The
[driver](../../../../scripts/check_session_clauses_cli.py) retains 162
reports for controls and other schema contexts. The samples can overlap.

## Declared types and independent checking

With `--param-types`, the entire parameter vector must be present. The
[earlier 16 vectors](session-boundaries.json) include nine valid
containment queries previously rejected under `--assurance checked`.
All nine now pass. Six complete invalid vectors and one intentionally
short vector remain rejected. PostgreSQL's protocol permits inference
beyond a supplied prefix. The CLI treats a declared list as complete.

The [declared comparison](declared-predicates.json) tests 369 combinations
of query and type vector, including array pairs, scalar comparisons with
`oid` and predicates on `jsonb`, ranges, multiranges and `tsquery`.
Both assurance modes agree with PostgreSQL on the 136 accepted cases
and 233 operator errors (`42883`). The counts below compare one report
per case with the [previous reports](declared-prior.tsv).

| Assurance | Change | Cases |
|---|---|---:|
| Contract | Unsupported to valid | 40 |
| Contract | Unsupported to invalid | 54 |
| Contract | Invalid to valid | 8 |
| Contract | Unchanged | 267 |
| Checked | Rejected to checked | 122 |
| Checked | Rejected with a different report | 54 |
| Checked | Unchanged | 193 |

The [driver](../../../../scripts/check_declared_predicates_cli.py) compares
both spellings, catalogs and assurance modes in 2,952 direct checks.
A stock OID parameter must occur in the query. The unqualified type
`oid` and `pg_catalog.oid` have the same stock identity. Twelve further
checks guard the boundaries for `private.oid`, missing slots and extra
schema inputs. The [checked interface](../../../../SQLean/Assurance.lean)
requires a successful output derivation before accepting a previously
rejected predicate. A checker acceptance and a declarative derivation
remain distinct evidence in the public JSON.

## Routine creation and invocation

The [registration rule](../../../../SQLean/RoutineContract/RegistryTargets.lean)
checks a PL/pgSQL definition and its registry copy separately. Both must
compile to the same block and catalog attributes, allowing each to retain
its own source text. The certificate proves that each target call sees
the single installed routine. This assumes a vacant destination at
creation and a complete supplied registry at invocation. Other routines
with disjoint names in the same schema are supplied after creation.
Their validation remains external.

The [routine comparison](visible-invocation.json) preserves all 91 earlier
invocation decisions and adds four probes. Four previously unresolved
registrations and the four probes now have valid creation judgments.
Of those eight calls, five succeed, one fails with `42804` and two fail
with `42883`. The [driver](../../../../scripts/check_visible_invocation_cli.py)
executes the reviewed fixtures in a private cluster. It checks 198 native
calls across 95 contexts, 1,068 direct assurance results, 23 boundary
controls and 190 deferrals with richer inputs.

## Statement replay

Each inventory below counts outer statement occurrences, independent
of setup in the originating test. The inventories have disjoint script
digests. Both runs of each inventory produced identical results.

| Inventory | Fresh valid / invalid | Explicit empty valid / invalid |
|---|---:|---:|
| [Main 11,026](literal-contexts.json) | 4,606 / 6,420 | 5,181 / 5,845 |
| [Follow-up 104](additional-literals.json) | 47 / 57 | 35 / 69 |
| [Session 37](session-literals.json) | 23 / 14 | 20 / 17 |
| [Parameters 18](parameter-literals.json) | 8 / 10 | 3 / 15 |
| [Arrays 11](array-literals.json) | 4 / 7 | 1 / 10 |
| [New driver literals 5](declared-literals.json) | 0 / 5 | 0 / 5 |

The only [changed statement](literal-contexts-changes.tsv) is
`SELECT ARRAY[$1]`. PostgreSQL infers parameter type `text` (OID 25)
and result type `text[]` (OID 1009). The five new driver literals lack
their original caller or parameter context in this replay.

The [additional input comparison](additional-comparison.json) checks
5,323 typed inputs, including inputs the raw PostgreSQL parser rejects.
Its only correction is `SELECT $1,ARRAY[$2]`. Both parameters infer to
`text`, giving a `text` and a `text[]` column. The query occurs as a
routine body in a test driver. Here it is analyzed as a standalone
statement. The [quantified driver](quantified-parameters.json) records
four native descriptions and 16 direct assurance checks for the two
inventory corrections separately from the 4,274 generated queries.

There are still [146 conditional invocation judgments](invocation-contracts.json)
across [78 occurrences](open-statements.json). With the [145 supplied
contexts](supplied-invocations.json), 138 calls succeed and seven fail.
All 116 separately reported registrations remain valid. Dynamic SQL,
polymorphic arguments and catalog-dependent behavior still require
concrete inputs. These finite replays leave general PostgreSQL coverage open.

## Local fixtures

The [local fixture comparison](fixture-parameters.json) isolates 26
changed reports among 8,967 typed statements. Each had previously
reported a missing parameter binding. PostgreSQL accepts 19 of them.
Three fail because neither operand fixes the operator overload
(`42725`). Four fail because a parameter under `IS NOT NULL` has
no type constraint (`42P18`). For example, in

```sql
SELECT $1 IS NOT NULL AS v WHERE CAST(NULL AS integer[]) IS NULL;
```

the cast in the filter supplies no information about `$1`. The
[fixture driver](../../../../scripts/check_local_fixture_coverage.py)
checks these cases and the three earlier parameter corrections through
PostgreSQL Parse and Describe. The other 8,941 decisions are unchanged.

Fixture `t8518` is also input `r6831` in the fresh raw-action and
production-witness replay. The single correction there is
`SELECT $1::TEXT[]`. Both its parameter and output have OID 1009. Of
14,925 accepted inputs, 3,642 are valid, 11,281 are invalid and two are
empty scripts under the pinned starting contexts.

## Remaining literal inputs

The [range and text-search driver](../../../../scripts/check_range_search_cli.py)
checks 489 cases in two spellings. A supplied search dictionary now has
explicit controls for its presence and absence. Four other expressions
retain the `literal_input` deferral on both parser revisions. PostgreSQL
rejects them at analysis time.

| Expression | PostgreSQL SQLSTATE |
|---|---|
| `'{,}'::int4multirange` | `22P02` |
| `int4range(1,5) @> '[-2147483648,2147483647]'` | `22003` |
| `plainto_tsquery('english','foo bar') \|\| 'bad &'` | `42601` |
| `ts_lexize('"no_dict"','word')` | `42704` |

## Reproduction

Use the built CLI, the CI Python dependencies and PostgreSQL 16.15 with
matching headers. Set `PG_BIN` to its binary directory and `PRIOR` to the
[previous executable](../2026-12-28-session-arrays/verification.json).
The [manifest](verification.json) identifies the local binaries, source
changes, tests and reports for this pass.

```bash
dir=docs/corpus/typed-coverage-v0.37/2026-12-28-declared-arrays
for group in session_boundaries session_clauses quantified_parameters declared_predicates visible_invocation; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
for sample in literal-contexts additional-literals session-literals parameter-literals array-literals declared-literals; do
  review=()
  if [[ $sample == literal-contexts ]]; then
    review=(--reviewed-bindings "$dir/literal-contexts-changes.tsv")
  fi
  python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
    --inventory "$dir/$sample.tsv" --prior-binary "$PRIOR" "${review[@]}" \
    --index ".lake/$sample.tsv" --deferred ".lake/$sample-deferred.tsv" \
    --stages ".lake/$sample-stages.tsv" --changes ".lake/$sample-changes.tsv" \
    --report-json ".lake/$sample.json"
done
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json --invocations-json .lake/invocation-contracts.json
python3 scripts/audit_supplied_invocations.py --prior-binary "$PRIOR" \
  --report-json .lake/supplied-invocations.json
```
