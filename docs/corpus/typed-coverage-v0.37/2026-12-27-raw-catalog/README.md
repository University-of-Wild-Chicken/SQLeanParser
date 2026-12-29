# PostgreSQL 16.15 raw fixtures and production witnesses

The parser at `c95d1d2c` gives a static decision for every nonempty
native success in the [supplied-catalog replay](supplied-raw.json).
All [227 previously deferred raw fixtures](../2026-12-27-generated-catalog/remaining-raw.tsv)
now have a decision. PostgreSQL confirmed 62 successes and 165 first
errors in the four focused comparisons.

## Population and assumptions

The input context is `{"tables":[],"rawModeVariables":[]}`. The extra
facts required for a decision appear in `externalConditions`. For
example, catalog lookup can assume an unmodified PostgreSQL 16.15
installation and an empty public schema. An empty list of tables alone
does not establish the available casts, role graph or function overloads.

| Population | Submitted | Accepted by PostgreSQL | Valid | Invalid | Empty | Deferred |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Distinct raw SQL fixtures | 12,844 | 12,413 | 5,374 | 7,039 | 0 | 0 |
| Production witnesses | 2,581 | 2,512 | 556 | 1,954 | 2 | 0 |
| Total | 15,425 | 14,925 | 5,930 | 8,993 | 2 | 0 |

The driver takes the first occurrence of each SQL string among 12,978 raw
fixtures. It then adds one entry per production witness. PostgreSQL's raw
parser, pinned to `f0595c3d839debdb140903621c1b44a4f4d86256`, supplies
syntax acceptance, statement counts and fragment tags. The 500 native
rejections are outside the static denominator. The full replay never
executes the fixture SQL.

The [comparison against the preceding parser](supplied-probes.json)
checks both executables on every native success. All 14,925 typed results
preserve the syntax tree and canonical SQL. Static reports match exactly
on 14,698 inputs. The remaining 227 all previously reported unsupported.

## What changed

| Previously deferred group | Valid | Invalid | PostgreSQL evidence |
| --- | ---: | ---: | --- |
| [Casts and transforms](../../../cast-lookup.md) | 10 | 79 | [Directed casts, protection and notices](cast-lookup.json) |
| [Role and object edits](../../../role-edit-lookup.md) | 28 | 34 | [Role settings, membership and routine metadata](role-edit-lookup.json) |
| [Queries inside utility statements and WITH](../../../source-lookup.md) | 0 | 41 | [First error and location in analysis](source-lookup.json) |
| [Query and CALL analysis](../../../describe-lookup.md) | 23 | 11 | [Parse errors and descriptors](describe-lookup.json) |
| [Inline PL/pgSQL SET](../../../describe-lookup.md#a-bounded-plpgsql-setting-transition) | 1 | 0 | [Current and committed setting](describe-lookup.json) |

The [per-input decisions](raw-decisions.json) include the SQL, canonical
form, full static answer and zero-based `nativeIndex` in the corresponding
report's `records` array. Every new result retains its prior diagnostic.
All 192 earlier `staticContract` values are unchanged. Both assurance levels
agree on outcomes, first errors and output descriptors. The implicit
initial database agrees on this subset after mapping the earlier
`membership.cycle` diagnostic to `0LP01`.

Supplying just `{"tables":[]}` also decides these 227 fixtures. It gains
226 decisions because its earlier closed-query rule already handled
the inline SET block. With an empty variable list the new rule also
records the session effect, changing the value from 1 to 50 on commit
and restoring 1 on rollback.

Four additional calls per fixture test the limits of the fallback. A caller
can provide an explicit parameter type, declare a namespace, request
syntax only or set the checker depth. The original and current binaries
gave identical JSON for all 908 comparisons. In particular, declaring
only `typeNamespaces: ["public"]` alongside empty tables leaves all 227
cases open.

### Checks outside the fixtures

* A shared parameter can be compared with two different catalog types.
  Five probes exposed an incorrect inference order. The target list now
  fixes the type before WHERE. All 324 applicable cases among 660 query
  variants matched PostgreSQL on both SQL spellings. The comparison stops
  at Parse and Describe, including for backend-management calls.
* After checking authority, ALTER GROUP resolves all members before
  checking membership cycles. A missing second member takes precedence
  over a first member that would create a cycle. The general role checker
  now enforces this order in both explicit and initial catalogs.
* The cast test checks 1,058 directed DROP commands on 23 scalar types
  with and without IF EXISTS. A separate comparison checked 572 applicable
  cases among 960 modifier, handler and language variants.
* Another 187 of 266 role and object variants exercised the new rules.
  Across 80 additional wrapped queries, 55 gained a decision and 25 kept
  their earlier result. These controls can overlap other samples.

## What remains

These are finite samples. Native-accepted typed witnesses exercise 3,200
of 3,283 reachable grammar productions. Additional controls and upstream
SQL raise the observed count to 3,273. A production witness cannot cover
every combination of nested commands, names, settings and catalog states.

The [production-pair replay](production-pairs.json) still decides all
16,450 nonempty native successes across six grammar modes. The [upstream
replay](supplied-statements.json) preserves 15,881 valid and 21,504 invalid
answers on all 37,385 accepted statements with an empty table list.
The distinct fixture, production-pair and upstream totals overlap.

The direct body checks count definition occurrences. With empty tables,
434 SQL bodies have 291 valid and 143 invalid answers. Among 585 PL/pgSQL
bodies, 232 are valid, 172 invalid and [181 remain deferred](remaining-plpgsql.tsv).
These bodies are a separate population from the standalone DO block above.
The initial database resolves 141 of those 181 under its own assumptions.

| Still deferred in the supplied profile | Initial valid | Initial invalid | Initial deferred |
| --- | ---: | ---: | ---: |
| Trigger transfers | 15 | 19 | 0 |
| Trigger fields | 22 | 0 | 1 |
| Row results | 0 | 0 | 18 |
| Cursor consumers | 13 | 1 | 0 |
| Callee lookup | 3 | 11 | 0 |
| Other | 30 | 27 | 21 |
| Total | 83 | 58 | 40 |

The [40 cases deferred in both contexts](deferred-in-both.tsv) include
18 row results, nine domain inputs, six scalar inputs, four composite
inputs and one each for trigger fields, extension entry and compile-time
binding. The two psql templates are separate. Acceptance of a definition
alone does not determine a later call or trigger firing.

## Reproduction

The [verification record](verification.json) pins the local working tree
to base commit `3bbe0db7`, the executable hashes, Lean source inventory,
test drivers and reports. Run these commands with psycopg available and
`PG_BIN` set to the PostgreSQL 16.15 binary directory.

```sh
python3 scripts/check_supplied_raw_cli.py --local-bin "$PG_BIN" --report-json supplied-raw.json
for name in cast role_edit source describe
do
  python3 "scripts/check_${name}_lookup_cli.py" --local-bin "$PG_BIN"
done
```

For the differential replay, set `PRIOR` to the executable identified by
`priorParserSha256`. Each focused check also supports `--baseline --binary "$PRIOR"`.

```sh
python3 scripts/audit_supplied_probes.py --baseline "$PRIOR" --local-bin "$PG_BIN" \
  --report-json supplied-probes.json
```

## Verification

The warning-as-error build completed 2,961 jobs. Both Lean suites,
the Lean trust check, 1,577 Python tests and 89 fixture checks passed.
All 138 integration checks passed, including the 21,247-case fresh
comparison against the December 11 registry. The verification record
retains the earlier attempts for five tests whose expectations were
updated. The single-parser replay and the two-parser comparison produced
the same digest for all current receipts.

Cleanup removed 16,278 ignored Lean intermediates (2,679,829,514 bytes).
The next scan found none. All four executable hashes matched. The
retained parser passed 252 smoke checks and reproduced the 227 new
answers on both source and canonical SQL.
