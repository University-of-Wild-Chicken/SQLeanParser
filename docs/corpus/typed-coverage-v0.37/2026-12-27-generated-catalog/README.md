# PostgreSQL 16.15 generated scripts and type names

The local parser `1d1bb8aa` decides every nonempty PostgreSQL-accepted
input in the six-mode production-pair sample under the stated catalog
conditions. The [previous parser](../2026-12-27-definitions-and-lookups/README.md)
deferred 265 scripts and 349 type names in the same sample.

## What changed

With `{"tables":[],"rawModeVariables":[]}`, the [production-pair replay](production-pairs.json)
has 18,429 inputs and 16,453 native successes. Three successes are empty
scripts. The following counts exclude those three.

| Grammar mode | Nonempty accepted | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: | ---: |
| Default script | 6,204 | 1,811 | 4,393 | 0 |
| Type name | 462 | 106 | 356 | 0 |
| PL/pgSQL expression | 9,776 | 143 | 9,633 | 0 |
| PL/pgSQL assignments, all three modes | 8 | 0 | 8 | 0 |
| Total | 16,450 | 2,060 | 14,390 | 0 |

The [script comparison](generated-scripts.json) checks both parsers
on each of the 6,204 nonempty default-mode scripts. The 5,939 earlier
judgments are identical. Every changed script keeps its typed tree,
canonical SQL and the earlier `staticContract`. The new decision adds
assumptions in `externalConditions`. For instance, an empty table list
alone cannot show that the server has no security label provider.

| Newly decided scripts | Valid | Invalid | Evidence |
| --- | ---: | ---: | --- |
| [Object addresses](../../../stock-addresses.md) | 7 | 94 | [Catalog addresses and descriptions](stock-addresses.json) |
| Security labels | 0 | 34 | [Provider selection](stock-addresses.json) |
| Owners | 0 | 29 | [Ownership lookup](stock-addresses.json) |
| [Guarded table declarations](../../../definition-lookup.md) | 8 | 24 | [Table and storage effects](definition-lookup.json) |
| Text search and collation copies | 0 | 27 | [Namespace checks](definition-lookup.json) |
| [Role membership and settings](../../../role-routine-lookup.md) | 5 | 17 | [Roles and notices](role-routine-lookup.json) |
| Routine removals | 3 | 9 | [Overloads and missing names](role-routine-lookup.json) |
| CALL and foreign wrappers | 0 | 6 | [Argument and target lookup](role-routine-lookup.json) |
| RESET ALL and aggregate removal | 2 | 0 | [No-op effects](role-routine-lookup.json) |
| Total | 25 | 240 | |

The three native comparisons bind the reviewed original and canonical
forms before executing SQL in disposable PostgreSQL 16.15 clusters.
Each of the 265 results matches native success or the first SQLSTATE.
The [fresh database comparison](candidate-fresh.json) agrees on these
same inputs. It maps the existing `membership.cycle` diagnostic to
`0LP01`. In the full script sample, the independent initial catalog has
949 valid and 5,255 invalid results. The supplied profile can assume
application objects that are absent from that initial catalog.

### Failure order

* In six generated ALTER TEXT SEARCH CONFIGURATION commands the server
  reports `42704` for an absent configuration in a missing schema.
  The fresh checker formerly returned `3F000`. The explicit text search
  state follows the same correction. A dictionary in a missing schema
  still produces `3F000`.
* On a permanent table, PostgreSQL opens an ordinary LIKE source before
  validating ON COMMIT. With a missing source the error is `42P01`.
  For a partition it checks the same ON COMMIT restriction before
  opening the parent, so the error is `42P16`. The
  [definition test](../../../../scripts/check_definition_lookup_cli.py)
  also checks the lifetime of a temporary heap across a real commit.

### Type identities

The [type-name comparison](generated-types.json) keeps 113 earlier
results unchanged. The [standalone rule](../../../raw-type-requirements.md)
specializes the unresolved plan with a named database, schema inventory
and effective type path. Three of the 349 newly decided names refer to
the stock types `xml`, `unknown` and `trigger`. The other 346 fail
with `42704` (338), `3F000` (7) or `0A000` (1).

The [native check](../../../../scripts/check_initial_raw_types_cli.py)
compares both spellings against the server's type lookup, including
type OIDs, modifiers and SETOF flags. Setting `rawModeInitialTypes`
to false keeps all 349 original open plans available. Installing the
requested user-defined types on a public-first path changes the lookup
outcomes. Explicit inventories and temporary-schema controls test
where a stock assumption would be unsound.

## Upstream statements and routine bodies

The source is PostgreSQL 16.15 at
`f0595c3d839debdb140903621c1b44a4f4d86256`. All 37,385 native successes
among the 37,807 distinct statements from 286 files have typed trees.
The [empty table list replay](supplied-statements.json) preserves
15,881 valid and 21,504 invalid results. All first diagnostics, output
columns and collations match the prior parser. The implicit database
still yields 9,570 valid and 27,815 invalid results.

The routine-body checks count occurrences. This is a different
population from the standalone statements and the grammar fragments.
The 434 SQL definitions retain 291 valid and 143 invalid decisions in
the supplied profile. Its 585 direct PL/pgSQL bodies retain 232 valid,
172 invalid and [181 deferred](remaining-plpgsql.tsv) results. The
two psql templates are separate.

| PL/pgSQL with empty tables | Initial valid | Initial invalid | Initial deferred |
| --- | ---: | ---: | ---: |
| Valid | 224 | 5 | 3 |
| Invalid | 4 | 163 | 5 |
| Deferred | 83 | 58 | 40 |

The initial body judgments can rely on different caller arguments,
trigger contexts or catalog contents. Forty occurrences still need
more information in both profiles. The supplied profile alone leaves
181 open, representing 179 distinct SQL texts. Outer statement
acceptance cannot establish that a later invocation will succeed.

## Raw fixtures and production witnesses

The [supplied probe comparison](supplied-probes.json) uses the same
explicit empty table and variable lists as the production-pair check.
It takes the first occurrence of each SQL text among 12,978 raw fixtures,
then adds the production witnesses as their own group. PostgreSQL's raw
parser accepted 14,925 of the 15,425 inputs. It supplied a grammar check
only. This audit never executes fixture SQL.

| Input group | Submitted | Native accepted | Prior deferred | Now valid | Now invalid | Empty | Still deferred |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Distinct raw fixtures | 12,844 | 12,413 | 492 | 5,312 | 6,874 | 0 | 227 |
| Production witnesses | 2,581 | 2,512 | 382 | 556 | 1,954 | 2 | 0 |

All 14,925 typed results retain the same syntax and canonical form.
There are 14,278 identical static results and 647 new decisions.
Among the 265 new raw decisions, 27 are valid and 238 invalid. Among
the 382 new witness decisions, seven are valid and 375 invalid.

Across all three samples, **880 distinct inputs gained a decision**.
The key is the grammar mode and exact source SQL. The witnesses repeat
43 generated scripts and 338 generated type names. Both static answers
match on every overlap, before and after the change. None of the 265
new raw decisions duplicates a generated change. The combined result
is 531 scripts (52 valid, 479 invalid) and 349 type names (three valid,
346 invalid).

The [227 remaining raw inputs](remaining-raw.tsv) include 89 conversion
prerequisites, 35 role lookups and 18 destination checks. The final
column contains each SQL text as a JSON string. A dash denotes a missing
field. The separate [fresh replay](../../../../scripts/check_fresh_static_replay.py)
uses the implicit initial database for scripts and explicitly enables
stock types for fragments. That context yields 3,641 valid results,
11,282 invalid results and two empty scripts across the same native
successes.

The grammar reaches 3,283 source productions. Native-accepted typed
witnesses exercise 3,200 of them. Including additional controls and
upstream examples brings this to 3,273. These production counts measure
syntax exercised by the sample. Static decisions for a witness do not
settle every possible combination of rules or catalog states.

## Reproduction and controls

The [verification record](verification.json) binds the executable hashes,
Lean input inventory, test scripts and reports to a local working tree
based on `3bbe0db7`. Use the PostgreSQL 16.15 binary directory as
`PG_BIN` and the preceding executable with the recorded SHA-256 as
`PRIOR`. Run the [probe audit](../../../../scripts/audit_supplied_probes.py)
and native checks from the repository root with psycopg available.

```sh
python3 scripts/audit_supplied_probes.py --baseline "$PRIOR" \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" --report-json supplied-probes.json
for check in stock_addresses definition_lookup role_routine_lookup
do
  python3 "scripts/check_${check}_cli.py" --local-bin "$PG_BIN" --binary "$PRIOR" --baseline
  python3 "scripts/check_${check}_cli.py" --local-bin "$PG_BIN"
done
python3 scripts/check_initial_raw_types_cli.py --local-bin "$PG_BIN"
python3 scripts/check_postgresql_production_pairs_cli.py --local-bin "$PG_BIN" \
  --report-json production-pairs.json
```

Additional comparisons probe names and catalog assumptions beyond the
generated inputs. The [renamed address checks](rename-audit.json) change
131 object references. The address test also checks 60 operations on
members of the installed PL/pgSQL extension and 18 other controls.
The table replay compares 96 applicable cases among 195 variants and
16 further controls. The [role and routine comparison](offcases.json)
covers 194 applicable cases among 441 typed inputs, with 37 successes
and 157 refusals. These controls overlap the main sample.

## Verification

The warning-as-error build completed 2,953 jobs. Both Lean suites,
the trust check, 1,577 Python tests, 89 fixture checks and 137 integration
checks passed. The integration record includes earlier failures where
a test still expected a deferred result. The updated checks validate the
new outcomes and their prerequisites. The fresh database comparison
against the December 11 registry covered 21,247 cases.

Cleanup removed 16,234 ignored Lean intermediate files (2,674,565,765
bytes). A second scan found none. All four retained executable hashes
matched after cleanup. The retained parser passed 252 smoke checks and
reproduced the 265 changed generated scripts and 349 changed type names
in both source and canonical form.
