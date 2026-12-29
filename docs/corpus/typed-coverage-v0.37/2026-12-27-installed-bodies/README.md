# PostgreSQL 16.15 installed bodies and polling

Parser `b88eb3e6` resolves the [eleven entries](../2026-12-27-argument-entry/initial-deferred.tsv)
left by `95f331b7`. The [current index](initial-deferred.tsv) contains
only its header. It tracks the default statement and direct body
profiles for the pinned PostgreSQL sources.

## Reading the numbers

A decision includes the conditions printed with it. An absent type or
schema still prevents the original statement from reaching its first
instruction in a fresh database. The body result describes a separate
installation or first use. It may be valid even when the definition fails.

| Population and profile | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| 585 direct PL/pgSQL occurrences, previous default | 335 | 239 | 11 |
| Same occurrences, current default | 339 | 246 | 0 |
| Same occurrences, explicit empty table list | 340 | 245 | 0 |
| 434 SQL declarations, default | 253 | 181 | 0 |
| Same SQL declarations, explicit empty table list | 291 | 143 | 0 |

The [source index](upstream-entries.json) records source paths, line
numbers, hashes for both spellings and the new conditions. Seven
anonymous blocks and one function initially fail with `42704`. Three
functions fail with `3F000`. All eleven retain the earlier caller in
`invocationAssurance`. The [guide](../../../plpgsql-installed-bodies.md)
shows the output at each assurance level.

| Supplied context | Bodies | Result under that context |
| --- | ---: | --- |
| hstore 1.8 and its subscript handler | 1 | An initially null map stores one key and the lookup returns `b`. |
| Two integer fields and strict multi-assignment | 2 | The first mismatched SELECT width raises `42804`, at write two or write one. |
| Positive integer and integer array domains | 4 | Two blocks succeed. Two fail with `23514` at the second write. |
| Missing trigger namespace supplied | 2 | One BEFORE INSERT appends text and preserves NULL. A different trigger reaches its end without returning and raises `2F005`. |
| Missing namespace supplied and seg already installed | 1 | The first CREATE EXTENSION raises `42710`. |
| Composite diagnostic target | 1 | Validation raises `42601`. Deferring validation moves the error to the first compilation. An integer domain succeeds. |

The [baseline](installation-probe.json) and [current replay](plpgsql-installed-bodies.json)
cover the same eleven programs and ten renamed controls in both spellings.
The replay checks the native missing prerequisite, the supplied setup,
and compilation or execution. The prior caller remains unresolved without
those conditions. The paired CLI comparison also checks the explicit
empty table profile and six exclusions.

## Spelling and session state

Across [48 additional pairs](plpgsql-installed-names.json) there are
62 distinct texts and 96 observations, with 64 valid and 32 invalid
under the reviewed setups. Ten bare reserved field references fail with
`42703` where the rendered, quoted fields work. In two more pairs the
parameter hides CURRENT in the source. Rendering drops that keyword. The
integer domain control succeeds only after rendering. Both composite
targets fail with `42601` for different reasons. Equal typed trees
alone do not establish equivalent PL/pgSQL behavior.

The two psql expansions are outside the 585 direct occurrences.
The `largeobject` block requires a relation absent from the empty
table list. The `test_extensions` block now has a conditional success
for a finite sequence of backend counts. Both run successfully in
their own upstream setup.

The [polling replay](plpgsql-polling.json) and [previous results](poll-baseline.json)
cover four pairs, 25 contexts and 22 native executions per replay.
Twelve contexts now have conditional success or a successful trace,
two report integer overflow and eleven controls remain unsupported.
The controls include malformed sequences and a loop missing its
snapshot refresh. Live PIDs and the number of refreshes before a
disconnect vary. The test checks the query, log and SQLSTATE for
each run.

## Other checks

The upstream source contains 37,807 distinct statements in 286 files.
The 37,385 accepted by PostgreSQL all have typed parses. The default
results are 9,570 valid and 27,815 invalid. The [explicit table replay](supplied-statements.json)
retains 15,881 valid and 21,504 invalid. A separate CLI sample covers
8,953 statement and 162 nested body decisions. Counts from these
overlapping populations cannot be added. The tests leave other
statements, installations and runtime states open.

The grammar replay covers 3,283 reachable productions. The initial
witnesses use 3,200 in accepted typed examples. Adding the upstream
programs and targeted witnesses raises that number to 3,273. The ten
remaining productions have native rejection examples, seven with
`0A000` and three with `42601`. The verification record lists the
individual examples. Counting productions does not prove that every
combination of them has a typed or static rule.

## Reproduction

Use PostgreSQL 16.15 with `psql`, matching server headers, `hstore`,
`seg`, psycopg, a C compiler, Bison and Perl. Set `PG_BIN` to the
PostgreSQL binary directory and run from the repository root as a user
who can start an isolated test cluster.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_plpgsql_installed_bodies_cli.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-installed-bodies.json
python3 scripts/check_plpgsql_installed_names_cli.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-installed-names.json
python3 scripts/check_plpgsql_polling_cli.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-polling.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_catalog_bodies_cli.py --local-bin "$PG_BIN" --plpgsql-report .lake/plpgsql-source-bodies.json --report-json .lake/plpgsql-catalog-bodies.json
```

For the previous observations, pass `--baseline --binary /path/to/prior/sqlean`
to the installation and polling checks with parser `95f331b7` and use
separate output files. The [verification record](verification.json)
identifies executable hashes, implementation files and test results for
this working tree.
