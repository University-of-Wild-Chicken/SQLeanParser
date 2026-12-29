# PostgreSQL 16.15 named argument installations

Parser `95f331b7` checks 16 more PL/pgSQL bodies under explicit type and
input assumptions. PostgreSQL still rejects all 16 original declarations
with `42704` in a fresh database. In a separate catalog, each unchanged
declaration passes registration and validation. The body decision applies
to calls admitted by the indicated installation.

## What changed

In the [source index](upstream-entries.json), nine functions reference
domains, four take composite arguments and three take ordinary scalar
or enum inputs. The previous unresolved caller remains available under
`invocationAssurance`. A caller may specify different fields or domain
constraints. Its independent body fact retains its own assumptions.

| PL/pgSQL profile | Valid | Invalid | Unsupported | Total |
| --- | ---: | ---: | ---: | ---: |
| [Previous default](../2026-12-27-composite-return/README.md) | 319 | 239 | 27 | 585 |
| Current default | 335 | 239 | 11 | 585 |
| Explicit empty tables, both versions | 340 | 245 | 0 | 585 |

An occurrence counts once after checking the original SQL and its
canonical rendering separately. The default counts include decisions
conditional on installation and invocation. The explicit profile uses
`{"tables":[]}`. All 585 original registration outcomes and all 585
explicit profile results agree with the previous parser.

The [11 outstanding bodies](initial-deferred.tsv) comprise one function
with a missing input type, three functions with missing schemas and
seven inline blocks with missing types at compilation. This finite
sample does not establish coverage of all PostgreSQL programs.

## Evidence for the installations

The [domain](../../../../SQLean/PLpgSQL/DomainEntry.lean),
[composite](../../../../SQLean/PLpgSQL/CompositeArgument.lean) and
[scalar](../../../../SQLean/PLpgSQL/ScalarArgument.lean) certificates
link the missing signature to a second registration and the typed
argument plan. The [examples](../../../plpgsql-argument-entry.md)
explain how to inspect the judgments and reproduce boundary cases.

The [previous](argument-probe.json) and [current](plpgsql-argument-entry.json)
replays check the same declarations, catalog observations and inputs.
Three renamed examples supplement the 16 source occurrences. Each of
the 19 declarations is checked in both spellings. Three two-field
examples are also installed in reverse field order, for 44 installations
in total. The native checks inspect type identities, array companions,
routine signatures, stored body text and the PL/pgSQL validator.
The numeric OIDs belong to those temporary databases.

| Native calls across both spellings | Admitted and successful | Outside the premises | Total |
| --- | ---: | ---: | ---: |
| Upstream definitions | 242 | 28 | 270 |
| Renamed examples | 30 | 16 | 46 |
| Total | 272 | 44 | 316 |

Of the 44 boundary calls, 24 overflowed (`22003`), eight divided by zero
(`22012`), two violated a non-null constraint (`23502`) and ten violated a
check constraint (`23514`). Six separate helper controls show the effect
of an absent or altered callee. The prior integer-equality cases and six
unsafe naming controls stay outside the new argument branch.

## Other populations

All 37,807 distinct statements in 286 pinned PostgreSQL files retain
their previous results. PostgreSQL accepted 37,385, all with typed
parses. The initial judgments were 9,570 valid and 27,815 invalid.
The [explicit empty-table replay](supplied-statements.json) retained
15,881 valid and 21,504 invalid. All 434 SQL body records were unchanged,
with 253 valid and 181 invalid by default. The fixed CLI sample retained
all 8,953 statement and 162 nested body judgments. These populations
overlap and should be read separately.

## Reproduction

Set `PG_BIN` to the PostgreSQL 16.15 binary directory and install
psycopg, matching server headers, `psql`, `cc`, Bison, Perl, `hstore`
and `seg`. Run from the repository root as a user who can start a
temporary PostgreSQL cluster.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_plpgsql_argument_entry_cli.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-argument-entry.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_catalog_bodies_cli.py --local-bin "$PG_BIN" --plpgsql-report .lake/plpgsql-source-bodies.json --report-json .lake/plpgsql-catalog-bodies.json
```

Use `--baseline --binary /path/to/previous/sqlean` on the argument
check with parser `4f6e773f` to recover the prior judgments.
The [verification record](verification.json) lists input and executable
hashes, test results and replay counts.
