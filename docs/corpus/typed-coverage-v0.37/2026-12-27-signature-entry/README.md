# PostgreSQL 16.15 PL/pgSQL signature entry

Parser `45788af4` checks two kinds of PL/pgSQL body that could not be
entered in the initial database. The [signature guide](../../../plpgsql-signature-entry.md)
shows both declarations. The public CLI preserves the stock CREATE error
and checks a second installation using the **unchanged SQL**.

| Definition | Initial CREATE | Additional assumptions | Conditional result |
| --- | --- | --- | --- |
| `f() RETURNS void[]` | `42704` | Nullable integer domain `public.void`, public first | NULL of the domain's array type |
| `myinteq(myint, myint)` | `42704` | Nullable integer domain `public.myint`, default path | Boolean equality with a separate both-NULL branch |

The [registration proof](../../../../SQLean/InitialCatalog/SignatureRegistration.lean)
rules out installation in the stock catalog and checks the alternative
registration through the PL/pgSQL validator. In the array case the same
domain on the original search path still gives `42704`. The
[body proof](../../../../SQLean/PLpgSQL/SignatureEntry.lean) checks NULL
assignment and return, or derives all possible Boolean and NULL results
from the parsed branches. A symmetric COALESCE replacement removes the
single-NULL result. The proof covers every pair of nullable int4 inputs
under the stated representation and cast premises.

## Fixed CLI sample

Of 9,067 scripts, PostgreSQL accepts 7,828. All 8,953 top-level decisions
match the [previous checkpoint](../2026-12-27-polymorphic-entry/README.md).
The [two changed nested bodies](literal-decisions.tsv) retain their initial
registration errors.

| Population | Valid under stated conditions | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Top-level statements on both executables | 3,147 | 5,806 | 0 |
| Previous nested bodies | 122 | 38 | 2 |
| Current nested bodies | 124 | 38 | 0 |

All 162 nested bodies in this sample have a decision. The count includes
conditional entry judgments. For example, a valid comparison body does
not install a missing domain or decide which actual arguments a caller
will supply.

## PostgreSQL source sample

The [three changed upstream occurrences](upstream-entries.json) are at
lines 155, 228 and 265 of `expressions.sql`. Both spellings agree. The
[remaining 45](initial-deferred.tsv) include 35 named functions with
missing types, three with absent schemas and seven inline blocks with
unresolved types at compilation. All 45 still have separate conditional
facts. Each definition is counted once within this sample. The CLI and
upstream populations overlap.

| Source occurrences | Profile | Valid | Invalid | Unsupported |
| --- | --- | ---: | ---: | ---: |
| 585 direct PL/pgSQL | Previous default | 311 | 226 | 48 |
| 585 direct PL/pgSQL | Current default | 314 | 226 | 45 |
| 585 direct PL/pgSQL | Explicit empty tables | 340 | 245 | 0 |
| 434 SQL | Default | 253 | 181 | 0 |
| 434 SQL | Explicit empty tables | 291 | 143 | 0 |

Across 286 source files, all 37,385 PostgreSQL-accepted statements retain
typed syntax and their original default decisions of 9,570 valid and
27,815 invalid. The [explicit empty-table results](supplied-statements.json)
remain at 15,881 valid and 21,504 invalid. These finite measurements leave
other PostgreSQL programs, catalogs and invocation environments open.

## Independent checks

The fresh-database comparison preserved all 21,247 prior observations.
For 86 distinct SQL statements with 90 polymorphic definitions, the
historical check also verifies the family certificate for each source
location. It keeps the earlier unbound caller and both stored routine
hashes. A separate replay submitted 15,425 scripts and grammar fragments.
PostgreSQL accepted 14,925, including two empty scripts. The other 14,923
received 3,641 valid and 11,282 invalid decisions.

The generated production-pair replay tests 18,429 inputs across six
parser modes. PostgreSQL accepts 16,453. All of them have typed syntax
and three are empty scripts. In the default mode the explicit
empty-table profile gives 1,811 valid and 4,393 invalid judgments on
the 6,204 nonempty accepted inputs. The initial profile gives 949 valid
and 5,255 invalid judgments on those same inputs. This population is
separate from the 286-file source replay.

The [settings check](../../../session-lookup.md) now follows the
separate session lookup when a setting plan requests a catalog.
All 23 affected inputs in its 659-command cohort agree with both
native spellings. Nine succeed and 14 fail. The earlier prerequisite
remains in the report. These are changes to the evidence checker.

## Reproduction

The [new replay](plpgsql-signature-entry.json) and [prior replay](domain-probe.json)
cover eight declaration pairs. These include the two CLI examples,
the three upstream occurrences and three variations. They agree on
the original caller obligation, all registration observations, stored
body hashes and 76 native values across both spellings. The test also
checks seven excluded declarations and three names outside the
domain projection. All native DDL rolls back.

Use Python with psycopg and set `PG_BIN` to the PostgreSQL 16.15 binary
directory. From the repository root run

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_plpgsql_signature_entry_cli.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-signature-entry.json
python3 scripts/check_initial_signature_obligations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_literal_statement_coverage.py --local-bin "$PG_BIN" --report-json .lake/literal-statement-coverage.json
```

Run the signature checker with `--baseline --binary /path/to/previous/sqlean`
to verify the prior deferred answers. The [verification record](verification.json)
includes the executable hashes, implementation digests, grammar counts,
fresh-database comparisons and cleanup checks.
