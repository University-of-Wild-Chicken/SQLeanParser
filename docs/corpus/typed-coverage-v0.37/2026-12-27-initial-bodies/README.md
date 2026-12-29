# PostgreSQL 16.15 initial database and routine bodies

The parser with SHA-256 prefix `de528c9d` decides the body contract for
the 90 previously deferred polymorphic SQL declaration occurrences. All 90
can be installed in a fresh database. Each body judgment has a specific
domain of input types, distinct from the validity of CREATE and from any
particular caller.

| Population | Profile | Valid | Invalid | Deferred |
| --- | --- | ---: | ---: | ---: |
| 434 SQL declarations | Previous initial database | 163 | 181 | 90 |
| 434 SQL declarations | Current initial database | 253 | 181 | 0 |
| 434 SQL declarations | Explicit empty tables | 291 | 143 | 0 |
| 585 direct PL/pgSQL occurrences | Initial database | 311 | 226 | 48 |
| 585 direct PL/pgSQL occurrences | Explicit empty tables | 340 | 245 | 0 |

The numbers count occurrences in the pinned source replay. SQL includes
431 typed bodies and three [declaration-only cases](../../../sql-declaration-exclusions.md)
that PostgreSQL rejects. The 585 direct PL/pgSQL cases comprise 505 named
routines and 80 DO blocks. Two psql templates are tracked separately.
The explicit profile uses exactly `{"tables":[]}` and can require
additional assumptions. The [previous body checkpoint](../2026-12-27-body-contexts/README.md)
describes those checks.

## Polymorphic SQL

The [public interface and example](../../../sql-family-context.md) show how
to inspect a result. The [Lean certificate](../../../../SQLean/RoutineContract/InitialFamily.lean)
ties the stored source and exact public overload to a symbolic body and
a finite input domain. The domain comes from the signature before testing
the body. The [partition proof](../../../../SQLean/RoutineContract/PolymorphicFamily.lean)
gives each vector exactly one outcome and requires a nonempty admitted
set. A rejection requires a typed first failure. An unknown result cannot
be dropped to produce a smaller successful partition.

| Body rule | Occurrences | All generated vectors pass | Mixed outcomes |
| --- | ---: | ---: | ---: |
| Projections | 21 | 21 | 0 |
| Containers | 31 | 31 | 0 |
| Operators | 22 | 0 | 22 |
| Array, text and record frames | 16 | 16 | 0 |
| Total | 90 | 68 | 22 |

The [native comparison](family-summary.json) checks 678 declaration and
input pairs on both spellings. The admitted set includes all 601 members
of the previous positive families and 20 successful wider substitutions.
PostgreSQL reported 43 addition errors, eight MIN errors, two ordering
errors and one equality error with SQLSTATE `42883`. Three incompatible
result assignments produced `42P13`.

The [focused replay](sql-family-context.json) records each occurrence
and independently repeats 167 of the calls per spelling, including every
refutation and every wider success. The 90 occurrences have 86 distinct
source texts. The caller still has to choose the exact overload, pack
variadic arguments and supply any required result descriptor. A valid
body under these conditions can still fail during execution.

## PL/pgSQL entry

The [48 remaining body deferrals](initial-deferred.tsv) are unchanged.
Of the 41 named routines, 38 require an absent type and three require
an absent schema. The other seven are DO blocks. The [inline proof](../../../plpgsql-initial-inline-type.md)
rules out compilation because the first local declaration cannot resolve
its type on the initial path. The [paired replay](plpgsql-initial-inline-type.json)
confirms `42704` before entry in all seven. Supplying the type separately
led to three successful executions, two datatype mismatches and two
constraint violations.

## Separate CLI sample

The [fixed SQL literal sample](../2026-12-16-execution/literal-statements.tsv)
contains 9,067 scripts. PostgreSQL accepts 7,828 of them with 8,953
top-level statements. Their 162 nested body judgments now include
81 valid, 37 invalid and [44 deferred](literal-deferred.tsv). Six of the
valid results use the new conditional SQL rule. The deferred results
include 36 dynamic commands, six polymorphic SQL bodies and two missing
signature types. The index uses the original script digest and zero-based
statement position. These local examples form a different population
from the upstream sample.

## Verification

The 37,385 distinct PostgreSQL-accepted statements in 286 source files
retain their top-level results. Initial database checks give 9,570 valid
and 27,815 invalid. The [explicit empty-table replay](supplied-statements.json)
gives 15,881 valid and 21,504 invalid. These statements overlap the
declaration samples. The counts do not establish completeness for
arbitrary SQL, catalogs or procedural programs.

The PostgreSQL comparison with the December 11 baseline covers 21,247
statements. Its rows match the previous checkpoint after accounting
for the additional `familyContext` on 90 registration occurrences.
In this comparison, the historical `deferredBody` field identifies
the unbound invocation.

Build from the repository root. Set `PG_BIN` to the PostgreSQL 16.15
binary directory and use a Python environment with psycopg.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_sql_source_bodies.py --local-bin "$PG_BIN" --report-json .lake/sql-source-bodies.json
python3 scripts/check_sql_family_context_cli.py --local-bin "$PG_BIN"
python3 scripts/check_sql_polymorphic_families_cli.py --local-bin "$PG_BIN" --report-json .lake/sql-polymorphic-families.json
python3 scripts/check_plpgsql_source_bodies.py --local-bin "$PG_BIN" --report-json .lake/plpgsql-source-bodies.json
python3 scripts/check_plpgsql_initial_inline_type_cli.py --local-bin "$PG_BIN"
python3 scripts/check_literal_statement_coverage.py --local-bin "$PG_BIN"
```

The [verification record](verification.json) pins the executable, source
changes, tests, corpus receipts and retained artifacts.
