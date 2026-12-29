# PostgreSQL 16.15 polymorphic SQL entry

Parser `2c298dca` checks the six previously open polymorphic SQL bodies
in the [CLI sample](../2026-12-16-execution/literal-statements.tsv).
Five receive a positive result under the listed argument and installation
conditions. The sixth fails at first use on a missing relation.
The [entry guide](../../../sql-entry-family.md) gives executable examples.

## Declaration and invocation results

Each row below is one declaration. The last three columns count seven
complete calls per declaration, one each for integer, bigint, numeric,
Boolean, text, JSON and date. Arrays use the indicated element type.
The original and canonical SQL spellings contribute one result together.

| Declaration | Initial CREATE | Body condition | Valid | Invalid | Unsupported |
| --- | --- | --- | ---: | ---: | ---: |
| `app.least_accum` | `3F000` | Supply schema, MIN and LEAST | 5 | 2 | 0 |
| `app.least_trans` | `3F000` | Supply schema, project input one | 7 | 0 | 0 |
| `packed` with array seed | Success | Subscript one, MAX and GREATEST | 5 | 2 | 0 |
| `packed` with leading scalar | Success | Leading input, MAX and GREATEST | 5 | 2 | 0 |
| `greeting` | Success | Text conversion | 7 | 0 | 0 |
| `sqlean_poly` | Success | Absent FROM relation | 0 | 7 | 0 |
| **Calls** | | | **29** | **13** | **0** |

The [previous executable](vectors-before.json) decided 27 calls as valid
and nine as invalid. The [six improved calls](invocation-decisions.tsv)
are all in the two packed functions. For the array seed, text and date
now typecheck. Both functions reject Boolean and JSON with `42883`.
The [paired native replay](sql-entry-vectors.json) records SQLSTATE,
result OID and value or the first error text. All 36 earlier decisions
and all 42 native outcomes were preserved.

There are also nine controls for argument binding, bounds, empty arrays
and lookup, nine additional declaration checks, and five namespace exclusions.
A supplied schema permits a separate installation for the two qualified
functions. The initial CREATE failures remain visible. The missing relation
causes `42P01` only when the function is entered with that catalog.
A caller who has yet to select argument types still has a separate
`routine_polymorphic_invocation` obligation.

## Fixed CLI sample

PostgreSQL accepts 7,828 of the 9,067 scripts in this sample. All 8,953
top-level verdicts match the [previous checkpoint](../2026-12-27-session-bodies/README.md).
The [six changed bodies](literal-decisions.tsv) are identified by script
digest and zero-based statement index. These changes are distinct from
the six improved concrete calls.

| Sample | Valid under stated conditions | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Top-level statements on both executables | 3,147 | 5,806 | 0 |
| Previous nested body judgments | 117 | 37 | 8 |
| Current nested body judgments | 122 | 38 | 2 |

The [remaining two](literal-deferred.tsv) are PL/pgSQL signatures that
refer to `void[]` and `myint`. PostgreSQL rejects CREATE with `42704`
in the initial database. Body entry would require separate premises.

## Upstream source replay

All 37,385 accepted top-level statements from 286 PostgreSQL source files
retain their initial results of 9,570 valid and 27,815 invalid.
The [explicit empty-table profile](supplied-statements.json) also retains
all 15,881 valid and 21,504 invalid results. The declaration counts below
overlap the upstream statements and remain separate from the CLI sample.

| Source occurrences | Catalog | Valid | Invalid | Unsupported |
| --- | --- | ---: | ---: | ---: |
| 434 SQL | Initial database | 253 | 181 | 0 |
| 434 SQL | Explicit empty tables | 291 | 143 | 0 |
| 585 direct PL/pgSQL | Initial database | 311 | 226 | 48 |
| 585 direct PL/pgSQL | Explicit empty tables | 340 | 245 | 0 |

The [48 pending initial bodies](../2026-12-27-initial-bodies/initial-deferred.tsv)
include 41 declarations blocked at CREATE and seven DO blocks blocked
at compilation. Results in the explicit empty-table profile use their
own entry assumptions. The counts measure finite samples and leave
arbitrary SQL, user catalogs and runtime behavior open.

## Verification

From the repository root, use a Python environment with psycopg and
point `PG_BIN` at the PostgreSQL 16.15 executable directory.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_sql_entry_vectors_cli.py --local-bin "$PG_BIN" --report-json .lake/sql-entry-vectors.json
python3 scripts/check_invocation_supplements_cli.py --local-bin "$PG_BIN"
python3 scripts/check_polymorphic_obligations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_literal_statement_coverage.py --local-bin "$PG_BIN" --report-json .lake/literal-statement-coverage.json
```

Use `--baseline --binary /path/to/previous/sqlean` with the vector
checker to verify the exact earlier gaps. The [verification record](verification.json)
includes executable hashes, implementation digests, test results,
and the separate fresh-database comparison.
