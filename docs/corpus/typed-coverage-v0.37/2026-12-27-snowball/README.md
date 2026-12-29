# PostgreSQL 16.15 installation SQL and stock text search

The public parser built typed ASTs for **753 distinct statements** from
five SQL files shipped with the server. The new text search rules resolve
**172 previously unsupported statements** in each of two catalog contexts.
The same 172 statements changed in both. The other 581 retain their
previous static results. The [statement index](bootstrap.tsv) pairs the
old and new status with source locations, SQL hashes, native node types,
raw tree comparisons and diagnostics.

## Outer statements

| Catalog input | Valid before | Valid now | Invalid before | Invalid now | Unsupported before | Unsupported now |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Default | 110 | 198 | 331 | 415 | 312 | 140 |
| Explicit `{"tables":[]}` | 164 | 252 | 326 | 410 | 263 | 91 |

Each row covers the same 753 inputs under that profile's rules. Invalid
means the checker makes a negative decision. The two profiles can have
different prerequisites. The [remaining statements](remaining.tsv) list
162 distinct inputs, including 69 unsupported in both. The default
backlog contains 87 grants or revokes, 30 function declarations, 18 views,
three domains and two rules. The explicit backlog contains 16 grants or
revokes, 52 function declarations, 18 views, three domains and two rules.

The files contain 197 statements in `information_schema.sql`, 201 in
`snowball_create.sql`, 110 in `system_constraints.sql`, 143 in
`system_functions.sql` and 102 in `system_views.sql`. The
[bootstrap driver](../../../../scripts/check_postgresql_bootstrap_cli.py)
checks their hashes, statement boundaries and typed outcomes. PostgreSQL
accepted both spellings of all 753 through the raw parser. Original and
rendered SQL have identical SQLean ASTs and native root tags. Native raw
trees differ for 116 inputs. These comparisons do not establish semantic
equivalence. On line 43 of `information_schema.sql` the default result for
`_pg_expandarray` preserves a different stored SQL string after rendering.
Its outer declaration is valid, but the nested body still needs a contract.

## What the server executed

The [Snowball check](../../../../scripts/check_initial_snowball_cli.py)
executes just the 201 Snowball statements and 48 controls in their original
and rendered forms. It uses an initialized, disposable UTF8 database as
the bootstrap superuser. Each spelling runs in a separate rolled-back
transaction. The server has already installed the stock configurations.
The first `SET` cannot influence subsequent commands. Unqualified creation
uses the empty `public` schema, while existing objects resolve first in
`pg_catalog`. This test does not simulate a sequential run of initdb.

| Snowball file | Successful | Rejected |
| --- | ---: | ---: |
| Existing SET and configuration checks | 29 | 0 |
| C handlers, template and dictionaries | 31 | 0 |
| Comments | 57 | 0 |
| ADD MAPPING on installed tokens | 0 | 84 |
| Total | 117 | 84 |

All 84 failures matched SQLSTATE `23505`. The 48 controls add 29 successes
and 19 failures across seven SQLSTATEs. The [observations](text-search.json)
include catalog values, ordered dictionary chains, descriptions, handler
rows and the pinned installation inputs. The driver checks the declarative
and executable CLI tiers against these observations under both profiles.
The [usage guide](../../../stock-text-search.md) explains the assumptions,
including symbolic fresh object identities and custom catalog exclusions.

## Reproduction

Use the [CI](../../../../.github/workflows/ci.yml) PostgreSQL 16.15 packages,
headers, Python environment and compiled SQLean binaries. From the
repository root, set `PG_BIN` to the matching server binary directory.

```sh
python3 scripts/check_postgresql_bootstrap_cli.py --local-bin "$PG_BIN" --report-json .lake/postgresql-bootstrap.json
python3 scripts/check_initial_snowball_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-snowball.json
```

The prior parser digest starts with `b88eb3e6`. The new digest starts with
`89843335`. [Verification](verification.json) records full hashes and
regression checks. To reproduce the earlier matrix, pass `--baseline`
and `--binary PATH` to the bootstrap driver with the prior executable.

The [previous upstream body checkpoint](../2026-12-27-installed-bodies/README.md)
and the 37,385 native-accepted regression statements use separate input
populations. The latter retain 9,570 positive and 27,815 negative initial
decisions. The [explicit schema replay](supplied-statements.json) preserves
15,881 positive and 21,504 negative decisions on those same statements.
None of these finite replays establishes full PostgreSQL 16 coverage.
