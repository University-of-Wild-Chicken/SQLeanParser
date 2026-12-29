# PostgreSQL 16.15 installation privileges, functions, domains and rules

The default profile now decides **735 of 753** installation statements.
The explicit empty-table profile decides **713 of 753**. Both profiles
produce typed ASTs for every input. This comparison uses the same five
hash-pinned files and statement boundaries as the
[Snowball checkpoint](../2026-12-27-snowball/README.md).

| Catalog input | Valid before | Valid now | Invalid before | Invalid now | Unsupported before | Unsupported now |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Default | 198 | 318 | 415 | 417 | 140 | 18 |
| Explicit `{"tables":[]}` | 252 | 301 | 410 | 412 | 91 | 40 |

The [statement index](bootstrap.tsv) records the old and new diagnostics,
raw node type, source line, hashes and execution SQLSTATE. The
`executedSqlstate` field covers the 122 new default decisions. A dash
marks inputs outside that comparison. Invalid is a negative judgment.
The denominator counts each source statement once per profile.

## Native checks

The database already contains the objects installed by initdb. Each
command runs in a separate rolled-back transaction as the bootstrap user
in UTF8 database `postgres`. Lookups see `pg_catalog` first. Unqualified
creations target the empty `public` schema. These tests describe independent
commands after initialization. A sequential bootstrap would require carrying
schema, role and configuration changes from one statement to the next.

| Contracts and server observations | Installation statements | PostgreSQL successes | PostgreSQL errors | Extra controls |
| --- | ---: | ---: | ---: | ---: |
| [Direct and column privileges](initial-stock-acl.json) | 87 | 87 | 0 | 28 |
| [Internal functions](initial-internal.json) | 30 | 30 | 0 | 8 |
| [Information schema domains](initial-installed-domain.json) | 3 | 3 | 0 | 6 |
| [Settings rules](initial-settings-rule.json) | 2 | 0 | 2 | 11 |
| Total | 122 | 120 | 2 | 53 |

The native comparison covers both spellings of the 122 source statements
and 53 controls, for 350 separate executions. It checks the public typed
interface and both assurance tiers. Another inventory check exercises
140 tables and views and 62 functions in two rolled-back batches, one per
spelling. It compares their complete projected grants with the initial
snapshot.

* Of the 87 GRANT and REVOKE commands, 86 leave the projected ACLs unchanged.
  The exception is `system_views.sql` line 1325. Revoking table rights on
  `pg_subscription` also removes all 16 public column grants.
* All 30 internal declarations create public functions with the same
  projected signatures and attributes as their installed counterparts.
  PostgreSQL confirms 51 default expressions. The checks include OUT
  parameters, VARIADIC arrays, set results and internal link names that
  differ from the SQL names. This is registration evidence only.
* The three domain registrations cover the `name` base type,
  `CURRENT_TIMESTAMP(2)` and an explicitly collated varchar membership
  check. The two existing UPDATE rules on `pg_settings` both produce
  duplicate-rule SQLSTATE `42710`.
* All 122 statements were previously unsupported in the default profile.
  The other 631 default receipts were unchanged. With an explicit empty
  table list, 71 routine grants already had conditional contracts. They
  kept those results. The remaining 51 received 49 new positive decisions
  and two rejections. The comparison checks source and rendered forms,
  including the previous diagnostic and any earlier prerequisites.

## Limits and remaining work

The [open index](remaining.tsv) contains 40 distinct statements. Eighteen
views remain unsupported in both profiles. Sixteen need table-function
descriptors and two need system catalog facts. The explicit profile also
has 22 function declarations awaiting signature or invocation checks.
The default profile separately defers the SQL body of `_pg_expandarray`
on line 43 of `information_schema.sql` inside a valid declaration.

The [native view inputs](initial-system-view-inputs.json) record a separate
comparison for the 18 open views. Both spellings created all 18 in
isolated transactions. All 224 column descriptors matched their installed
counterparts. The 16 views with functions in FROM use nine routines with
129 named OUT fields. Eight routines return sets. `pg_stat_get_wal_receiver`
returns a single record. This check adds no static decisions.

Original and rendered SQL have identical typed ASTs and matching native
root tags for all 753 statements. Native raw trees differ for 116 inputs.
Rendering also changes the stored SQL string of `_pg_expandarray`.
These results do not establish semantic equivalence or full syntax coverage.

The independent upstream regression population still has 37,385
native-accepted statements with initial decisions of 9,570 valid and
27,815 invalid. The [explicit replay](supplied-statements.json) retains
15,881 valid and 21,504 invalid. Those percentages do not transfer to
installation scripts, extension SQL or arbitrary user programs.

## Reproduction

The [examples](../../../installed-privileges.md) explain catalog precedence,
registration results and the numeric storage fix. The
[verification record](verification.json) ties the results to the source
and executable digests. The previous parser starts with `89843335` and
the current parser starts with `9814bdc7`.

Use the [CI](../../../../.github/workflows/ci.yml) PostgreSQL 16.15 server,
headers and Python dependencies. With a built parser, set `PG_BIN` to
the matching server binary directory and run these commands from the
repository root.

```sh
python3 scripts/check_postgresql_bootstrap_cli.py --local-bin "$PG_BIN" --report-json .lake/postgresql-bootstrap.json
python3 scripts/check_initial_stock_acl_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-stock-acl.json
python3 scripts/check_initial_internal_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-internal.json
python3 scripts/check_initial_installed_domain_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-installed-domain.json
python3 scripts/check_initial_settings_rule_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-settings-rule.json
python3 scripts/check_initial_system_view_inputs_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-system-view-inputs.json
python3 scripts/check_privilege_calls_cli.py --local-bin "$PG_BIN"
```

To recover the previous matrix, pass `--binary PATH --before-privileges`
to the bootstrap driver with the Snowball executable. The older
`--baseline` option still targets the original pre-Snowball executable.

The privilege-call check keeps the successful `1e5::int` cast control and
separately compares 18 numeric boundary examples in both spellings.
Six nested literals and six standalone literals fail with `22003`.
Six boundary inputs succeed. It also checks the precise missing
schema error `3F000` on two previously deferred expressions.
