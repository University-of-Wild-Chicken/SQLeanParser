# PostgreSQL 16.15 installation views and SQL bodies

Both profiles now return a static decision on **all 753 commands** from
five pinned installation files. Every original and rendered pair produces
the same typed AST and static verdict. The [previous checkpoint](../2026-12-27-privileges/README.md)
left 18 open views in both profiles and 22 additional declarations with
an explicit empty table list.

| Independent command profile | Valid | Invalid | Unsupported before | Unsupported now |
| --- | ---: | ---: | ---: | ---: |
| Initialized database | 336 | 417 | 18 | 0 |
| Explicit `{"tables":[]}` | 341 | 412 | 40 | 0 |

The [full index](bootstrap.tsv) counts each source occurrence once.
The [40 changed inputs](changes.tsv) have native creation checks in both
spellings. A dash in `executedSqlstate` marks commands outside that set.
The other 1,447 command and profile combinations retained their entire
static receipts in both spellings. One nested body decision is included
within a previously valid default registration.

## Interpreting the profiles

Each command starts independently. The default database already contains
the objects created by initdb. For example, the attempt to create
`information_schema` again fails with `42P06`. An explicit table list can
instead give a conditional decision requiring a free schema name. The
five different verdicts all occur in `information_schema.sql` at lines
33, 1703, 1723, 1752 and 1778. Positive answers depend on the stated
external conditions. These measurements do not replay the database
changes of a sequential installation.

The new checks assume a UTF8 PostgreSQL 16.15 database with stock catalog
entries, an empty `public` schema, lookup through `pg_catalog` then
`public`, and the bootstrap superuser. Native creation checks use isolated
rollback transactions.

## Views

[Record source binding](../../../../SQLean/InitialCatalog/RecordSource.lean)
expands named OUT parameters and binds aliases before checking columns
and join predicates. The [view contract](../../../../SQLean/InitialCatalog/SystemView.lean)
checks expressions, grouping and physical attributes, including a proof
of the view output constraints. It resolves the query without consulting
a view with the requested output name.

The [PostgreSQL comparison](initial-system-views.json) covers 18 installation
views and 81 controls. All 224 installation column descriptors match by
position, name, type OID, typmod, collation and nullability. Eight of the
nine FROM routines return sets. The ninth returns one record. Direct
projections check all 129 OUT fields. Six more probes verify primary key
dependencies after aliasing against five catalog tables. Seven probes with
hidden system columns still defer. Those probes are outside the 753 commands.

```sh
echo 'CREATE VIEW sessions AS SELECT a.pid, d.datname FROM pg_stat_get_activity(NULL) a JOIN pg_database d ON a.datid=d.oid;' |
  .lake/build/bin/sqlean --assurance contract
echo 'CREATE VIEW totals AS SELECT sum(pg_stat_get_numscans(i.indexrelid))::bigint AS scans FROM pg_class c LEFT JOIN pg_index i ON c.oid=i.indrelid;' |
  .lake/build/bin/sqlean --assurance checked
echo 'CREATE VIEW sample AS SELECT c.relname FROM pg_class c(key_alias) GROUP BY c.key_alias;' |
  .lake/build/bin/sqlean --assurance contract
echo 'CREATE VIEW invalid_group AS SELECT a.pid, count(*) FROM pg_stat_get_activity(NULL) a;' |
  .lake/build/bin/sqlean --assurance contract
```

The first three succeed. The last exits with status 1 and `postgresql.42803`.
The physical attributes are in `initialSystemView.columns`. The aggregate
without a free column also corrects an earlier `relation_binding` rejection.

## SQL functions

The [inline SQL registration contract](../../../../SQLean/InitialCatalog/InstalledSql.lean)
connects the declaration's input and result OIDs, language validator and
registered attributes to the analyzed body. The
[native results](initial-installed-sql.json) cover 21 declarations and
nine controls. The original 21 analyzed bodies all deparse like the
installed functions. In the rendered `ts_debug` declaration at
`system_functions.sql` line 331 PostgreSQL deparses an explicit CROSS JOIN
where the original has comma syntax.

The [array body contract](../../../../SQLean/InitialCatalog/ArrayBody.lean)
checks the actual range and subscript expressions of `_pg_expandarray`.
It proves symbolic typing and concrete judgments for arrays of integer,
bigint, numeric, boolean, text, JSON and date. The
[native specialization checks](initial-array-body.json) cover ten
declarations with seven element types in both spellings. One mutation
works for four types and fails for three. It cannot receive the complete
family judgment. The previous caller obligation remains visible in
`invocationAssurance`. These checks do not establish arbitrary caller
bindings, runtime values or successful execution.

PostgreSQL raw trees differ on 116 of the 753 rendered inputs.
The SQL text stored for `_pg_expandarray` changes on rendering.
Stable typed ASTs and verdicts alone do not establish semantic equivalence.

## Extension scripts remain open

The separate [extension index](extensions.tsv) covers all 3,121 command
occurrences in 161 packaged installation and upgrade scripts, representing
3,053 distinct SQL strings. The [audit](extensions.json) records file and
control hashes, substitutions and diagnostic counts. It blanks the
psql echo guards, uses `public` for the cube schema, sets the extension
owner to `sqlean_test` and uses each declared module path. Character spans
refer to the original files. Neither parser executes the scripts or loads
the extension libraries during this audit.

| Standalone assessment | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Initialized database | 28 | 2,030 | 1,063 |
| Explicit `{"tables":[]}` | 329 | 728 | 2,064 |

PostgreSQL accepted all 3,121 original and rendered inputs through its raw
parser. Typed ASTs, verdicts and first diagnostic codes were stable. There
were 142 native raw-tree differences and 13 full static receipt differences
in each profile. Across the 1,063 default deferrals, 953 C declarations
and 18 internal declarations still need catalog evidence. Operator classes
account for 61 more. A standalone negative judgment can reflect the
absence of an object created in an earlier extension command. This audit
cannot establish whether installation or an upgrade would succeed.

## Reproduction

Use the PostgreSQL 16.15 binaries, server headers and Python environment
from [CI](../../../../.github/workflows/ci.yml). With the parser built and
`PG_BIN` set to the server binary directory, run from the repository root.

```sh
python3 scripts/check_postgresql_bootstrap_cli.py --local-bin "$PG_BIN" --report-json .lake/postgresql-bootstrap.json
python3 scripts/check_initial_system_views_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-system-views.json
python3 scripts/check_initial_installed_sql_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-installed-sql.json
python3 scripts/check_initial_array_body_cli.py --local-bin "$PG_BIN" --report-json .lake/initial-array-body.json
python3 scripts/audit_postgresql_extension_statements.py --local-bin "$PG_BIN" --report-json .lake/extensions.json --index .lake/extensions.tsv --summary-only
```

Pass `--before-views --binary PATH` to the bootstrap driver to replay
the privileges checkpoint. [Local verification](verification.json)
records the executables, source digests and regression checks. The separate
[upstream replay](supplied-statements.json) retained all 37,385 decisions
under the explicit empty-table profile.
