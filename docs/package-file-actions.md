# Extension versions and ALTER SYSTEM

An explicit empty table list says nothing about installed extension
versions or the contents of `postgresql.auto.conf`. For these commands
the checker's answer includes the assumptions needed to reproduce it.
A caller supplying a full `extensionState` or `systemConfigState` keeps
the ordinary catalog checks.

## Extensions

```sql
ALTER EXTENSION pageinspect UPDATE TO '1.9'
```

The `packageAction` field identifies the installed version as 1.8,
the required direct edge as 1.8 to 1.9, and the resulting extension row.
An initial database where pageinspect is absent fails earlier with
`42704`. The package control file alone cannot supply that row.

The [Lean rules](../SQLean/ExtensionContract/PackageActions.lean) use
the [reviewed installation chains](../SQLean/InitialCatalog/Stock.lean)
and a separate inventory of available control files. An unmodeled
installation chain leaves the result open. For CREATE, the target is
absent and the version is explicit or taken from the package default.
The checker resolves the namespace and required extensions and records
the installation order. For example, `CREATE EXTENSION earthdistance`
fails if cube is absent. CASCADE allows cube to be installed first.

For the modeled UPDATE branch, the indicated previous version is
installed in the same namespace. For an absent package with no
installed row, UPDATE and ADD or DROP membership fail on the missing
extension. The theorems `no_target` and `no_control` exclude conflicting
successes under these absence assumptions. A successful plan identifies
the installed target. On failure the projected state is unchanged.

The bootstrap superuser runs the command against the pinned Ubuntu
PostgreSQL 16.15 installation. Completion of the indicated stock scripts
is an external condition. The result projects extension rows and
dependencies. It does not certify arbitrary script contents or member
definitions. See the [explicit extension state](extension-ddl.md)
for the separate checks on direct scripts and member dependencies.

## Configuration files

```sql
ALTER SYSTEM SET work_mem = 8192
```

The `fileAction` field records a closed lookup of the requested
parameter and the edit on ordered file entries. This example removes
all earlier work_mem entries and appends the new value. RESET removes
the key without appending anything. RESET ALL clears the whole file.

The [frame theorem](../SQLean/SystemConfigContract/FileActions.lean)
derives the result for any previous entries from the ordinary transition
on an empty file. Unrelated entries keep their order. A validation error
is independent of the entries and excludes a successful transition.
The theorem assumes a top-level command in an idle session with the
specified privileges, registration and file-input domains. In particular
a custom module can register a previously absent parameter. The check
also assumes a writable, well-formed file, an 8 MiB stack limit and no
concurrent changes. Applying a parameter at reload or restart is a
separate step.

## PostgreSQL comparison

The [paired replay](../scripts/check_package_file_actions_cli.py) uses
the public parser, both assurance levels and a disposable server. All
134 statements were previously deferred with an empty table list.

| Statement | Valid | Invalid |
| --- | ---: | ---: |
| CREATE EXTENSION | 38 | 42 |
| ALTER EXTENSION UPDATE | 8 | 3 |
| ALTER EXTENSION ADD or DROP | 0 | 10 |
| ALTER SYSTEM | 23 | 10 |

For extensions the test compares PostgreSQL's actual versions, schema,
owner, relocatability, dependencies, comment and update edges. The 33
file operations run against empty and populated configurations in both
spellings. The ten refusals cover six file-ineligible settings and four
unregistered custom names.

```sh
python3 scripts/check_package_file_actions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/package-file-actions.json
```
