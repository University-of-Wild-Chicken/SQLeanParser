# Conditional role transitions

```sql
ALTER ROLE reader REPLICATION;
ALTER ROLE reader SET application_name TO 'reports';
DROP ROLE IF EXISTS reader, reader;
```

With `{"tables":[]}`, each statement is checked independently. The
`roleTransition.additionalRoles` array contains `reader` in each case.
The first statement gives that role the replication attribute. The
second records a default for a later login. The third removes one
catalog row even though the command names the same principal twice.
Starting with no such role would instead yield `42704` for the first
two statements and a successful skip for the third.

The [Lean checker](../SQLean/RoleContract/Transitions.lean) runs after
the [existing role rules](role-ddl.md) when the role catalog is missing.
It accepts an empty table list and an optional empty raw variable list.
A caller supplying role entries, session state, schema state or other
metadata keeps the earlier catalog checks. The original prerequisite
tree remains in `staticContract` so a caller can inspect which facts a
different catalog must provide.

## Catalog assumptions

The command runs as `sqlean_test`, the bootstrap superuser in the
PostgreSQL 16.15 database `postgres`. Each additional role has the
default attributes of CREATE ROLE, including INHERIT and NOLOGIN,
with no memberships, dependencies, settings or password.
The catalog otherwise has its initdb contents.

For ALTER, RENAME and multi-role DROP, ordinary target names are
present. CREATE supplies its referenced principals, with the target
name reserved for the declaration. CREATE USER keeps its separate LOGIN
default. A standalone membership command checks the initial inventory.
The name `"current_user"` can denote an additional role, while the
keyword CURRENT_USER resolves to the connected principal.

## Result

The `edits` object shows changed role rows, removed names, added and
removed grants, and stored defaults. A refusal carries the SQLSTATE and
has null edits. The catalog assumptions apply to both outcomes.
The following table covers 153 previously deferred upstream statements.

| Result kind | Cases | Scope |
| --- | ---: | --- |
| `role-catalog` | 118 | Checked transitions for declarations, role attributes, defaults, renames and removals |
| `registration` | 26 | Sole credential option on a new or existing NOLOGIN role |
| `persistent-default` | 7 | Additional PostgreSQL test-mode parameter hooks |
| `refusal` | 2 | Implicit-only database owner membership and an absent grant target |

The ordinary certificate checks the role state before and after the
command. The `installedNames` theorem identifies what the additional
roles contribute to the initial namespace. A refusal excludes a
successful call of the same transition checker on that input.

For credential-bearing declarations the projection checks the other
attributes and omits credential state entirely. Its result cannot serve
as a complete input to a later ALTER, login or rename. The server has
stock credential handling and no external validation hooks. The replay
identifies these public regression cases by input and rendering hashes.

A persistent default requires a checked setting scope and a known
parameter. The extra rules cover bounded stack sizes, C and POSIX
message locales, simple search paths and named identities under
PostgreSQL's test-mode hooks. They assume an 8 MiB server stack limit
and initially empty defaults. The `unchangedSession` theorem preserves
the session identity, role entries, membership graph and current
parameter values. A new session may still fail to apply a stored value.

## Replay

The [upstream test](../scripts/check_role_transitions_cli.py) verifies
the typed trees and both SQL spellings before running each in a private
rollback-only cluster. It compares row edits, membership options,
stored defaults and error states. With the reported assumptions 151
statements succeed and two fail. Replaying without the additional
roles gives 50 successes, 102 missing-role errors and one `XX000` for
an explicit grant of membership in `pg_database_owner`.

The [generated role test](../scripts/check_role_prerequisites_cli.py)
separately checks 486 generated statements. Of the 442 previously open
cases, conditional transitions resolve 405 successfully and reject 15.
[Bootstrap role lookup](role-routine-lookup.md) resolves the last 22
under its own assumptions, with five successes and 17 rejections.
The full 486 give 425 valid and 61 invalid results with an empty
table list. The test checks the earlier prerequisite and full-catalog
reports independently.

```sh
python3 scripts/check_role_transitions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/role-transitions.json
python3 scripts/check_role_prerequisites_cli.py --local-bin "$PG_BIN"
```

To replay the earlier open reports, use `--baseline` with the previous
executable for the upstream test.
