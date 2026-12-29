# Foreign data wrapper registration

```sql
CREATE FOREIGN DATA WRAPPER archive
  HANDLER file_fdw_handler VALIDATOR file_fdw_validator;
ALTER FOREIGN DATA WRAPPER w OPTIONS (ADD a '1', SET a '2', DROP a);
```

The first example requires the `file_fdw` functions in `public`.
The new wrapper points to both routines. Without these functions
PostgreSQL fails the handler lookup with `42883`. The second example
requires an existing wrapper and applies the edits in order, leaving
no options. A SET or DROP on an absent option returns `42704`.

## Scope and order

The [Lean checker](../SQLean/ForeignContract/WrapperTransitions.lean)
handles conditional judgments when an explicit empty table list leaves
the wrapper catalog unspecified. The only other allowed field is an
empty `rawModeVariables` array. A caller supplying the foreign catalog
retains the explicit [foreign DDL checks](../SQLean/ForeignContract/Checker.lean).

The actor is the bootstrap superuser. The displayed package, if any,
is installed in public on stock PostgreSQL 16.15. The routine search
path uses `pg_catalog` then `public`. The `wrapperTransition` field
lists the assumed extension, complete wrapper rows, closed function
names and the successor or SQLSTATE. A plain ALTER assumes an existing
wrapper with no options, handler or validator. There are no servers,
mappings, user functions or event triggers.

1. Resolve the target and the handler or validator in declaration order.
   A handler takes no arguments and must return `fdw_handler`. A validator
   takes `text[]` and `oid`. The model uses qualified identities and
   exact argument OIDs. Extension procedure OIDs in the projection
   are local identifiers.
2. Apply the option edits and check distinct keys. When a stock validator
   rejects a wrapper option, `file_fdw` and `postgres_fdw` give `HV00D`.
   The dblink validator gives `HV00J`. Nonempty inputs to the legacy
   core validator stay open.
3. On success verify the target row and preserve every other wrapper
   and the remaining foreign catalog. A certificate for an ordinary
   unnamed edit with no extension also verifies the original foreign
   catalog transition. A failure excludes a successful effect on
   the same input.

The [native check](../scripts/check_wrapper_transitions_cli.py)
compares both SQL spellings, SQLSTATE, handler and validator identities,
owner, usage and ordered options. Each ALTER is also tested with the
wrapper absent. The tests create no foreign tables and make no remote
connections.

| Upstream statements | Valid | Invalid |
| --- | ---: | ---: |
| CREATE FOREIGN DATA WRAPPER | 18 | 3 |
| ALTER FOREIGN DATA WRAPPER | 11 | 10 |

Eleven generated probes are checked separately. Controls cover populated
and empty options, signature mismatches and explicit catalog priority.

```sh
python3 scripts/check_wrapper_transitions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/wrapper-transitions.json
```
