# Conditional foreign server actions

Consider this server alteration.

```sql
ALTER SERVER probe VERSION NULL
  OPTIONS (DROP mode, ADD mode 'new', SET mode 'last');
```

With `{"tables":[]}`, the checker derives a conditional update. The
server must exist, and the actor must be its owner or a superuser. If
`mode` is present, DROP removes it, ADD appends a new entry and SET
changes that entry in place. The resulting value is `last`. If `mode`
was absent, the first edit fails with `42704`. The failed ALTER leaves
the original version and options intact.

## Catalog conditions

The profile is `sqlean-pg16-foreign-catalog-v0.1`. The
`foreign-prerequisites` plan reports `conditional-foreign-server` and
keeps the `foreignState` obligation. A `valid` status certifies the action.
The [complete catalog checker](foreign-catalog-contract.md) resolves it
against the actual roles, privileges, wrappers and servers, then reports a
successor on success.

* CREATE first checks the server name. On a duplicate, IF NOT EXISTS
  skips the command before wrapper lookup, and the unguarded form fails
  with `42710`. A fresh server requires a wrapper and either effective
  wrapper USAGE or superuser status. A wrapper owner can revoke their own
  USAGE. The new server belongs to the current user, has the requested
  type and version and starts with an empty option list before edits.
* ALTER retains the owner, wrapper, type, usage and unrelated mappings.
  `replaceVersion` distinguishes an omitted clause from `VERSION NULL`.
  Omission keeps the previous version. An explicit null clears it.
  The empty string remains distinct from both.
* Each option records the required key presence at that step.
  ADD and SET refer to string literals by zero-based position in the
  typed option list. The plan does not copy these option values into a
  second field. The SQL and typed tree can contain sensitive values.

A wrapper validator needs external evidence on each insert and on each
alteration with option edits. A guarded skip or version-only alteration
bypasses validation. The model assumes direct ownership, stable effective
privileges, no event triggers, no concurrent catalog changes and no
extension script execution.

## Proof and native checks

The [Lean proof](../SQLean/ForeignContract/ServerActions.lean) equates
resolution with the catalog transition, including early exits and errors.
For any well-formed completion, a successful resolution preserves unique
server names, option validity and mapping references. The resulting
state is exactly the successor of the foreign catalog certificate.

The [PostgreSQL 16.15 gate](../scripts/check_server_actions_cli.py)
checks both spellings of 44 CREATE and 61 ALTER commands. For successful
commands it compares each catalog field, including option order, against
the complete checker and the interpreted action. Failures must have
the same first SQLSTATE. Each input succeeds in at least one fixture.

| Initial catalog | Success | Missing object or option | Duplicate object or option |
| --- | ---: | ---: | ---: |
| No wrappers or servers | 0 | 105 | 0 |
| Inert wrappers only | 44 | 61 | 0 |
| Existing servers with an unrelated option | 36 | 26 | 43 |
| Existing servers with SET and DROP keys present | 43 | 0 | 62 |

The inert wrappers have no handler or validator. They demonstrate the
catalog semantics without contacting any foreign database. A real
extension can reject the same option values during validation.
Additional controls exercise ownership, revoked wrapper USAGE, ordering,
version changes and validator boundaries.

```sh
python3 scripts/check_server_actions_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/server-actions.json
```

Use `--baseline` with the prior binary to replay the 105 deferred results
and reproduce its incorrect acceptance of a wrapper owner without USAGE.
