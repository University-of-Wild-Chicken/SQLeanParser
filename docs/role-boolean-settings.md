# Persistent Boolean defaults in PostgreSQL 16.15

The [role settings contract](role-ddl.md) now checks 43 visible stock
USERSET Boolean keys. These comprise 21 planner switches beginning
with `enable_` and 22 [additional settings](../SQLean/RoleContract/Settings.lean)
including `jit`, `row_security`, `check_function_bodies` and
`default_transaction_read_only`. A default for later sessions is distinct
from the active transaction's access mode.

With only `{"tables":[]}`, the following command changes a default for
the actor at command entry.

```sql
ALTER USER CURRENT_ROLE SET "JIT" TO 'YeS';
```

The symbolic `roleAction` records the lowercase name and preserves the
input spelling.

```json
{"kind":"ownSettings","change":{"write":{"name":"jit","value":"YeS"}}}
```

The [session](session-actions.md) and [owner](owner-role-actions.md)
projections resolve observed identities. A complete role catalog also
determines whether a row changed, was removed, or stayed the same.
RESET and SET TO DEFAULT remove a single assignment. For a non-superuser,
RESET ALL requires evidence about all stored settings in the target row.

## Validity and limits

The proof `invalidBoolean.excludes` rules out every settings transition
for an invalid literal at a recognized Boolean key. For example, `'o'`
could start both `on` and `off`, so it gives SQLSTATE 22023. The checker
uses that error only once it has enough evidence about the target,
database and privileges. A self-edit with CURRENT_ROLE or CURRENT_USER
and no database qualifier needs no identity lookup. SESSION_USER,
named roles and database-qualified commands can require one. A matching
`currentDatabase` supplies the database fact for a personal edit.

This assumes stock PostgreSQL hooks and a writable session. Neither
`transaction_read_only` nor `transaction_deferrable` is in the
independent Boolean set. The hidden `default_with_oids` has its own
check hook. FROM CURRENT still needs a registered effective value.

## Native comparison

The [gate](../scripts/check_role_boolean_settings_cli.py) selects the
43 names from a private PostgreSQL 16.15 cluster. It compares original
and canonical SQL in separate rollbacks. It checks stored settings,
the other role and membership data, and sample reports in both assurance
tiers. The [Lean guards](../Tests/RoleBooleanSettings.lean) also cover
malformed catalog rows, quoted names and insufficient evidence.

| Input context | Cases | Accepted | Rejected |
| --- | ---: | ---: | ---: |
| Table list, session and three owner projections | 765 | 550 | 215 |
| Full role catalog, including RESET ALL | 133 | 111 | 22 |
| Database owner editing ALL | 44 | 22 | 22 |
| Current actor in the connected database | 43 | 0 | 43 |
| Total | 985 | 683 | 302 |

The prior build deferred every case. PostgreSQL changed the observed
catalog in 551 cases. Separate controls check missing databases,
permissions, transaction-sensitive keys and incomplete facts. Each
count represents a command in one context.
