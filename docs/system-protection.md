# Catalog protection and sequence ownership

The [Lean checker](../SQLean/InitialCatalog/SystemProtection.lean)
resolves a pending DDL request when the user inventory is
`{"tables":[]}`, optionally with `"rawModeVariables":[]`.
Its additional assumptions appear in `externalConditions`. They include
the PostgreSQL 16.15 bootstrap superuser, the default visibility of
`pg_catalog`, an empty `public` schema, no temporary shadowing,
stock relation owners and `allow_system_table_mods` set to `off`.

The certificate ties each issue to a typed statement and its lookup.
The theorem `unique` shows that two derivations for the same statement
agree on the issue, including the relation name. In the CLI,
`systemProtection` records the target schema, name, relation kind,
SQLSTATE and earlier diagnostic. Any earlier `staticContract` is
retained. The result supplies no successor catalog.

| Cause | Example | SQLSTATE | Upstream statements |
| --- | --- | --- | ---: |
| Protected system table | `ALTER TABLE pg_class ALTER relname SET NOT NULL` | `42501` | 10 |
| Owner table outside the sequence schema | `CREATE SEQUENCE s OWNED BY pg_class.relname` | `55000` | 1 |
| Owner is an index | `CREATE SEQUENCE s OWNED BY pg_class_oid_index.oid` | `42809` | 1 |

The ten protected operations comprise five ALTER TABLE operations,
one index, one policy, two rules and one trigger. The checker restricts
the action shapes to account for earlier errors in analysis. The
sequence check applies to permanent sequences created in `public`
with a single OWNED BY option. PostgreSQL checks the relation kind
before it compares schemas.

The [native replay](../scripts/check_system_protection_cli.py) checks both
spellings of all twelve statements in a private PostgreSQL 16.15 cluster.
It verifies relation visibility, kind, owner and system OID, then
compares the first error under rollback. A positive control registers
a sequence owned by a column of a new table in the same schema and
reads back its dependency. Additional controls ensure a supplied table
or nonempty raw variable list prevents the bootstrap assumption.
