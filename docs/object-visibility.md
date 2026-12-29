# Visibility checks for COMMENT and DROP

`COMMENT ON DATABASE missing_db IS 'description'` issues a warning in
PostgreSQL 16.15 when the named database is absent. The command succeeds
and leaves the shared descriptions unchanged. The same attempt on a
missing role or tablespace fails with `42704`.

The [Lean checker](../SQLean/InitialCatalog/ObjectVisibility.lean)
resolves a pending catalog lookup under the assumptions in
`externalConditions`. It requires an explicit empty table list and
allows an optional empty `rawModeVariables` list. It assumes a fresh
PostgreSQL 16.15 cluster with the bootstrap superuser, default search
path, standard database and tablespace names, an empty public schema and
no temporary namespace. Explicit inventories and previously resolved
judgments take precedence.

The output keeps the original lookup requirements in `staticContract`.
`objectVisibility` records the error or warning SQLSTATE and whether
anything changed. A successful command under this rule has an
`Unchanged` proof in the [initial catalog](../SQLean/InitialCatalog/Spec.lean).
`Certificate.no_write` derives this fact from the absence of a blocking
error. These judgments cover lookup and protection checks. They make
no claim about arbitrary live dependency graphs.

## PostgreSQL 16.15 comparison

The [native test](../scripts/check_object_visibility_cli.py) checks
both SQL spellings in independent transactions. It inspects the server
warning code, compares all rows in `pg_shdescription` across successful
commands and verifies that a missing role can be made visible.

The [ten upstream inputs](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/object-visibility.json)
all fail under the stated conditions.

| Target | Statements | First SQLSTATE |
| --- | ---: | --- |
| Missing role | 5 | `42704` |
| Missing schema | 1 | `3F000` |
| Absent rule or trigger on `pg_description` | 2 | `42704` |
| Statistics in an unallocated temporary schema | 1 | `3F000` |
| Missing `public.pg_attrdef` | 1 | `42P01` |

The 27 generated probes also include two successful database comments
with warning `3D000`. The others cover missing roles and tablespaces,
protection of pinned types and rejection of `DROP DOMAIN` on a base
type. `IF EXISTS` cannot bypass either protection or kind checking.
