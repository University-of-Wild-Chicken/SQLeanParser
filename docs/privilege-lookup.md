# PostgreSQL 16 privilege and ownership lookup

An empty user table list leaves the installed roles and grant records
unspecified. The [lookup checker](../SQLean/PrivilegeContract/Lookup.lean)
uses a conditional bootstrap projection for the remaining object
privilege, default privilege and bulk ownership requests. It accepts
`{"tables":[]}` with an optional empty `rawModeVariables` list.
Earlier unconditional refusals and symbolic actions keep precedence.
A nonempty table list, additional context or a supplied inventory takes
its existing path.

The top-level status is the decision under `externalConditions`.
Read `privilegeLookup` for the role and schema inventories, identities,
SQLSTATE and any before and after images. The original `staticContract`
still describes what a general catalog would need to supply. The
projection assumes PostgreSQL 16.15 in database postgres as the bootstrap
superuser sqlean_test, standard search path and matching initial roles,
object names, grants and templates. Each statement starts independently.

## First failure

PostgreSQL resolves ordinary grant targets before grantees. It resolves
grantees before schema names for default privileges. For example, these
commands reference the same two absent names.

```sql
GRANT SELECT ON ALL TABLES IN SCHEMA absent TO r;
ALTER DEFAULT PRIVILEGES IN SCHEMA absent GRANT SELECT ON TABLES TO r;
```

The first fails with `3F000` for the schema. The second fails with
`42704` for the role. The [ordered checks](../SQLean/InitialCatalog/Access.lean)
also distinguish an absent language from a present untrusted one.

For DROP OWNED and REASSIGN OWNED, all projected roles are pinned.
The Lean theorem `pinned_excludes` rules out a valid transition
independently of object and grant contents. Missing roles can still
cause `42704` before dependency processing reaches the pinned owner
refusal `2BP01`. Adding an ordinary role can make DROP OWNED succeed.

## Successful edits

* The [ordinary privilege checker](../SQLean/PrivilegeContract/Checker.lean)
  verifies the table and column grants against the full column lists and
  direct ACLs of pg_attribute, pg_authid, pg_description and pg_proc.
  It also covers empty table or sequence expansions in public. It does
  not treat those four system tables as a complete pg_catalog inventory.
* The [default privilege checker](../SQLean/DefaultPrivilegeContract/Checker.lean)
  uses the bootstrap role memberships and an initially empty
  pg_default_acl. It checks authorization, applies grants or revocations
  and verifies the resulting templates. Restoring a baseline removes the
  explicit template. Empty per-schema grants and global defaults differ.

## Evidence

The [native replay](../scripts/check_privilege_lookup_cli.py) compares
both SQL spellings in isolated, rolled-back PostgreSQL 16.15 transactions.
It checks pinned role OIDs, table columns and direct grants, including
column ACLs. It also inspects pg_default_acl and compares every successful
result against the corresponding stored rows.

| Upstream statements | Valid | Invalid | Additional generated scripts |
| --- | ---: | ---: | ---: |
| Object privileges | 3 | 26 | 40 |
| Default privileges | 3 | 23 | 2 |
| Bulk ownership | 0 | 34 | 9 |

The [recorded outcomes](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/privilege-lookup.json)
cover 89 upstream statements and 51 generated scripts. All 51 scripts
are invalid in the displayed projection. Richer inputs are compared in
the [object](../scripts/check_object_privilege_pairs_cli.py),
[default](../scripts/check_default_privilege_pairs_cli.py) and
[ownership](../scripts/check_ownership_cli.py) checks.
