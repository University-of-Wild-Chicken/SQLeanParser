# Privileges and registration after PostgreSQL 16.15 initialization

These checks model one command in the UTF8 database `postgres` as bootstrap
superuser `sqlean_test`. The effective lookup path is `pg_catalog, public`.
The `public` schema is empty and receives unqualified creations. The parser
uses the pinned initial catalog without contacting a server.

Use `--assurance contract` to request a declarative judgment, or
`--assurance checked` for the executable check. In the `--postgres-typed`
interface, look under each statement's `static` field. The examples below
send input only to SQLean. A rejection exits with status 1.

## Table and function permissions

```sh
echo 'REVOKE ALL ON pg_subscription FROM public;' |
  .lake/build/bin/sqlean --assurance contract
echo 'REVOKE EXECUTE ON FUNCTION pg_catalog.pg_ls_tmpdir(oid) FROM pg_monitor;' |
  .lake/build/bin/sqlean --assurance checked
```

Compare `initialPrivileges.before` to `outputInitialPrivileges.rows`. The first
command removes 16 individual public column grants. The owner retains its
table rights. The column `subconninfo` was already private. Table-wide
revocation must visit column grants even when the table itself grants
nothing to the recipient.

The second command resolves an overload by its input OIDs and removes only
the monitor role's EXECUTE grant. An omitted argument list is different
from an empty list. For instance, `pg_ls_tmpdir` alone is ambiguous, while
`pg_ls_tmpdir()` selects its zero-input overload.

The [relation checker](../SQLean/InitialCatalog/RelationAcl.lean) uses the
descriptors of all 140 stock tables and views and produces a proof of
`PrivilegeContract.Valid`. The [routine checker](../SQLean/InitialCatalog/RoutineAcl.lean)
covers all 62 functions with explicit ACLs across 51 names. It distinguishes
an unregistered overload family from a missing overload in a known family.
The [decision](../SQLean/InitialCatalog/StockPrivileges.lean) records a
unique projected edit or an error that rules one out. On success,
`catalogUnchanged` compares the affected ACL rows. Physical tuple updates,
locks and concurrent changes are outside that projection.

## Internal functions, domains and rules

```sh
echo "CREATE FUNCTION copy_form(text, text DEFAULT 'NFD') RETURNS text LANGUAGE internal AS 'unicode_normalize_func';" |
  .lake/build/bin/sqlean --assurance contract
echo 'CREATE DOMAIN public.updated_at AS timestamp(6) WITH TIME ZONE DEFAULT CURRENT_TIMESTAMP(0);' |
  .lake/build/bin/sqlean --assurance contract
echo 'CREATE RULE pg_settings_n AS ON UPDATE TO pg_settings DO INSTEAD NOTHING;' |
  .lake/build/bin/sqlean --assurance contract
```

The function check binds a stock internal symbol to a new public SQL name.
`outputRoutine` projects the stored signature, including argument layout
and set-returning status. The entries in `initialInternal.defaults` give
one-based declared positions, parameter type OIDs and literal values before
coercion. Defaults must cover a trailing sequence of input positions.
Output-only parameters do not enter the input signature. The
[registration proof](../SQLean/InitialCatalog/InternalCreation.lean)
requires the symbol's stock signature and covers creation only.

The [domain certificate](../SQLean/InitialCatalog/InstalledDomain.lean)
retains the selected base type, typmod, collation, default or named
membership check. Inspect `initialDomain` for the registration. In the example
the base timestamp precision is six and the default expression requests zero.

The [rule certificate](../SQLean/InitialCatalog/SettingsRule.lean) binds the
old and new rows of `pg_settings` and checks the supported UPDATE actions
before testing the name conflict. The final example reports
`postgresql.42710`. `initialSettingsRule.before` and `.after` show the
unchanged rules. The checker does not execute a rule action.

## Catalog inputs and limits

The new checks only supplement missing catalog judgments. Passing
`--schema FILE` with `{"tables":[]}` can already supply a conditional
function privilege contract. Such a result retains its stated assumptions.
For newly resolved statements the original reason remains in
`priorDiagnostic` inside the new field, together with any pre-existing
top-level `staticContract`. A custom registry or session takes precedence.

## Numeric input precedes overload lookup

```sh
echo "SELECT has_table_privilege((1e200000 + 1)::integer, 'x');" |
  .lake/build/bin/sqlean --assurance contract
```

The oversized literal fails with `postgresql.22003` before the cast or
function can be resolved. The [storage check](../SQLean/SelectContract/LiteralInput.lean)
implements the exponent magnitude limit of 1,073,741,823, up to 131,072
digits before the decimal point and at most 16,383 fractional places
after the exponent shift. A zero significand consumes no integral weight
but retains its display scale. These bounds govern constant input.
Subsequent arithmetic and runtime casts have their own failure conditions.

The [native replay](corpus/typed-coverage-v0.37/2026-12-27-privileges/README.md)
compares both SQL spellings and records the remaining gaps.
