# Collation registration and query bindings

```sql
CREATE COLLATION case_insensitive
  (provider = icu, locale = '@colStrength=secondary', deterministic = false);
SELECT string_to_array('ABC,DEF' COLLATE case_insensitive, ',', 'abc');
```

The declaration registers a nondeterministic ICU collation in `public`.
The query requires that visible binding and returns a `text[]` column
with the same collation identity. Each statement has its own snapshot.
The query does not infer an installation from an earlier statement.

## Inputs and decisions

The [Lean checker](../SQLean/CollationDefinitionContract/Bindings.lean)
runs on an explicit `{"tables":[]}` with optional `"rawModeVariables":[]`.
It only fills a prior `create_collation.catalog` or
`collation_environment` gap. An explicit collation inventory, additional
context fields or a nonempty table list bypass this projection. The
top-level decision applies under `externalConditions`. For declarations,
`staticContract` retains the prerequisite report before those conditions
are supplied. The sibling `collationBinding` records the actual decision.

### CREATE COLLATION

The actor is the bootstrap superuser `sqlean_test` in the UTF8 database
`postgres`. The specified ordinary destination schema exists. No user
collations are present. Name lookup sees `pg_catalog` before `public`.
For example, `CREATE COLLATION test5 FROM test0` fails with `42704`
even if another corpus entry creates `test0`.

The [provider facts](../SQLean/InitialCatalog/HostLocales.lean) include
ICU canonicalization, rules, version strings and load failures, plus
observed libc locales. The [transition](../SQLean/CollationDefinitionContract/Spec.lean)
also handles the portable C and POSIX locales. A required provider
observation outside this inventory leaves the check open. A success
contains the original certificate, verifies that one row was appended
and checks consumption of one fresh identity. The report projects the
schema, name, owner and locale including encoding, determinism, rules
and version. Physical OIDs and dependency records are outside this
projection. A refusal carries the SQLSTATE and excludes a successful
certificate for that projected state.

### SELECT

A simple source-free projection can bind named collations on literal
arguments to comparisons, patterns, regular expressions,
`string_to_array` and `to_char`. The report lists the required visible
objects, their namespaces, determinism, encoding and identity. The
stock UTF8 inventory is extended with libc names `sv_SE` and `tr_TR`.
The listed application ICU collations must exist in `public`.
The query certificate proves `SelectValid` under that profile.
It covers output types and collation propagation. Locale-specific
comparison results, runtime errors and array contents remain external.

## PostgreSQL 16.15 replay

The [differential gate](../scripts/check_collation_bindings_cli.py)
checks 40 declarations and 40 queries previously deferred on the compact
snapshot in the 37,807-statement upstream corpus. The declaration results
are 26 insertions and 14 refusals. All 40 queries analyze successfully
with the declared bindings. Each original and canonical pair shares an
AST and a decision. The test checks each registration against
`pg_collation` in a rollback transaction. It installs the relevant
application declarations before analyzing queries, then checks protocol
descriptions, view attributes and collation OIDs in the rewrite tree.
It never executes the query rows.

The gate uses a private instance and generates the three required libc
locales with `localedef --no-archive` in a temporary directory. Its
`LOCPATH` is scoped to that instance. The host locale archive stays
unchanged. The pinned ICU and libc versions must match the provider
facts. Run the gate with the repository's PostgreSQL test environment.

```sh
python3 scripts/check_collation_bindings_cli.py --binary .lake/build/bin/sqlean --local-bin /usr/lib/postgresql/16/bin
```
