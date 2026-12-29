# Collation version refresh and backend library loading

## ALTER COLLATION ... REFRESH VERSION

The `sqlean-pg16-collation-version-v0.1` contract resolves the input to a `pg_collation` OID. It checks the database encoding in each schema on the effective path before trying that schema's encoding-independent entry. A qualified collation requires namespace access. For a superuser, supply all referenced schemas. An absent namespace raises `3F000` before collation lookup. An ordinary role with an unknown or inaccessible namespace still receives `unsupported`. The database's default collation requires ALTER DATABASE. Other targets require ownership or superuser authority. The provider supplies the current version, which may be null for an unversioned locale. PostgreSQL rejects a transition between null and non-null. A successful refresh replaces only the recorded version. [Specification](../SQLean/CollationVersionContract/Spec.lean) · [PostgreSQL implementation](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/collationcmds.c)

Supply `collationVersionState` inside the schema document. Its `collations` contain OID, schema, name, owner, encoding, provider, stored version, actual version, and a flag indicating whether the provider value was observed. A null value with a true observation flag is a known unversioned locale. A false observation flag yields unsupported. The profile assumes complete visible libc and ICU collations under a stable connection encoding. The result includes an empty row descriptor and `outputCollationVersionState`. Index rebuilding, ordering behavior, provider upgrades and transaction completion have their own prerequisites. The native tests read `pg_collation_actual_version` and the stored `collversion` for ICU and libc collations. [Native comparisons](../scripts/check_collation_version_cli.py)

## Collation prerequisites in a tables-only catalog

For the compact input with only `tables` and an optional empty `rawModeVariables`,
a creation command exposes its target, source path or ordered option names, and
`IF NOT EXISTS` flag. A version refresh exposes the lookup path. A successful
[definition certificate](../SQLean/CollationPrerequisites.lean) requires a
writable creation namespace, a valid definition, a provider compatible with the
database encoding and a complete target-name inventory. An unknown or repeated
option name rules out every such certificate, including a guarded creation.
The compact result leaves the first SQLSTATE unspecified because namespace and
privilege checks run first. Other commands remain unsupported with an explicit
`collationDefinitionState` or `collationVersionState` obligation.

The [paired gate](../scripts/check_collation_registration_pairs_cli.py) checks
10 generated definitions and two refreshes in both assurance modes. Four option
lists are impossible. Each of the other eight has successful and failing
PostgreSQL 16.15 witnesses. Both spellings run in five isolated configurations
covering a missing schema, an empty schema, a stale ICU version, an unversioned
libc collation and a restricted role. The 60 comparisons include 11 successes
and 49 failures. The gate reads the referenced rows and privileges from the
server, observes ICU versions directly and compares each successor with its own
allocated OID. Copying an unqualified name to itself can succeed when the creation
schema differs from the source schema.

## LOAD

The `sqlean-pg16-load-v0.1` contract describes one POSIX PostgreSQL backend. A `libraryLoadState` schema field records superuser status, positively resolved file spellings grouped by file identity, known absent files and the current backend's loaded set. Use `loadable` to attest that the registered file is accessible, ABI-compatible with this server, and can initialize successfully. An unobserved file resolution or first initialization yields unsupported. The specification checks PostgreSQL's restricted filename form and library-path macro rule, then adds the resolved identity to the loaded set. Repeating a load of that file preserves the set. [Specification](../SQLean/LibraryLoadContract/Spec.lean) · [PostgreSQL loader](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/utils/fmgr/dfmgr.c)

A successful report includes `outputLibraryLoadState`. Backend-local library initialization can install module-specific hooks and settings. The native checks observe initialization through settings registered by the packaged plpgsql and auto_explain modules. They test repeated aliases in the same session, retain a configured value across repeated LOAD calls, and verify that loading survives transaction rollback. The certificate covers loader identity and authorization under the supplied host observations. Module behavior and filesystem changes remain external. [Native comparisons](../scripts/check_library_load_cli.py) · [Lean tests](../Tests/ProviderCommands.lean)
