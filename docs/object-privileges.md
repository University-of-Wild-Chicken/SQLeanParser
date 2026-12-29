# Object and column privileges

The public PostgreSQL parser accepts role membership and object privilege commands through distinct typed constructors. For object GRANT and REVOKE, the checker returns a successor ACL for the supplied database, roles, current user, session user, namespace visibility and complete expanded object ACLs. Each entry identifies the object, optional column, privilege, grantee, grantor and grant option. A null grantee denotes PUBLIC. The CLI reads `privilegeState` from the schema document and returns `outputPrivilegeState` on success.

The checked objects include ordinary tables, sequences, schemas, databases, trusted languages, tablespaces, foreign servers, foreign-data wrappers, domains and types that manage their own ACLs. Every edited object must belong to the current user, and every existing grant on it must name that owner as grantor. Table-level revocation of SELECT, INSERT, UPDATE or REFERENCES also removes the corresponding grants on individual columns. REVOKE GRANT OPTION FOR retains the privilege itself. The column rules use the registered column names for each target. ALL TABLES and ALL SEQUENCES IN SCHEMA require a complete inventory of matching objects in the named schemas.

The PostgreSQL 16.15 differential checks 24 commands and their canonical spellings against freshly read catalog rows, including successive grants, partial revokes, direct PUBLIC grants, explicit grantors and an empty schema. A grant option to PUBLIC raises SQLSTATE 0LP01 when there is an actual object and succeeds for an empty expansion. Delegated grant chains, edits to an owner's own ACL, routine overloads, large objects, parameter ACLs and special object kinds remain outside this profile. [Independent validity rules](../SQLean/PrivilegeContract/Spec.lean) · [Native comparisons](../scripts/check_object_privileges_cli.py)

## Routine, parameter and large object grants

The [extended privilege contract](../SQLean/ExtendedPrivilegeContract/Spec.lean)
uses `routineDropState` for role, schema, overload and object identities and
`extendedPrivilegeState` for closed routine names, complete schema expansions,
large object OIDs, parameter names and stored parameter grants. Successful
checks return both updated registries. This profile models direct grants
from the owner or a superuser acting for the owner. Delegated grant chains
still require more evidence.

PostgreSQL checks an explicit grantor before looking up the first target.
When the grantor is omitted or is `CURRENT_USER` or `CURRENT_ROLE`, a malformed
first large object OID determines the failure before object lookup or grantee
resolution. The theorem `firstOidError_excludes_certificate` rules out a
successful transition in every completion of the two registries in those
cases. A named grantor or `SESSION_USER` can fail first after `SET ROLE`.
For `GRANT ALL ON LARGE OBJECT 1, 1.25 TO CURRENT_ROLE`, the first error
depends on whether large object 1 exists.

For integer tokens PostgreSQL uses the scanned integer value. Larger numbers
and fractional tokens retain their original spelling for OID input. On the
pinned 64-bit PostgreSQL 16.15 runtime, the unsigned conversion checks overflow
before trailing characters, then accepts a 32-bit OID or a sign-extended
32-bit integer. For example, `-1` identifies OID 4294967295. The spelling
`0x8000_0000` raises `22P02`, even though `0x80000000` names OID 2147483648.

The [paired replay](../scripts/check_extended_privilege_pairs_cli.py) checks 47
generated statements and 48 controls in original and canonical form at both
assurance levels. In the explicit `{"tables":[]}` context, 10 of the 47
generated statements are invalid and 37 have [conditional owner
edits](extended-acl-actions.md). With the
corresponding registries supplied, all 47 receive decisions in each of three
disposable PostgreSQL snapshots.

| Snapshot | Valid | Invalid |
| --- | ---: | ---: |
| Targets absent | 6 | 41 |
| Targets present | 27 | 20 |
| Overloaded routines and a parameter grant | 22 | 25 |

The replay compares stored object and parameter grants after success and
the first SQLSTATE on failure. Separate controls vary the active role and
vary individual name and OID completeness claims from the supplied snapshots.
