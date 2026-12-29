# SECURITY LABEL in PostgreSQL 16.15

PostgreSQL selects a provider before resolving an object. Without a provider
the initial database rejects each of the 68 generated statements with
`22023`. An explicit table list leaves the provider registry open. The
`security-label-prerequisites` judgment records selection by name or by
the presence of a sole provider, the target catalog and the requested label.

[The Lean specification](../SQLean/SecurityLabelContract/Spec.lean) proves
`no_certificate_of_obstruction` for a target that cannot be labeled in
any completion of this profile. Of the 68 pairs it excludes nine unsupported
object kinds, three column references without a relation, five malformed
large object identifiers and four requests to treat an array
type as a domain. The diagnostic `security_label.target` leaves the first
SQLSTATE open. With an empty table list, another ten pairs require an
[absent relation](closed-object-targets.md). The other 37 need more facts.
A table list containing the relation leaves all 47 open.

Supply `securityLabelState` for an ordered check. The inventory includes
the search path and usable schemas, loaded providers, the actor's privileges,
object identities and existing labels. The positive policy is the pinned
PostgreSQL dummy provider. Unknown policies and unregistered addresses
remain open. The checker returns the updated labels only on success.

The [paired replay](../scripts/check_security_label_pairs_cli.py) uses both
spellings in three isolated snapshots. The same relation and function name
is present only in the last snapshot. The counts below are per pair. A
deferred check means the supplied projection cannot establish the result,
even though PostgreSQL has a complete catalog.

| Snapshot | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| No provider | 0 | 68 | 0 |
| Dummy provider | 6 | 34 | 28 |
| Dummy provider with table and function | 12 | 39 | 17 |

Seven further checks put a domain named `int4` on a public-first search
path. The unquoted and quoted name and its qualified form resolve to the
domain. The grammar keywords `INT`, `INTEGER`, `BIGINT` and `SMALLINT`
still resolve through the system namespace.

Four checks in a separate rollback transaction rename the built-in `int4`
and put a domain at its old name in `pg_catalog`. The scalar `INT` and
`SETOF INT` commands succeed. Both array forms still fail with `42809`.
The test verifies that the original name is restored after rollback.
