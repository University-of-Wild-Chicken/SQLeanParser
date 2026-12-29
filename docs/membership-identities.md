# Role selection after a change of identity

A connection authenticated as `sqlean_test` can set session authorization to
`m_reader` and then select `m_bridge`. At that point three roles matter.

| Operation | Principal checked | Test in the replay |
| --- | --- | --- |
| `SET ROLE m_peer` | Session user `m_reader` | The reader can select the peer directly. The bridge cannot. |
| `SET ROLE m_target` | Session user `m_reader` | Both edges through the bridge allow SET. Neither grants INHERIT. |
| `SET ROLE m_inherited` | Session user `m_reader` | The reader has ADMIN and INHERIT, but the edge denies SET. PostgreSQL returns 42501. |
| `SET ROLE pg_database_owner` | Session user `m_reader` | The database owner is an implicit member. |
| `SET SESSION AUTHORIZATION m_target` | Login `sqlean_test` | The login was a superuser. An ordinary login as the reader would get 42501. |

## Evidence and result

Supply `tables: []`, [schemaState and roleCatalog](role-ddl.md), including
`roleCatalog.memberships`. The role names and membership edges must be
complete for the connected database. Include entries for the current and
session users. An optional top-level string `sessionLogin` names the role
authenticated at connection time and requires a LOGIN entry. The checker
assumes stable identities and flags since authentication. It checks the
effective user's projected SET privileges, ADMIN flags and database CREATE
against the graph. Use a live idle session or top-level transaction with
ordinary execution privileges and valid cached defaults.

The [binding](../SQLean/SessionGucContract/MembershipIdentities.lean) uses
SET-option reachability from the session user. An absent target gives 22023
even without the original login. A present authorization target requires
that login. A malformed graph or contradictory projection yields no
membership derivation. The smaller [schema-only rules](guc-contract.md#session-identity-actions)
continue to work independently.

`Membership.Projects.agree` proves agreement with the session contract given
matching role names, principal records and session SET reachability.
`Identity.Checked.transfer` and `Identity.Checked.iff_success` then apply
to the symbolic action, including SQLSTATE refusals. A full `sessionSettings`
snapshot is still needed for concrete commit and rollback images.

## PostgreSQL 16.15 replay

The [replay](../scripts/check_membership_identities_cli.py) takes 159 distinct
identity commands from verified upstream source spans. It installs every
referenced role with deterministic test grants. With the reader as database
owner and the bridge selected, 100 commands succeed and 59 fail with 42501.
All 159 remain open with only an empty table list. The grants describe a
test environment and do not reconstruct the original regression sessions.

Another 59 commands run under four combinations of login, session and
effective user. Across all 395 cases the previous parser deferred every
decision with these inputs. The new results match 241 successes, 130
permission errors and 24 missing targets. The replay checks both SQL
spellings, observed identities, command tags and restoration after rollback,
plus ten separate controls for missing or inconsistent evidence.
