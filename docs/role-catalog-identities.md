# Role DDL with existing catalog identities

A caller with a complete list of role names and the current user's superuser bit
can decide many role statements while other role attributes remain unknown.
[CatalogIdentities](../SQLean/RoleContract/CatalogIdentities.lean) uses this
information only after the ordinary role checker defers with `role.catalog`.
It requires `tables: []`, one registration below and an absent or empty
`rawModeVariables` list. The registration must pass its own decoder and
consistency checks. The role names must be unique and include both users.

| Registration | Acting user | Session user | Names | Superuser bit |
| --- | --- | --- | --- | --- |
| `foreignState` | `actor` | `sessionUser` | `roles` | `superuser` |
| `ownershipState` | `currentUser` | `sessionUser` | `roles` | `superuser` |
| `relationAlterState` | `relationships.environment.actor` | `relationships.environment.sessionRole` | `relationships.environment.roles` | `superuser` |

Supply every role name in the cluster. A partial list of owners of selected
objects cannot justify an absence. The contract assumes a writable standalone
session and a consistent full catalog with a role entry for each name, complete
membership and settings data, and stable identities. It excludes credential and
role setting clauses. Locks, hooks, concurrent changes and commit are external.

## What the proof establishes

* `refines` and `first_refusal` transport a resolved prerequisite to any
  matching completion. Namespace ownership and database creation privileges
  can vary freely. `impossible` excludes a full transition if a necessary role
  was absent, including the first grant's target, recipient or named grantor.
* `lookup?` proves that an option-free ALTER of an existing role preserves
  the full state when issued by a superuser or by the target itself. An
  ordinary actor targeting another user can encounter either success or
  `42501` depending on that user's unobserved flag. The checker defers then.
* Changes reuse the verified session action rules. When checking an unseen
  target flag through `SessionAccess`, both possibilities must give the same
  result. This supports ordinary role creation by a superuser, selected flag
  and connection limit changes, and certain membership or DROP outcomes.
  Dropping an inactive existing role still needs dependency evidence.
* Every returned certificate contains a `SessionAccess.Sound` proof. On each
  agreeing complete catalog the indicated effect gives a transition, or a
  refusal precludes every transition. The CLI returns `outputCatalog` for an
  unchanged effect only. Other effects are symbolic `roleAction` values to
  apply to the full role state.

## PostgreSQL 16.15 evidence

[The replay](../scripts/check_role_catalog_identities_cli.py) uses an isolated
server, rollback per statement, and the public typed and checked interfaces.
It compares source and canonical SQL, AST, contract, checked report, SQLSTATE
and the role projection after success. That projection tracks names, flags,
connection limits, password absence where observable, membership edges and
role settings. Each case uses one of the three registrations.

| Population | Cases | Success | 42704 | 0LP01 | Changed projection |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generated pairs at bootstrap | 430 | 9 | 420 | 1 | 3 |
| Unchanged upstream SQL at bootstrap | 441 | 175 | 266 | 0 | 147 |
| Generated keyword targets after installation | 389 | 389 | 0 | 0 | 0 |
| Total | 1,260 | 573 | 686 | 1 | 150 |

The 430 pairs are the 449 reviewed ownership pairs less 19 setting and
credential cases. The 441 upstream texts are a pinned selection of simple
role DDL and membership statements on regression and test names. Their
surrounding file setup is omitted. The installed cohort reuses 389 of the
generated texts, alternating ordinary and superuser targets. There are 871
distinct source texts. All 1,260 source and inventory combinations previously
deferred. These counts apply to the supplied catalogs only.

Separate checks cover 39 further comparisons across all three registrations
with the acting role different from the login. They give 15 successes,
18 missing roles, three duplicate roles and three permission refusals.
Another 56 checks preserve existing deferrals or malformed catalog diagnostics.
The gate pins both native observation digests. Use `--local-bin` with the
PostgreSQL 16.15 binaries and `--binary` with the parser being evaluated.
Add `--baseline` for the prior binary to require the original deferrals.
