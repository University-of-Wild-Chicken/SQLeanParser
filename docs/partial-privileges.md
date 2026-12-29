# Role and privilege checks from ownership inventories

A PostgreSQL 16.15 ownership inventory may resolve a role lookup or
establish the first error in a GRANT or REVOKE before the checker needs
a full role graph or ACL. Supply a single registration with an empty
`tables` list. The new ACL path reads `objectOwners`, `renameState.owners`
or `catalogObjects.inventory.owners`. The role path also reads the latter
two inventories. Each enclosing registration must pass its own checker.
The embedded owners' `closedNames` controls negative lookups. A key such
as `["pg_authid","alice"]` establishes absence if the inventory has no
role named `alice`. A missing key leaves the question open.

## Decision boundary

[Role resolution](../SQLean/RoleContract/Owners.lean) specializes a
prerequisite plan with observed role attributes. The existing
`full_answer` theorem relates each terminal answer to every agreeing full
role catalog. A successful no-option ALTER preserves the supplied
catalog. [Symbolic role changes](owner-role-actions.md) also cover
selected settings, attributes, self-membership and role creation.
Other deletions and membership changes still need further facts.

[Object privileges](../SQLean/PrivilegeContract/Partial.lean) require
effective schema visibility and a search path containing `pg_catalog`
without temporary aliases. A closed object name covers all schemas,
including shadowing objects and implicit types. The checker visits the
explicit grantor, physical target names or schema expansions, recipients
and object-level privilege mask in that order. It then checks a wrong
SEQUENCE or DOMAIN kind on the first object. For example, a table used
as a sequence and an absent recipient yield `42704` for the recipient.
With a known recipient, the same wrong kind yields `42809`. An unknown
earlier lookup prevents either conclusion.

`Reject.unique` fixes the diagnostic for a given derivation.
`Refusal.excludes` rules out a full privilege certificate under `Agrees`,
which relates actor, session, closed role names, visible schemas, database
and resolved physical targets. PostgreSQL error priority is also tested
by differential replay.

The [non-owner rules](privilege-authority.md) use effective privileges
and grant options after this lookup prefix. The
[symbolic owner rule](symbolic-privileges.md) accepts grants and
independent revocations on selected nonrelation objects even when
their ACLs are unreported.

An owner-issued relation-level GRANT can succeed if every written target resolves to
one ordinary table or sequence owned by the actor outside `pg_*` schemas.
Its expanded uppercase ACL must be explicit and all entries must come
from the owner. A null ACL stays open without supplementary facts. The existing ACL checker validates
the projected transition, then the checker writes the expanded ACL back
and verifies that reselecting the relation reproduces its exact successor.
`Granted.successor` and `Granted.unchanged` establish the projected
transition and preservation of other object rows. `outputObjectOwners`
is the updated object list. Expanded grants are compared as a set.
[Owner ACL transitions](owner-acl-transitions.md) additionally cover
multi-object changes, revocation and column grants under their own
conditions. Grant chains, hooks and concurrent catalog changes remain
external.

## PostgreSQL 16.15 differential replay

Run [the integration check](../scripts/check_partial_privileges_cli.py)
with `--local-bin` pointing at a PostgreSQL 16.15 bin directory.
`--binary` selects the candidate. Optional `--baseline` checks both
spellings against a prior executable and requires all counted cases to
have been unsupported. The gate compares source and canonical ASTs and
declarative reports, checks executable replies per outcome in each batch,
and replays both spellings of each decision in a private cluster. Accepted
grants compare the complete projected object list or the effect of
the returned ACL action against PostgreSQL after execution.

Each row gives counts **per registration**. The two role registrations
are `renameState` and `catalogObjects`. ACL rows also include
`objectOwners`. The 389 installed role cases reuse part of the 449
reviewed residual role cases. The four 87-case rows replay the same
command pairs under different catalog facts.

| Population | Registrations | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Role targets initially absent | 2 | 22 | 423 | 4 |
| Role targets installed, actor pg_monitor | 2 | 259 | 130 | 0 |
| ACL targets absent | 3 | 0 | 87 | 0 |
| Seeded table and related objects | 3 | 51 | 16 | 20 |
| Seeded sequence | 3 | 39 | 48 | 0 |
| Table and related objects, actor pg_monitor | 3 | 0 | 32 | 55 |
| Grant order, access and uncertainty controls | 3 | 4 | 16 | 7 |

Across 2,801 command-pair and inventory combinations, 844 yield a
validated transition, 1,703 a rejection and 254 remain unsupported.
The preceding replay had 804 successes, 1,699 rejections and 298
deferrals. Each of the two nested role projections now supports 20
more successful transitions and two more rejections. Four remaining
role commands need a database lookup.

The [earlier replay](corpus/typed-coverage-v0.37/2026-12-21-type-paths/README.md)
had 756 successes and 346 deferrals. Sixteen owner commands for
schemas, foreign data wrappers, servers and types now have symbolic
ACL actions in all three registration formats. The reader still has
no reported relation ACL in this inventory.

The [earlier checkpoint](corpus/typed-coverage-v0.37/2026-12-21-execution/README.md)
had 756 successes and 370 deferrals. The additional 24 rejections
come from four SCHEMA and four FOREIGN DATA WRAPPER commands for
each registration format. The effective privilege lists show that
`pg_monitor` has no rights on these objects.

An earlier checkpoint had 654 successes and 472 deferrals.
[Owner revocations](owner-acl-transitions.md#revocation-without-column-acls)
account for the subsequent 102 successes. They cover 16 statements against the seeded
table and 18 against the sequence for each of three registration formats.
The eight sequence column errors per registration still yield `42703`.
These counts describe supplied catalog contexts. They overlap the
existing role and object privilege replays and leave bare table-list
coverage unchanged. Additional malformed, mixed and null-ACL controls
are excluded from the totals.
