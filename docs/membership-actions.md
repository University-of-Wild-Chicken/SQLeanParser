# Role membership changes

A role command can specify the grantor, the recipient and the membership
options without specifying the role graph. Consider this example.

```sql
GRANT staff TO reader WITH INHERIT FALSE, SET TRUE GRANTED BY manager;
```

With `{"tables":[]}`, the checker describes a valid change under explicit
assumptions. The session belongs to the bootstrap superuser `sqlean_test`.
The three ordinary roles have default attributes. The bootstrap user
has already granted `staff` to `manager` with the admin option. The graph
otherwise agrees with the stock cluster on the roles involved.

The `roleEffect` object lists the additional roles, issuer and
`requiredGrants`. Its `remove` and `insert` arrays describe the exact
membership rows that change. Here the new edge has `reader` as member,
`manager` as grantor, and only its `set` option enabled. Revocation
plans also require the indicated prior memberships, with all options
enabled. A named recipient can issue a non-admin grant to itself if
an independent admin edge authorizes it.

## Evidence and limits

The [Lean checker](../SQLean/RoleContract/MembershipActions.lean) builds
an input graph, runs the [concrete rule](../SQLean/RoleContract/Checker.lean)
and requires a well-formed result. `Checked.transfer` proves the transition
on the same projection of a larger roster. It retains edges across the
projection boundary so additional dependencies cannot silently disappear.
`Checked.excludesMissing` rules out a match when a required role is missing.
The claim concerns the projected roles and memberships. It does not
predict execution, concurrent changes or transaction commit.

An explicit schema inventory disables this construction. With a full
snapshot, the checker uses the supplied flags, actor and membership graph.
For example, the same statement can fail if `manager` lacks admin
authority or if the change creates a cycle. A missing role can take
precedence over both failures.

The rule handles named recipients in GRANT, REVOKE and ALTER GROUP,
including lists with distinct endpoints and at most 256 pairs.
Membership in `pg_database_owner` is implicit. The checker refutes
an explicit single grant involving that role at either endpoint.
It reports `role.no_transition`, since the first SQLSTATE can depend
on other catalog lookups.

## PostgreSQL 16.15 comparison

The [regression check](../scripts/check_membership_actions_cli.py)
prepares each command in a disposable cluster, compares the membership
rows before and after, and rolls back. It repeats the check for the
canonical SQL. Of 90 previously deferred commands, 87 have a conditional
transition and two involve `pg_database_owner`. PostgreSQL reports
`XX000` for both once the other roles exist. One command names the
granted role itself as grantor. It fails with `42501` in the test
catalog and stays deferred with only a table list.
