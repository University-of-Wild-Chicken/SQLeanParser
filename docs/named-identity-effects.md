# Named role and session authorization assignments

Suppose the authenticated login is a superuser. It has switched session
authorization to an ordinary user and selected another effective role.
The following statements are evaluated independently from that state.

```sql
SET ROLE target;
SET SESSION AUTHORIZATION target;
```

If the target is absent, both commands fail with `22023`. If the target
exists and the ordinary session user lacks SET permission, the first
command fails with `42501`. The second succeeds because the original
login is a superuser. On success, the second command clears the selected
role and makes the target both session user and effective user.

## What the contract means

With only `{"tables":[]}`, there is no evidence that a named target
exists or that the caller may select it. The compact contract reports
`valid` for the conditional effect. It retains the `sessionSettings`
obligation and identifies the principal, target, error order and
successful action. For example, `SET LOCAL ROLE target` has scope
`localScope` and the following `staticContract.action`.

```json
{
  "kind": "conditionalIdentity",
  "name": "target",
  "principal": "session",
  "allowSetMembership": true,
  "absent": "22023",
  "denied": "42501",
  "onSuccess": {"kind": "selectRole", "name": "target"}
}
```

SET ROLE checks the session user. A superuser, the target itself or a
user with a chain of SET grants can select the role. Inheritance alone
does not grant SET. SET SESSION AUTHORIZATION checks the authenticated
login. It permits a superuser or the target itself. On either success
PostgreSQL recomputes `is_superuser` from the effective role.

The [Lean results](../SQLean/SessionGucContract/Spec.lean) in
`Identity.Named` apply to sessions with valid identity bindings.
`outcome` gives the ordered failures and successful transition.
`iff_success` characterizes when a legal, ready session has a concrete
certificate. `exact_output` fixes that certificate's successor. The
[compact report](../SQLean/SessionGucContract/IdentityActions.lean)
omits the concrete successor. A LOCAL assignment expires on commit.
Rollback restores the previous identity. The contract assumes a live
idle session or top-level transaction outside security-definer and
restricted-operation contexts.

## PostgreSQL 16.15 comparison

The [test](../scripts/check_named_identity_effects_cli.py) takes 159
distinct statements from the pinned upstream files. These include 78
role selections and 81 authorization changes, with 141 distinct target
names. There are 150 implicit assignments, eight explicit SESSION
assignments and one LOCAL assignment. All 159 previously deferred with
an empty table list. The test also checks 11 additional names and
spellings, including both LOCAL forms, quoted role names, and the
login itself.

Each row below counts the 159 upstream statements once. The effective
role before each command is the same ordinary role in all five setups.
The first setup contains five built-in target roles. The remaining
setups also create the other 136 targets.

| Authenticated login and session permissions | Success | Missing target | Denied |
| --- | ---: | ---: | ---: |
| Ordinary login, fresh target inventory | 0 | 153 | 6 |
| Superuser login and session | 159 | 0 | 0 |
| Ordinary login, INHERIT without SET | 0 | 0 | 159 |
| Superuser login switched to that ordinary session user | 81 | 0 | 78 |
| Ordinary login, indirect SET without INHERIT | 73 | 0 | 86 |

The final setup grants SET on the created targets through an intermediate
role. The 86 denials include all 81 authorization changes and five
selections of built-in roles. The test queries the server for both
membership rights and verifies that the effective role lacks SET on
the created targets.

The test executes each original and rendered assignment in its own
transaction. It checks rollback for all commands and commit independently
for successful commands. It compares the session user, effective user,
selected role and superuser flag during and after each success and
after rollback for each error. This gives 2,216 upstream executions and
164 further executions for the additional cases. Seventeen separate
static controls check partial inputs, closed role lists, RESET, DEFAULT,
ROLE NONE and malformed assignment lists.

Run from the repository root with psycopg 3 and PostgreSQL 16.15
binaries in `$PG_BIN`. Add `--baseline` and select the preceding parser
to check the earlier deferrals. The report lists the original and
rendered text with their static judgments. Each scenario records its
native observations in the same order.

```sh
python3 scripts/check_named_identity_effects_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json .lake/named-identity-effects.json
```
