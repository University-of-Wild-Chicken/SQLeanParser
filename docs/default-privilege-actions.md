# Symbolic ALTER DEFAULT PRIVILEGES actions

For a global template whose owners and grantees all denote the current role,
an explicit `{"tables":[]}` is enough to check the change. For example,
`ALTER DEFAULT PRIVILEGES GRANT USAGE ON SEQUENCES TO CURRENT_ROLE`
returns `valid` at the contract tier and `checked` at the executable tier.
Both reports contain this `defaultPrivilegeAction`.

```json
{
  "owners": ["current"],
  "schemas": [null],
  "kind": "sequences",
  "edit": {"operation": "grant", "grantOption": false},
  "privileges": ["usage"],
  "grantees": ["current"]
}
```

The same action can leave an existing ACL unchanged, create a template or
restore the built-in default and remove a row. The compact report omits
`catalogUnchanged`, `outputCatalog` and `outputSequenceState`. Its
`staticContract` retains the registration fields needed for a concrete
[template and role successor](default-privileges.md).

## Resolving names

Adding just a well-formed `schemaState` to `{"tables":[]}` supplies all role
and schema names, the current user and the session user. An optional empty
`rawModeVariables` list is allowed. The checker can now resolve schema lists,
named recipients, PUBLIC and SESSION_USER, and explicit owners equal to
the current user. It can rule out missing roles (`42704`), missing schemas
(`3F000`), schema-scoped defaults on schemas (`0LP01`) and grant options
for PUBLIC (`0LP01`). A different existing owner can require inherited
privileges. The action checker leaves that authorization open. A complete
registered checker takes precedence, including its catalog consistency tests.

An action uses `"current"` for CURRENT_USER and CURRENT_ROLE, `"session"`
for SESSION_USER, `"public"` for PUBLIC and `{"name":"…"}` for an explicit
identifier. A null schema selects the global template. The action expands
ALL, preserves repeated references, and carries the revoke option and
cascade flag. Apply it to a stable owner-issued registry in a writable
session. Locks, external hooks, event triggers, concurrent changes and
commit are outside this check.

## Evidence

[The Lean module](../SQLean/DefaultPrivilegeContract/Actions.lean) proves
in `Success.unique` that each accepted action has exactly one `Valid`
template successor for every matching session and prior registry.
`registered` connects that successor to the full checker’s role clearance
and sequence-default projections. `Success.complete` constructs a full
certificate given the concrete registry, actor binding, sequence linkage
and input and output storage checks. Each refusal excludes every `Valid`
transition on matching inputs. The compact judgment leaves storage
consistency to registration.

[The PostgreSQL 16.15 replay](../scripts/check_default_privilege_actions_cli.py)
compares the source and canonical spelling at both assurance tiers. It
applies each emitted action to the hidden ACL projection and compares the
result with actual row presence, expanded rights and grant options. It
also checks shared dependencies of the fixture roles. Every observation
uses a rollback in an isolated local server.

| Input and native fixture | Cases | Success | Refusal | Changed ACL |
| --- | ---: | ---: | ---: | ---: |
| Global current-role pairs, empty registry | 36 | 36 | 0 | 12 |
| Same pairs, ordinary actor and five templates with grant options | 36 | 36 | 0 | 22 |
| Same pairs, mixed prior ACLs including an empty global row | 36 | 36 | 0 | 19 |
| Two schema-dependent pairs across those three fixtures | 6 | 4 | 2 | 4 |
| Unmodified upstream statements under matching actors | 27 | 26 | 1 | 20 |
| Additional name, grant option and precedence cases | 12 | 6 | 6 | 4 |
| Total | 153 | 144 | 9 | 81 |

These are 77 distinct SQL sources. The 27 upstream statements use the named
owner as current role where specified and supply the required role and schema
names independently of the surrounding files. Both table-only descriptors
with and without an empty raw variable list make the same 36 new decisions
in the 45-pair generated family. Seven earlier shape refusals stay intact
and two schema-dependent pairs defer without namespace evidence.
Run the gate with `--local-bin` and `--binary`. Add `--baseline` for the
older parser to require all 153 prior deferrals and the same native digest.
