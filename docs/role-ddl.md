# PostgreSQL role definitions and changes

[Role catalog changes](role-transitions.md) describes the additional judgments available with an explicit empty table list and the catalog assumptions they require.

The `sqlean-pg16-role-ddl-v0.1` contract covers PostgreSQL 16 role, user and group declarations. The typed AST represents Boolean flags, PASSWORD and ENCRYPTED PASSWORD, CONNECTION LIMIT, VALID UNTIL, SYSID, parent roles, ordinary members and administrators. ALTER supports changes to these attributes under the PostgreSQL grammar for each alias. DROP accepts an ordered role list and optional IF EXISTS. Reserved names, unknown options and the removed UNENCRYPTED PASSWORD spelling retain their PostgreSQL grammar-action errors. The Lean theorem `action_no_transition` excludes every successful role-catalog transition for a rejected action.

The parser preserves the role, user, or group spelling and all seven Boolean flags. `CREATE USER` defaults to LOGIN. All three forms default to INHERIT. Each explicitly supplied setting overrides its default. Repeated settings, including LOGIN followed by NOLOGIN, are invalid. ALTER preserves every omitted flag. Quoted names keep their PostgreSQL identifier values. An unquoted role specifier such as CURRENT_USER resolves through the session context for ALTER.

The declaration checker applies CREATE and ALTER privileges, checks option conflicts, and computes role attributes and membership grants under the supplied session. It distinguishes SQL NULL and a stored password through `passwordFree`. Empty strings clear the password. Existing encoded verifiers whose interpretation needs PostgreSQL's cryptographic checks return `unsupported`. The expiration rules cover explicit UTC ISO timestamps, the epoch and the two infinities. Other input formats can depend on PostgreSQL's timezone and date parsing configuration.

The native gate replays 300 generated statements and 208 unchanged regression inputs. PostgreSQL accepted 225 under its test catalog and rejected 283. The gate compares the original SQL and the rendered SQL, including role attributes, memberships and effective privileges. Its additional controls exercise self-grants, default login, password clearing, ordered member lists and transactional failure. [PostgreSQL role declaration gate](../scripts/check_role_declarations_cli.py)

## Checking a command before the role catalog is available

With an explicit schema containing `tables` and optionally `schemaState` and an empty `rawModeVariables`, the parser can decide some role commands before the caller supplies `roleCatalog`. Without `schemaState`, a written name may denote an existing role. A well-formed `schemaState` closes the set of role names and identifies both session and current users. Supplying `roleCatalog` always invokes the full transition checker, including its checks on incomplete or inconsistent state.

* `ALTER ROLE CURRENT_ROLE` requests no attribute changes. Its projected successor is the supplied input. The same holds for `CURRENT_USER` or a target known to be the current user. An explicit name starting with `pg_` is reserved even when that name belongs to the current role.
* `ALTER ROLE absent` fails with `42704` when the supplied role names exclude `absent`. A distinct existing target may require superuser information. In CREATE and ALTER, conflicting attributes fail before a connection limit below −1. Both errors precede catalog lookup. ALTER ROLE and ALTER GROUP check a written reserved name first.
* `GRANT SELECT(x) TO recipient` resolves the grantor and recipients before rejecting the column list with `0LP01`. A missing recipient gives `42704` first.
* `DROP ROLE CURRENT_USER` first checks superuser or CREATEROLE authority. Failure gives `42501`. With authority, PostgreSQL rejects that target with `22023`.

For DROP with an implicit first target and for membership grants and revocations with column lists, the [transition rules](../SQLean/RoleContract/Spec.lean) exclude success for every actor and state. When the first error depends on an unresolved predicate, the declarative and executable answers are `invalid` and `rejected` with `role.no_transition`. Both keep the resolution tree for the first error and omit a successor. A quoted name like `"current_user"` is an ordinary role name. The DROP proof only applies when the first target is implicit.

A grant that includes the target role among its recipients cannot succeed. The proof uses the fact that the starting role is in its own membership closure, even for an empty graph. It covers grants to lists of members, ALTER GROUP ADD USER and self-membership in role declarations. CURRENT_USER and CURRENT_ROLE always identify the same actor. SESSION_USER can differ. Neither a revocation nor a reference to a distinct principal triggers this rule.

The checker also excludes an expiration when the registered timestamp input rules establish an error. An unrecognized timestamp format still requires input evidence. With only a table list, `ALTER ROLE CURRENT_USER VALID UNTIL 'value_1'` gives `role.no_transition`. The bootstrap actor reaches `22007`. An ordinary actor can encounter `42501` first.

An open command keeps `status = unsupported`, the `role.catalog` diagnostic and `evidence = none`. Its additional `staticContract` has kind `role-resolution`. The `obligations` array describes typed inputs for the branches, including prerequisites of delegated checks. The `resolution` tree tests predicates in order. Stop at the first unknown predicate. Leaves can reject with an SQLSTATE, preserve the role projection, or delegate to the full role checker. A delegated check may require further facts. No successor is emitted while a decision is pending.

[The Lean specialization rules](../SQLean/RoleContract/Prerequisites.lean) prove determinism and agreement between specializing a residual and checking from the beginning with the same additional facts. They also relate implicit no-option ALTER and missing named targets to the full declaration transition. [The paired gate](../scripts/check_role_prerequisites_cli.py) checks 486 pinned production pairs. With an empty table list, the checker returns 425 valid and 61 invalid results under the reported assumptions. With only the initdb role names supplied, 466 have decisions. The gate preserves all 486 prior reports with full role metadata. In a disposable PostgreSQL 16.15 cluster, 484 pairs run with forced rollback under both the bootstrap and an ordinary actor. Two literal password pairs receive Parse checks only. The gate also checks first errors, a predefined current user and malformed inputs.

For [changes to the current user](session-actions.md), the actor can remain symbolic. Four SET NAMES commands, one PASSWORD NULL command and the two literal password commands have transitions for every matching complete catalog. The [conditional creation](role-creation.md) and [removal](role-removal.md) proofs cover two more pairs. These rules and initial refusals decided 44 of 486 pairs. [Conditional role transitions](role-transitions.md) covered 420 more and [bootstrap lookup](role-routine-lookup.md) decided the final 22. The [separate password and planner gate](session-actions.md#password-presence-and-planner-defaults) uses synthetic NOLOGIN roles for executable examples.

### Role lookups from session settings

For attribute-free `ALTER ROLE` and `ALTER USER`, a caller can supply `tables` and [session settings](guc-contract.md) without a separate `roleCatalog`. The checker uses the immediate role and session authorization. It validates the commit and rollback identities separately, including any `is_superuser` displays. After grammar checks, a role command in a failed transaction on the primary returns `25P02` before role lookup. Recovery is outside this rule. When `transaction_read_only` is omitted, the standalone contract assumes a writable transaction. A current value of `on` rejects the command with `25006` before lookup.

For a writable session, a nonsuperuser targeting a superuser gets `42501`. Otherwise, a successful lookup leaves the projected catalog unchanged. An omitted target in the settings inventory is unknown. A consistent `schemaState` can establish absence and yield `42704`. The two snapshots must agree on both identities and all observed role names. A full role catalog takes precedence. An observed superuser flag also supports [attribute and setting changes](session-actions.md#with-an-observed-session).

The Lean theorem [transition_iff](../SQLean/RoleContract/Session.lean) proves the correspondence between a decided permission check and the full declaration transition on every agreeing state after grammar actions. The [PostgreSQL comparison](../scripts/check_session_role_resolution_cli.py) registers 389 keyword identifiers as actual roles. An ordinary actor can look up 259 and receives `42501` on the other 130. The checks include 21 identity cases, four read-only cases and 14 guards on which facts may be used.

### Known role names with missing superuser flags

A writable superuser can run `ALTER ROLE peer LOGIN` when `schemaState.roles` includes `peer` and `sessionSettings.roles` omits it. The checker evaluates the command with each possible superuser flag for `peer`. It returns an action or SQLSTATE only when both checks decide and agree exactly. A nonsuperuser trying to look up the same peer can still get `unsupported` because the missing flag affects permission.

The [Lean proof of agreement](../SQLean/RoleContract/SessionAccess.lean) covers every consistent completion with an entry per role, the effective membership graph, role settings and any supplied `currentDatabase` present. In each such catalog the actual flag selects one of the two proofs. This supports unchanged lookups, attribute and setting updates, duplicate role errors and self-membership errors. The separate failed-transaction rule checks the session phase and proves that ordinary session authorization cannot proceed.

The [PostgreSQL 16.15 comparison](../scripts/check_role_session_access_cli.py) replays the original 444 generated role statements, including the conditional CREATE GROUP and DROP ROLE. It runs all 444 in a failed transaction. In writable sessions, it registers the 389 lookup targets, hides their privilege flags and verifies 389 unchanged successes. A further 27 commands run twice, once for an ordinary peer and once for a superuser peer. Of those 54 probes, 46 succeed, 36 change the observed catalog and eight fail. Twelve controls remain unresolved. The gate compares both SQL spellings and both assurance levels. These results depend on the supplied session facts and leave the table-only count unchanged.

## Catalog

The input combines the existing `schemaState` used by CREATE SCHEMA with a `roleCatalog` property. This example describes a superuser administering a password-free application role.

```json
{
  "tables": [],
  "schemaState": {
    "roles": ["root", "reader"],
    "sessionUser": "root", "currentUser": "root", "databaseCreate": true,
    "settableRoles": ["root", "reader"], "namespaces": []
  },
  "roleCatalog": {
    "bootstrap": "root",
    "entries": [
      {"name":"root","flags":["SUPERUSER"],"admin":true,"dropClear":false,"passwordFree":false},
      {"name":"reader","flags":["INHERIT"],"admin":true,"dropClear":true,"passwordFree":true}
    ]
  }
}
```

Supply complete role names and the effective SET roles, database privilege and namespace inventory in schemaState. Supply attribute rows for the current role and each existing target. The bootstrap role is the identity with OID 10. A missing attribute row for an existing role yields unsupported. The flags list contains every enabled attribute among SUPERUSER, CREATEDB, CREATEROLE, INHERIT, LOGIN, REPLICATION and BYPASSRLS. The admin field records the current role's effective ADMIN option on the row, including superuser authority. A true passwordFree field attests that the role has no password hash. This avoids a rename silently clearing an MD5 credential.

An optional `connectionLimit` records the stored integer. An optional `validUntil` records SQL NULL or the UTC expiration timestamp. For a CREATEROLE actor, supply the membership graph and `selfGrant` as the two Boolean flags for INHERIT and SET in `createrole_self_grant`. The catalog transition distinguishes the bootstrap-issued ADMIN grant from the creator's optional self-grant.

A true dropClear field attests that the target has **no role memberships in any direction, including as grantor**, and no ownership, privileges or other dependent objects across the cluster. The checker additionally rejects an owner recorded in schemaState.namespaces. Absence of a namespace owned by a role supplies only one part of the DROP check. A false dropClear field leaves dependency status unknown. Privileges, membership clearances and the catalog must reflect the same standalone session, outside a security-definer or SET SESSION AUTHORIZATION transition.

The checker certifies superuser creation. PostgreSQL automatically grants ADMIN on a new role to a non-superuser creator and can grant SET or INHERIT depending on createrole_self_grant. A non-superuser requesting a forbidden attribute receives invalid. An otherwise eligible non-superuser creation returns unsupported. Attribute changes and renames support a non-superuser with CREATEROLE and effective ADMIN on an ordinary target. Additional restrictions apply to SUPERUSER, CREATEDB, REPLICATION and BYPASSRLS. The bootstrap role must retain SUPERUSER. Changes to the current role's superuser status require recomputing database privileges and stay outside the contract.

Each positive full-catalog certificate contains the supplied schema and role states, well-formedness of both endpoints, current-role binding and an independent RoleContract.Transition proof. The CLI returns a reusable outputCatalog with the new flags, role names, SET role names and namespace owners. A role OID, ACL entries, credential bytes, expiry, connection limits, locks, hooks, concurrent catalog changes and commit are outside the represented state. Role renaming preserves OID-based ownership. The output translates the owner names of all declared schemas. Other JSON properties are carried through as caller data.

The native gate compares original and canonical statements to PostgreSQL 16 role attributes, namespace ownership, effective SET and ADMIN privileges, or rejection SQLSTATE. It runs in a disposable private cluster. The pinned upstream syntax is in [gram.y](../fixtures/postgresql_grammar/source/src/backend/parser/gram.y). Permission and dependency checks are in [PostgreSQL 16.15 user.c](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/user.c).

## GRANT and REVOKE role membership

Single-role, single-member grants and revokes use the same typed role statement and certificate. GRANT accepts ADMIN, INHERIT and SET options and an optional GRANTED BY role. REVOKE accepts each individual OPTION FOR form, full removal, RESTRICT or CASCADE, and an optional grantor. Each pg_auth_members edge is identified by all three names. Grants made by a different grantor remain distinct. A new edge defaults to ADMIN false, SET true and the member's current INHERIT attribute. Reissuing a grant changes only the specified flags.

Supply a complete graph under `roleCatalog.memberships`. The following example describes an empty graph for the connected database. In a live installation include all existing membership rows, including cluster-provided rows.

```json
{
  "edges": [],
  "objectClear": ["team", "reader"],
  "databaseOwner": "root",
  "databaseCreateGrantees": ["root"],
  "publicDatabaseCreate": false
}
```

An edge has the shape `{"role":"team","member":"reader","grantor":"root","admin":false,"inherit":true,"set":true}`. Include `pg_database_owner` in the supplied role names. The checker adds the implicit membership of the current database owner during traversal. databaseCreateGrantees lists role identities with direct CREATE ACL entries on this database, including applicable default ACLs. publicDatabaseCreate records any CREATE privilege granted to PUBLIC. objectClear lists roles known free of all nonmembership dependencies across the cluster. With a graph, dropClear must also account for appearances as the granted role, member or grantor. All effective fields in the input must agree with these facts.

For an accepted change the independent transition records the original graph, resolved target, member and issuer, permission proof, cycle and dependent-grant checks, and the exact successor. The checker recalculates effective SET roles, database CREATE through inherited privileges, and effective ADMIN on each supplied role. It checks membership cycles across all edges, separately from the flags governing SET and inheritance. RESTRICT rejects removal with dependent grants. CASCADE removes grants issued through lost ADMIN and continues when a downstream issuer loses its final ADMIN source.

A superuser's default grantor is the bootstrap role. An ordinary actor can issue grants as a direct admin or through a unique inherited admin. An explicit grantor must be an identity whose privileges the actor possesses. For GRANT, an ordinary grantor also needs direct ADMIN on the target. Cases with multiple equally plausible inherited grantors and complex regrant chains remain unsupported. The checker processes the targets and recipients in order and checks the resulting membership graph. Commands granting privileges on tables, schemas and other objects are separate grammar families.

The native gate reads the physical pg_auth_members rows, role attributes, database ACLs and pg_has_role results from a disposable PostgreSQL 16 cluster. It checks source and canonical forms, ordered option overrides, grantor-specific rows, lost-set and inherited database privileges, empty revocations, dependent-grant refusal, and recursive cascade.

## Persistent role and database settings

`ALTER ROLE` and `ALTER USER` accept SET, SET FROM CURRENT, RESET and RESET ALL, with an optional IN DATABASE clause. The named-role form permits a user to change its own settings. Administration of another role requires the applicable superuser or CREATEROLE and ADMIN authority. The ALL form requires a superuser unless IN DATABASE identifies a database owned by the actor directly or through inherited privileges. See [database-specific role defaults](database-role-actions.md) for the ownership inputs.

The PostgreSQL 16.15 settings profile accepts application_name, [43 Boolean USERSET parameters](role-boolean-settings.md), [16 enum parameters](role-enum-settings.md), [64 numeric parameters](role-numeric-settings.md) and [client encoding](client-encoding.md). The reset rules cover 139 visible stock keys. The Boolean literals follow the standalone GUC contract. Persistent configuration records the precise string received by PostgreSQL. For example, a quoted value `'YeS'` remains `YeS` in pg_db_role_setting. The key uses the canonical GUC name. SET FROM CURRENT stores `on` or `off` for the three declared session values below. Other current values remain unobserved. SET TO DEFAULT or RESET removes the key. A row disappears when its last assignment is removed. RESET ALL is supported for superusers, and for ordinary users when all entries in the selected row are known USERSET settings.

Include the complete set of database names and relevant pg_db_role_setting rows as `roleCatalog.settings`. The database or role field is null for an all-database or all-role row. Settings in each row retain their PostgreSQL array order. The optional current object supplies effective values for FROM CURRENT. Unrelated settings in a supplied row keep their names, values and positions when another key changes.

```json
{
  "databases": ["postgres", "app"],
  "rows": [
    {"role":"reader","database":null,
     "values":[{"name":"enable_hashjoin","value":"YeS"}]}
  ],
  "current": {"enable_seqscan":true,"enable_indexscan":true,"enable_hashjoin":false}
}
```

The parser also preserves dotted names, value lists and special SET forms. An optional `roleCatalog.settings.customParameters` array describes dotted names that are unregistered or currently placeholders. Each entry supplies `name`, `reservedPrefix`, the acting role’s effective `setGranted` privilege and the nullable `current` display value. PostgreSQL validates a persistent placeholder assignment through superuser authority or a parameter SET grant. Loading an extension can reserve the prefix and prevent an unregistered assignment with SQLSTATE 42602. An absent row can skip RESET validation. When validation creates a placeholder, its effective display becomes an empty string, independently of the stored value. Installed extension parameters require their own value and check-hook evidence. SET NAMES DEFAULT removes client_encoding. SET TRANSACTION modes in a role default follow PostgreSQL’s row-dependent handling of multi-setting clauses.

An accepted statement derives a SettingsUpdate and preserves the current session values. The successor records defaults for later sessions. Role rename and drop also update or remove the corresponding persistent configuration rows. The native gate compares the stored rows against pg_db_role_setting and opens new sessions to check login behavior after SET and RESET. PostgreSQL's catalog update is defined in [pg_db_role_setting.c](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/catalog/pg_db_role_setting.c).

ALTER GROUP ADD USER and DROP USER share PostgreSQL’s role membership machinery.
The checker resolves one grantor for the whole member list, applies each change in
order and returns the resulting membership graph, including INHERIT and SET
options and dependent grants. [Membership rules](../SQLean/RoleContract/Spec.lean) · [PostgreSQL comparisons](../scripts/check_membership_cli.py)

## Reusing an object ownership inventory

With `objectOwners` the checker can reuse the current and session users
and the superuser flags. For example, `ALTER ROLE reader` leaves the
inventory unchanged if the actor is a superuser and `reader` is present.
If the row is absent, only a matching `["pg_authid","reader"]` in
`closedNames` proves the lookup failed. A closed type name supplies no
role information. A missing fact about a grantor still prevents the
checker from using an error on a later grantee.

[Owners.full_answer](../SQLean/RoleContract/Owners.lean) proves agreement
with the prerequisite tree on every matching full state. The positive
case also has a full transition proof. The [native replay](../scripts/check_owner_roles_cli.py)
checks 449 pairs with the relevant role keys closed. The
[symbolic role actions](owner-role-actions.md) resolve 22 of the
previously open cases. In total 22 succeed, 422 fail lookup, one fails
on self-membership and four need database evidence.
With the 389 keyword targets installed
and an ordinary actor, 259 succeed and 130 fail on protected superusers.
The two populations overlap. For each supplied inventory all cases
previously deferred.
