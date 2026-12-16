# PostgreSQL role definitions and changes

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

An open command keeps `status = unsupported`, the `role.catalog` diagnostic and `evidence = none`. Its additional `staticContract` has kind `role-resolution`. The `obligations` array describes typed inputs for the branches, including prerequisites of delegated checks. The `resolution` tree tests predicates in order. Stop at the first unknown predicate. Leaves can reject with an SQLSTATE, preserve the role projection, or delegate to the full role checker. A delegated check may require further facts. No successor is emitted while a decision is pending.

[The Lean specialization rules](../SQLean/RoleContract/Prerequisites.lean) prove determinism and agreement between specializing a residual and checking from the beginning with the same additional facts. They also relate implicit no-option ALTER and missing named targets to the full declaration transition. [The paired gate](../scripts/check_role_prerequisites_cli.py) checks 486 pinned production pairs. It decides 11 under a tables-only snapshot and 434 with the complete initdb name inventory, and preserves all 486 prior reports with full role metadata. In a disposable PostgreSQL 16.15 cluster, 484 pairs run with forced rollback under both the bootstrap and an ordinary actor. Two literal password pairs receive Parse checks only. The gate also checks first errors, a predefined current user and malformed inputs.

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

A superuser's default grantor is the bootstrap role. An ordinary actor can issue grants as a direct admin or through a unique inherited admin. An explicit grantor must be an identity whose privileges the actor possesses. For GRANT, an ordinary grantor also needs direct ADMIN on the target. Cases with multiple equally plausible inherited grantors and complex regrant chains remain unsupported. The typed parser currently limits each command to one target and one member. Commands granting privileges on tables, schemas and other objects are separate grammar families.

The native gate reads the physical pg_auth_members rows, role attributes, database ACLs and pg_has_role results from a disposable PostgreSQL 16 cluster. It checks source and canonical forms, ordered option overrides, grantor-specific rows, lost-set and inherited database privileges, empty revocations, dependent-grant refusal, and recursive cascade.

## Persistent role and database settings

`ALTER ROLE` and `ALTER USER` accept SET, SET FROM CURRENT, RESET and RESET ALL, with an optional IN DATABASE clause. The named-role form permits a user to change its own settings. Administration of another role requires the applicable superuser or CREATEROLE and ADMIN authority. The ALL form has a positive rule for superusers. A database owner who is an ordinary role can change database-wide defaults in PostgreSQL. The checker leaves that case unsupported.

The settings profile accepts application_name and the three Boolean USERSET parameters and literal values from the standalone GUC contract. Persistent configuration records the precise string received by PostgreSQL. For example, a quoted value `'YeS'` remains `YeS` in pg_db_role_setting. The key uses the canonical GUC name. SET FROM CURRENT stores `on` or `off` from declared session values. SET TO DEFAULT or RESET removes the key. A row disappears when its last assignment is removed. RESET ALL is supported for superusers, and for ordinary users when all entries in the selected row are known USERSET settings.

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
