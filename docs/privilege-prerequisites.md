# PostgreSQL 16 privilege prerequisites

A compact descriptor such as `{"tables":[]}` leaves roles, ACLs and most
object inventories open. For these privilege commands `staticContract` preserves
the edit, grant option, recipients, object class and requested privileges.
It also records lookup names or schema expansions, including repeated
occurrences. The normal registered checker runs first. An inconsistent or
partial registration cannot replace a required fact. The default privilege
checker can use a standalone schema inventory for names.

## Object and column grants

`privilegeState` describes the effective search path, roles, managed
objects and expanded ACLs. A null object ACL expands with `acldefault`.
Column grants are separate entries. The projection contains explicit
grant options. An owner retains implicit grant options independently of
those entries. The direct-owner checker can therefore grant to the owner,
revoke the owner's explicit rights or remove the stored grant options.
`PrivilegeContract.owner_revoke_preserves` proves that revoking the
owner's explicit rights preserves a different recipient's direct grant,
including under `CASCADE`. A delegated grant chain stays outside this model.

For relation grants, `TABLE` can designate a sequence. For type grants,
`TYPE` can designate a domain. Search-path shadowing precedes this choice.
The grant uses the resolved object's ACL mask. Policy, statistics and
maintenance checks retain exact-kind resolution.

Unknown privilege names and object-level rights incompatible with the
target class exclude success. A column list for a non-table target also
excludes success. Compact checks report this as a privilege defect. A
closed catalog can instead expose an earlier target or recipient error.
Legacy RULE contributes no rights. A schema-wide column request can
stay open because an empty expansion skips column validation.

An optional top-level `closedPrivilegeNames` field supplies negative
lookup evidence alongside `privilegeState`. For example,
`[["pg_class","orders"],["pg_namespace","archive"]]` asserts that the
projection accounts for every relevant object of either specified name
in its catalog. This covers the effective search path, explicit target
namespaces, shadowing objects and implicit identities. A caller unable
to account for a competing object must omit that pair.

An absent closed relation or sequence yields `42P01`, a database
`3D000`, a schema `3F000`, and other managed objects `42704`. Resolution
stops at the first unresolved target, before examining recipients. An open
earlier name, a wrong-kind object or a schema with uncertain visibility
cannot justify that negative result. `PrivilegePrerequisites.Missing.excludes`
connects the closed-lookup result to exclusion of the corresponding
registered transition certificate.

`scripts/check_object_privilege_pairs_cli.py` compares 87 generated pairs
under missing and matching object projections, plus ten revocations on
preexisting owner and reader rights. It compares expanded object and
column ACLs for both spellings in disposable PostgreSQL 16.15 sessions.
The missing projection has 47 relation, 24 other object, four database
and 12 schema failures. Each command also has a successful match
under a fuller catalog.

### Missing named relations

For a compact table list, consider a grant on two tables.

```sql
GRANT SELECT ON accounts, archive.ledger TO PUBLIC;
```

If the inventory includes `accounts` and excludes `ledger`, the second
name rules out the entire grant. The same rule covers REVOKE, even if
the grantee currently has no rights. It also covers requests with column
lists. In contrast, `GRANT SELECT ON ALL TABLES IN SCHEMA archive TO PUBLIC`
can succeed with no tables in `archive`.

The [lookup proof](../SQLean/PrivilegeTarget/Spec.lean) establishes that
a missing name precludes both TABLE and SEQUENCE resolution. Every
explicit name must resolve before a privilege transition can succeed.
The [checker](../SQLean/PrivilegeTarget/Checker.lean) reports
`acl.missing_relation`, records the missing path in `missingRelation` and
retains the requested edit and all target paths.

This requires a stable, complete list of possible relation names in
the requested schema or effective search path, including temporary
objects, views, foreign tables and sequences. Supplied tables, named key
indexes and stock catalog relations protect their names. The check leaves
a possible match open even if only an object of another kind is known.
An earlier namespace, grantor or privilege failure may determine the
first SQLSTATE.

The [PostgreSQL 16.15 comparison](../scripts/check_privilege_targets_cli.py)
replays 318 pinned upstream object privilege statements. With
`{"tables":[]}` the checker rejects 173 more GRANT and 50 more REVOKE
statements. PostgreSQL reports 219 missing relations, three missing schemas
and one missing grantor. The other 95 statements retain their catalog
obligations. In the separate set of 87 generated pairs, 43 table and four
sequence commands now have missing-target judgments and 40 remain open.
The registered-catalog comparisons above still cover all 87 pairs.

## Routine, large-object and parameter grants

`routineDropState` and `extendedPrivilegeState` together describe the
routine identities, closed OIDs, parameter registrations, ACL rows and
role privileges. A first malformed large-object token can still fail
before a lookup when the issuer is settled.

With `{"tables":[]}`, [conditional ACL actions](extended-acl-actions.md)
derive owner edits for 121 upstream statements and exclude success for
four inadmissible selections. Concrete inventories retain precedence.

`ExtendedPrivilegeContract.parameterTarget` resolves parameter aliases
and stored rows before testing new registrations. With no prior row,
`REVOKE` skips that name. A grant needs an actual registration or valid
custom spelling. A missing first grant name can therefore produce
`42602` before role or privilege errors. A non-superuser without inherited
bootstrap privileges gets `42501` on a selected parameter with only
bootstrap rights. Grants to other roles or PUBLIC may affect the result
and remain outside this denial rule.

The 37 conditionally resolved pairs in
`scripts/check_extended_privilege_pairs_cli.py` have both successes and
failures in the tested inventories. The additional parameter checks
compile `fixtures/parameter_privileges/registered.c` into a temporary
library and load it in one disposable backend after the stock checks.
It registers three single-component names for the generated pairs and
`no_such_guc` for the upstream replay. Six otherwise unknown generated grants
then succeed. A prior owner ACL plus `SET ROLE` turns two previously
skipped revocations into permission failures. A prior grant to the
acting role tests the warning case.

## Default privileges

Concrete template successors require `schemaState`, `roleCatalog` and
`defaultPrivilegeState`. A supplied sequence inventory must agree with
the template defaults. The compact result distinguishes three cases.

* A repeated scope clause, an inadmissible privilege selection or a
  schema filter on schema defaults excludes a registered certificate.
  The defect establishes impossibility. Another lookup may still
  determine the first PostgreSQL error.
* For global templates with only current-role owners and recipients,
  `DefaultPrivilegeContract.selfTemplate_step` proves existence of a
  `Valid` transition for any prior template registry when the actor is
  the session's known current user. The compact report now returns
  `valid` with `resolution = template-successor` and a
  [symbolic action](default-privilege-actions.md). Its registration
  obligations describe how to compute concrete rows and clearances.
* A standalone `schemaState` can also resolve explicit recipients and
  schemas for current-owner templates. Authorization to alter another
  existing owner's template still requires additional evidence.

`scripts/check_default_privilege_pairs_cli.py` checks 45 generated pairs
in a stock session and under an ordinary role with five seeded templates.
One repeated owner clause and six column lists fail in both sessions.
Thirty-six current-role transitions succeed in both. Two schema-dependent
commands change from `3F000` to success. The script checks the template
and role catalogs after each successful source and canonical command.
