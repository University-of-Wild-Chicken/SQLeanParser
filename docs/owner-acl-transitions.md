# GRANT and REVOKE with relation and column ACLs

PostgreSQL 16.15 can revoke a privilege on a relation and on its
individual columns in one statement. A sequence also has columns.
For example, all three statements below can operate on one sequence.

```sql
GRANT SELECT (last_value, xmax) ON counter TO reader WITH GRANT OPTION;
REVOKE GRANT OPTION FOR SELECT ON SEQUENCE counter FROM reader;
REVOKE SELECT ON counter FROM reader;
```

The first statement uses the TABLE spelling, with TABLE omitted. It
adds two grant options. The second removes the options but retains the
privileges. The last removes both column grants. The explicit SEQUENCE
spelling rejects a column list. ALL with a sequence column list through
the TABLE spelling grants SELECT alone.

## Ownership and attribute facts

Supply an empty `tables` list and one of the
[ownership inventories](partial-privileges.md). Target names must be
closed, including possible shadowing objects. The actor must own each
selected object. All relevant ACLs must consist of direct owner grants.
Each command can name multiple objects, including repetitions.

The optional sibling `relationAclColumns` lists complete attribute
inventories keyed by `pg_class` OID. The following fragment describes
a one-column table with one direct grant.

```json
{
  "relationAclColumns": [
    {
      "oid": 20001,
      "defaultAcl": true,
      "columns": [
        {"name":"tableoid","acl":[]},
        {"name":"cmax","acl":[]},
        {"name":"xmax","acl":[]},
        {"name":"cmin","acl":[]},
        {"name":"xmin","acl":[]},
        {"name":"ctid","acl":[]},
        {"name":"n","acl":[{"grantor":"owner","grantee":"reader","privilege":"SELECT","grantable":true}]}
      ]
    }
  ]
}
```

* Include every live attribute and omit dropped attributes. Include
  system columns on tables, sequences and materialized views. Ordinary
  views have no implicit system columns. Sequences have exactly three
  additional columns, `last_value`, `log_cnt` and `is_called`.
* `defaultAcl` records a physically NULL `relacl` and must agree with
  the owner's object row. It permits expansion to the hardcoded owner
  privileges. A column-only write preserves that NULL. A relation write
  stores the expanded ACL even when the effective rights are unchanged.
* Attribute ACLs are expanded sets. An empty array represents no grant.
  Grantors and named recipients must be registered roles. PUBLIC has
  a null grantee. Privilege names use the uppercase spelling from
  `aclexplode`.

A table-level GRANT, a DELETE revocation or a sequence USAGE revocation
can use an explicit object ACL without column facts. A SELECT revocation
can affect columns. The checker can preserve that effect symbolically
when the recipients are limited to the owner and PUBLIC. It
also supports explicit ACLs of separately grantable named types and
domains, including TYPE spelling for a domain. The physical object
kind determines the effective privileges. Implicit array and relation
row types remain outside this transition.

## Revocation without column ACLs

Consider an owner who granted SELECT on a column to PUBLIC. A subsequent
`REVOKE SELECT ON items FROM PUBLIC` can leave the table's expanded ACL
unchanged while removing that column grant. Omitting `relationAclColumns`
does not establish that the column had no grants.

The [revocation checker](../SQLean/PrivilegeContract/OwnerRevocations.lean)
uses an explicit object ACL and requires the owner to issue the command.
The only recipients in this projection are the owner, who retains implicit
grant options, and PUBLIC, which cannot hold grant options. Named columns
must be known from the relation kind. These include the system attributes
of tables and the fixed fields of sequences. Ordinary views can give any
name to a user column, so no attribute is implied for a view.

Alongside `outputObjectOwners`, the reply gives `objectOwnersUnchanged`
and `columnRevocation`. It omits `catalogUnchanged` because the omitted
grant rows can change. To apply the action to a full attribute inventory,
match the relation identity, grantor, grantee and privilege from each
request. If the request names a column, match only that column. A null
column means all live columns. Remove matching grants, or clear just
their grant option when `optionOnly` is true.

Under `Completion`, a full inventory must be well formed, agree on
object ACLs and request expansion, have an admissible issuer and contain
direct owner grants on the selected objects. The theorem
`Transition.complete_revoke` constructs a valid full transition under
these hypotheses and proves agreement of the object ACLs up to order
and of the symbolic action on column grants. The hypotheses concern
only the input. The theorem also covers mixed relation and column lists
and both settings of CASCADE.

## Decision and successor

[OwnerEdits](../SQLean/PrivilegeContract/OwnerEdits.lean) checks the
grantor, targets, recipients and mask before inspecting the first
object's requested columns. A missing field on a sequence can yield
`42703` even without a column inventory. An unknown earlier lookup
keeps that result open. A known invalid grant option for PUBLIC or
USAGE on an ordinary table yields `0LP01`.

PostgreSQL checks relation-level USAGE before the ordered column
privileges. A relation-level grant with at least one effective
right also checks the PUBLIC grant option before expanding any column
items. For example, `GRANT nonsense(n), SELECT ON items TO PUBLIC WITH
GRANT OPTION` fails with `0LP01` even though the first item would
otherwise give `42601`. RULE contributes no effective rights, and
neither does INSERT on a sequence. `RelationOption.excludes` proves
that no valid transition can include this PUBLIC grant option.

Within each column item the right precedes its names.
For example, `GRANT DELETE (absent) ON items TO PUBLIC` fails with
`0LP01` because DELETE is unavailable on columns. An unrecognized
privilege gives `42601`. An unknown earlier column blocks either
diagnostic. `SelectionError.excludes_any_columns` rules out a full
derivation when the right fails even with every written name available.

The [ordinary ACL contract](../SQLean/PrivilegeContract/Spec.lean)
checks each projected transition. `outputObjectOwners` is the updated
object list. With a supplement, `outputRelationAclColumns` is its
successor. `Transition.successor` proves that reprojecting the two
outputs recovers a valid state with the same ACL entries.
`Transition.permutation` proves agreement up to entry order, while
`Transition.unchanged` and `Transition.untouched_columns` preserve
unselected rows. `revoke_column` proves removal of a matching attribute
grant on tables and sequences. `SelectionError.excludes` and
`PublicOption.excludes` rule out the corresponding full derivations
under their stated target and projection hypotheses.

Completeness of user columns and effective role facts is assumed.
Delegated chains can distinguish RESTRICT from CASCADE and remain open.
The projection excludes schema-wide expansions, concurrent DDL, event
triggers and updates to dependent catalogs.

## Differential coverage

[The PostgreSQL check](../scripts/check_owner_acl_transitions_cli.py)
executes both spellings in rolled-back transactions. It compares ASTs
and declarative reports for every pair, the executable tier per outcome
in each context, and expanded object and column ACLs after every
successful command. The rows below count source and canonical SQL once
per fixture for **one** ownership registration.

| Fixture | Pairs | Valid | Invalid |
| --- | ---: | ---: | ---: |
| Sequence, no column registration | 13 | 4 | 9 |
| Two tables, no column registration | 5 | 4 | 1 |
| Domain and enum | 15 | 14 | 1 |
| Table and sequence | 20 | 12 | 8 |
| View and materialized view | 10 | 5 | 5 |
| Default and seeded table ACLs | 150 | 126 | 24 |
| Default and seeded sequence ACLs | 148 | 116 | 32 |
| Total | 361 | 281 | 80 |

Across `objectOwners`, `renameState` and `catalogObjects`, these
are 1,083 previously deferred cases, 843 valid and 240 invalid.
The same SQL may recur with different inputs. Seventeen additional
controls preserve uncertainty, including a delegated column chain
that PostgreSQL rejects under RESTRICT and permits under CASCADE.
Use `--binary` with the previous executable and `--baseline` to
require prior deferral. [Lean tests](../Tests/OwnerEdits.lean)
cover the transition, error ordering and guards.

### Revocation and column diagnostics

[The second PostgreSQL check](../scripts/check_owner_revocations_cli.py)
runs each statement in two database states that have identical visible
object inventories and different hidden column grants. It applies the
emitted action independently to both sets of grants, then compares every
object and attribute ACL against PostgreSQL 16.15. Both hidden states,
canonical spelling and sampled executable-tier runs count once per
source and registration.

| Fixture | Source statements | Valid | Invalid |
| --- | ---: | ---: | ---: |
| Two tables with a dropped attribute | 31 | 18 | 13 |
| Two sequences | 34 | 20 | 14 |
| A table and a sequence | 24 | 14 | 10 |
| A view and a materialized view | 17 | 10 | 7 |
| Total per registration | 106 | 62 | 44 |

Across all three registrations, 186 cases yield a successor and 132
yield a rejection. Use `--binary` with the previous executable and
`--baseline` to check that all 318 were deferred. Fourteen uncertainty
controls and the PUBLIC grant ordering checks remain outside those
counts. [Lean tests](../Tests/OwnerRevocations.lean)
cover public grants, self-revocations, lookup order and the completion
theorem.
