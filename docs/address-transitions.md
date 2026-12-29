# Comments, extension members and security labels

The [address checker](../SQLean/CatalogObjectContract/Transitions.lean) turns
an object reference into a catalog address and checks a single command at
that address. For a compact input of `{"tables":[]}`, optionally with
`"rawModeVariables":[]`, it can supply the missing object inventory as
an explicit hypothesis. Inspect `externalConditions` and
`addressTransition.inventory` before using the result. Fully supplied
inventories still go through the existing catalog and provider checkers.

For example, consider these two independent commands.

```sql
COMMENT ON DOMAIN japanese_postal_code IS 'DOMAIN test';
COMMENT ON SUBSCRIPTION regress_testsub IS 'test subscription';
```

The compact check supposes that each named target exists, belongs to the
bootstrap superuser and has a description of `prior`. Each command replaces
one description. In an unmodified cluster neither target exists. A name
such as `no_constraint` is subject to the same rule as any other identifier.
The spelling of a name cannot establish the absence of an object.

## Reading a result

* `staticContract` retains the object reference and the earlier lookup
  requirements. The top-level status gives the conditional judgment.
* `addressTransition.address` identifies a resolved target by catalog, OID
  and subobject number. The address is null on refusal. Application OIDs
  stand for identities within this statement. A large object keeps its
  written OID.
* `before` and `after` project the relevant descriptions and extension
  memberships, or the provider labels. A failed command preserves this
  projection. SQLSTATE identifies the first error.
* The inventory includes the argument type OIDs of routines and operators,
  parent domains of constraints, and identities for casts and transforms.
  The Lean proof of uniqueness relates two successful transitions from the
  same input. The stock test provider has its own policy and checker.

## Catalog assumptions

Each statement starts independently in PostgreSQL 16.15 as `sqlean_test`
with `pg_catalog` before `public`. The specified application signatures
exist without shadowing. The target has no extra grants, competing
extension dependencies or concurrent changes. The checker leaves explicit
inventories and unrecognized compact references to the existing paths.

**Comments.** A nonempty value replaces the existing description. A null
or empty value deletes it. The closed empty table list excludes extended
statistics. An operator with only a left operand fails the PostgreSQL 16
postfix check. PostgreSQL stores a subscription comment in
`pg_description` even though its security labels go in `pg_shseclabel`.
The full inventory result also reports the description catalog.

**Membership.** The named extension is installed. For ADD the target is
initially independent. For DROP it is already a member of that extension.
The check projects the target's own extension dependency and initial
privileges. Implicit companion objects are outside this projection.
The replay creates a real `postgres_fdw` extension and uses empty extension
packages for identity-only checks in a disposable PostgreSQL installation.
The transform test binds a real transform row to a language identity.
It does not execute a language handler or contact a foreign server.

**Labels.** Only PostgreSQL's test provider `dummy` is loaded. The target
starts without a label. An unknown provider fails with `22023`. Unsupported
label values fail with `42602`. Other providers, including SELinux, may
apply different policies.

## Regression evidence

The [replay](../scripts/check_address_transitions_cli.py) pins the original
and canonical SQL, typed trees, previous reports and native results.
It runs each spelling in a fresh rollback scope. It reads the descriptions,
dependency edges, initial privileges and labels back from PostgreSQL.
A separate session checks the original statement before installing any
target or loading the provider. A duplicate ADD tests the membership
assumption.

| Accepted upstream statements | Valid | Invalid |
| --- | ---: | ---: |
| COMMENT | 39 | 5 |
| ALTER EXTENSION ADD or DROP | 37 | 0 |
| SECURITY LABEL | 13 | 10 |

The generated grammar replay adds 24 separate cases, including deletion
of a missing label and a missing statistics object. To repeat the checks
use PostgreSQL 16.15 with server development headers and the contrib modules.

```sh
python3 scripts/check_address_transitions_cli.py --local-bin /usr/lib/postgresql/16/bin
```
