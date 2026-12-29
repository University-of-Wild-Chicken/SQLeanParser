# Stock object addresses, owners and label providers

The [address checker](../SQLean/InitialCatalog/AddressLookup.lean)
specializes a pending object, owner or security label obligation with
`{"tables":[]}`, optionally including `"rawModeVariables":[]`. A richer
catalog, an explicit provider inventory or an earlier decision keeps its
own result. The report retains the original `staticContract` and first
diagnostic in `addressLookup.priorDiagnostic`.

## Lookup order

The caller can read the extra assumptions in `externalConditions`. Object
lookups use PostgreSQL 16.15 immediately after initialization, with the
bootstrap owner, the standard search path and no application objects. Each
command starts independently.

* `COMMENT` on a type or cast resolves the physical catalog address.
  The report gives the catalog, OID, subobject number, old value and
  new value. Assigning an empty string deletes the comment. Deleting
  an absent comment leaves the catalog unchanged. A conversion available
  through the input and output functions need not have a `pg_cast` row.
* `ALTER EXTENSION` checks the extension before the proposed member.
  In the initial database, `ALTER EXTENSION absent ADD FUNCTION missing`
  fails with `42704`. Substituting the installed extension `plpgsql`
  reaches the routine lookup and fails with `42883`.
* `ALTER OWNER` resolves the recipient before the object. When the role
  exists, an unknown schema can produce `3F000`. For operator classes and
  families, a missing access method can produce `42704` first.
* `SECURITY LABEL` requires provider selection before target lookup. With
  no providers the command fails with `22023`. The Lean theorem
  `no_provider` proves this result for every object inventory and
  privilege setting. Loading a provider changes the premises. The
  [provider replay](../scripts/check_security_label_pairs_cli.py) checks
  separate cases with a loaded dummy provider.

## Extension membership

The membership rule assumes that `plpgsql` owns its initial language and
three support routines. The projected type or routine starts outside
any extension with no ACL or initial privileges. Adding `integer`
inserts one direct `pg_depend` edge to extension 13662 for type 23.
Adding `integer[]` separately selects type 1007. Neither operation
automatically adds a second direct edge for the companion type.
Dropping a known nonmember fails with `55000`. Other installations and
unresolved signatures can still require supplied catalog data.

## Native checks

The [comparison](../scripts/check_stock_addresses_cli.py) covers 164
previously deferred generated scripts in both source and canonical SQL
at both assurance levels. Seven type comments succeed. Of these, four
delete an absent array comment. The other 157 scripts fail on object,
role or provider checks. The test also changes the extension name in
60 separate commands, checks the complete extension dependency rows and
initial privileges after each command, and runs 18 additional controls.
These checks include successful comments on types and a cast, namespace
and recipient failures, and explicit provider names. Every native edit
runs inside a rolled-back transaction.
