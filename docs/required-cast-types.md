# Required cast types in SELECT

For `SELECT 'a'::citext = 'A'::citext`, the table list cannot tell us
whether the citext extension is installed. An empty table list leaves
the cast open. This example supplies a complete type lookup path.

```json
{
  "tables": [],
  "typeCatalog": {
    "searchPath": ["pg_catalog", "public"],
    "closedNamespaces": ["pg_catalog", "public"],
    "enums": [],
    "relations": [],
    "otherTypes": []
  }
}
```

With these inputs, `--assurance contract` reports `invalid` with
`select.missing_cast_type`. The `staticContract` identifies `citext` and
lists the two namespaces examined. The equivalent executable result is
`rejected`. This rule cannot determine the first server error. For example,
an earlier operand might already have failed.

## What the inventory promises

The caller supplies the effective type search path, including any
temporary schema, and the namespaces for which the inventory is complete.
List the non-stock types in those namespaces under `enums`, `relations`
or `otherTypes`. The checker also preserves all table row names and
all [system type names](../SQLean/InitialCatalog/Types.lean) as possible
matches. It conservatively allows a stock or table name in any namespace.
An explicit schema restricts the search to that namespace. A possible
match prevents this rejection and leaves coercion to other rules.

For example, listing `{"schema":"public","name":"citext"}` in
`otherTypes` removes the absence proof. Determining which operators the
extension defines needs additional information. A registered enum with
complete labels can instead use the positive [nominal projection
contract](../SQLean/NominalContract/Spec.lean).

## Proof and scope

The [specification](../SQLean/NominalContract/RequiredTypes.lean)
models an arbitrary set of type identities. The `necessary` theorem
derives a membership obligation from a path of required expressions
to a named cast. The `excludes` theorem rules out analysis for every
inventory covered by the supplied names. The `noCertificate` theorem
also rules out a certificate of the existing nominal projection
judgment. It applies regardless of parameter bindings or output columns.

The [search](../SQLean/NominalContract/CastLookup.lean) follows targets,
filters, both sides of operators, function arguments, subqueries and
WITH definitions, among other positions. CTE names never register row
types in `pg_type`. An explicit array cast requires its element type.
A name subject to identifier clipping, an automatic array name or a
`pg_temp` alias cannot supply a witness. Running out of search depth
or finding no witness leaves the original judgment unchanged.

The [native gate](../scripts/check_required_types_cli.py) compares
1,444 fixed upstream inputs with their renderings. PostgreSQL 16.15
reports `42704` on both spellings of all 1,382 new rejections. The 62
other inputs retain their prior reports. A separate control installs
a matching enum and checks both scalar and array casts. The [profile
audit](../scripts/audit_select_inputs.py) compares the same inputs
against both binaries and rechecks changed cases with just a table list.
