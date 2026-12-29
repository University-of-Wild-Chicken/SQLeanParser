# PL/pgSQL registration and local declaration lookup

A caller can supply `"tables":[]` and a `tableNamespace` inventory with the
effective search path, creation schema, CREATE privileges and all relation
and type names in the listed schemas. The inventory does not identify
routine overloads or describe table columns. The checker keeps registration
and compilation separate.

## Permission to create a routine

For an ordinary destination schema listed in the inventory, a missing
CREATE privilege rules out both CREATE and CREATE OR REPLACE. This also
applies to the owner of an existing function. An explicit schema may be
off the search path. The checker leaves an unlisted destination or a
`pg_temp` alias open.

[Denied.excludes and Denied.noRegistration](../SQLean/PLpgSQL/DeclarationLookup.lean)
rule out built-in creation access and a complete registration certificate
for every catalog with the same destination and CREATE rights. This proof
does not require resolving the input and output types. The creation report
contains `postgresql.42501` and `signatureRefusal` with the schema and
permission. In a typed script the separate body judgment is under
`bodyAssurance`. A direct assurance call puts the registration judgment
under `creationAssurance`.

## Missing declarations

If the compiler reaches a block under stock PL/pgSQL with `pg_catalog`
first, the checker can identify the first unresolved declaration. It steps
past uninitialized scalar locals of supported built-in types and RECORD
declarations. It stops if an earlier declaration needs more facts.

| Declaration | Required absence | SQLSTATE |
| --- | --- | --- |
| `v item` or `v item[]` | The base type in every searched schema | 42704 |
| `v item%ROWTYPE` | The relation | 42P01 |
| `v item.id%TYPE` | The relation for the column | 42601 |
| `v item%TYPE` | Both a lexical variable and a visible type | 42601 |

When a %TYPE anchor fails to bind, PostgreSQL falls back to parsing the
type name and rejects the percent token. For example, if the only
`item` is a domain, `item%TYPE` can bind that type while `item%ROWTYPE`
still fails. A present name alone does not establish a column binding.

[Refusal.excludes](../SQLean/PLpgSQL/DeclarationLookup.lean) excludes the
selected lookup in every compatible type and relation catalog. The
`declarationLookup` report records the variable, one-based declaration
position, lookup and SQLSTATE. For a DO block, `inlineCompilation` also
records the failure. A named routine can have an invalid body and a
conditional registration because an earlier name conflict may prevent
compilation. The same stock search path also activates the existing
`compileBinding` proof for a cursor FOR loop over an unbound refcursor.

## Native replay

The [PostgreSQL 16.15 comparison](../scripts/check_plpgsql_declaration_lookup_cli.py)
uses all 505 named declarations in the direct PL/pgSQL replay under a
role with USAGE and no CREATE on the ordinary destinations. PostgreSQL
denies 504 registrations. The earlier checker already denied 38 and
deferred the other 466. The remaining declaration targets `pg_temp`,
which PostgreSQL accepts and the partial checker leaves open.

A separate replay under the default creator checks 14 upstream bodies
previously deferred with this inventory. Eleven lack named types, one
lacks a %ROWTYPE relation, one lacks a %TYPE anchor and one uses an
unbound cursor. Both comparisons check source and rendered SQL and both
assurance levels. Controls vary declaration order, visibility, replacement
ownership and the presence of competing bindings.
