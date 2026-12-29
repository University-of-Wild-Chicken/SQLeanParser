# Type-name lookup with partial and stock catalogs

The [type-name checker](../SQLean/PostgresGrammar/TypedModes/TypeRequirements.lean) preserves the database, schema, identifier, array flag and SETOF flag when the supplied tables leave lookup unresolved. The caller can supply the effective search path, type inventory and complete schema list to specialize the plan. Lean proves that resolving an extracted plan performs the same lookup as the supplied-catalog rules.

With a supplied tables-only schema, `witness_1(DEFAULT)` fails with `typed_mode.invalid_modifier` and `no-valid-output`. A DEFAULT node cannot become a literal modifier argument. The proof rules out a successful declaration across catalogs. The first error still depends on the catalog. For example, a missing name yields 42704 and an installed enum yields 42601. The [PostgreSQL modifier input path](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/parser/parse_type.c#L347-L419) performs lookup and checks the type before invoking the modifier procedure.

## Empty tables and type visibility

The [standalone checker](../SQLean/PostgresGrammar/TypedModes/StandaloneTypes.lean)
specializes an unresolved name with an explicit PostgreSQL 16.15
snapshot. Lean proves that the resulting lookup satisfies the
supplied-catalog resolution rule. The CLI uses this conditional judgment
for `{"tables":[]}`, optionally with empty `rawModeVariables`. The
`staticContract` retains the original obligations. Read `externalConditions`
before relying on the result. The assumed database is `postgres`, with
`pg_catalog` before `public`, intact stock types, schema USAGE and no
temporary or application objects affecting lookup.

For example, `SETOF xml[]` resolves to the built-in array OID 143 in
that snapshot. Looking up `other.missing_ns.ty` fails on the database
name before the schema name. To leave both names open, supply
`{"tables":[],"rawModeInitialTypes":false}`. With no schema argument
the parser also leaves unknown type identities open. A caller's
`typeCatalog`, ownership inventory or namespace list takes precedence.
Temporary schema aliases still need session facts.

The [raw type replay](../scripts/check_initial_raw_types_cli.py)
checks 462 type fragments. Explicit open lookup produces 103 valid,
ten invalid and 349 deferred results. Under the standalone conditions
or the initial profile, 106 succeed and 356 fail. Three DEFAULT
modifiers keep their catalog-independent refutations in the standalone
profile. The initial profile also identifies which error occurs first.

A separate database named `witness_1` tests 352 names under a
public-first path. Each case installs the requested enum and observes
its scalar and array OIDs before rolling back. Both spellings resolve
for 349 pairs. The three DEFAULT modifier pairs fail.

## System types and array modifiers

The [system type checker](../SQLean/PostgresGrammar/TypedModes/SystemTypes.lean)
resolves raw type references against the PostgreSQL 16.15 system inventory.
For example, the following fragment names the array of the catalog row type
`pg_type`. The bounds describe one array type, regardless of dimension count.

```sql
SETOF pg_catalog.pg_type[2][]
```

With `rawModeInitialTypes` set to false, an explicitly qualified
`pg_catalog` name can identify a stock type. An unqualified name such
as `xml` still needs a search path. Set `rawModeInitialTypes` to true
for the initial database or supply the effective
path and type names through `typeCatalog` or `tableNamespace`. A matching
user object or an incomplete earlier namespace blocks the system lookup.
Three-part references need the current database. The lookup assumes USAGE
and intact system types, array links and modifier procedures.

For a new system lookup the result includes `schema`, `name`, `setOf` and
`typeModifier`. Only fixed bootstrap OIDs below 10000 appear as `typeOid`.
Objects assigned an OID during database initialization retain their exact
qualified names. An array reference follows the element's `typarray`
link. For example, `information_schema._pg_foreign_tables[]` names
`information_schema.__pg_foreign_tables`. Directly requesting an array
of an existing array type, such as `pg_catalog._xml[]`, fails with 42704.

A type modifier on a named array such as `pg_catalog._numeric(10,2)`
uses the element's input procedure. The modifier is 655366, the same as
for `numeric(10,2)[]`. PostgreSQL checks all argument shapes before
converting their values to signed integers in order. An expression in
`pg_catalog._numeric('x',1+2)` therefore produces 42601. With two simple
arguments in `pg_catalog._numeric(2147483648,'x')` the overflow comes first
and produces 22003. The SQL grammar supplies the full field mask for
`INTERVAL(3)`. In the generic form `pg_catalog.interval(3)` PostgreSQL
interprets 3 as the field mask and rejects it with 22023.

The [native comparison](../scripts/check_system_type_names_cli.py) verifies
the 613 names in `pg_catalog` and `information_schema` and every array link.
It compares source and canonical inputs through the PostgreSQL raw type
parser and `typenameTypeIdAndMod`. For each success it resolves the observed
OID back to the exact name. Column eligibility remains a separate check.

## Supplied domains, composites and ranges

A type name in `typeCatalog.otherTypes` normally blocks lookup. For a domain, composite, range or multirange, the optional `rawModeTypeBindings` input can identify the type and its generated array. Each entry records the type's namespace, name, `typtype`, OID and the name and OID reached through `typarray`. The binding attests that the two rows are defined, that the array points back to its element and that neither accepts a type modifier. It applies to the type-name parser with an empty table list.

For example, an existing type named `_x` can cause PostgreSQL to choose `__x` for the array of `x`. In this example the OIDs are illustrative.

```json
{
  "tables": [],
  "typeCatalog": {
    "searchPath": ["public", "pg_catalog"],
    "closedNamespaces": ["public", "pg_catalog"],
    "enums": [],
    "relations": [],
    "otherTypes": [
      {"schema": "public", "name": "x"},
      {"schema": "public", "name": "_x"},
      {"schema": "public", "name": "__x"}
    ]
  },
  "rawModeTypeBindings": [
    {"schema": "public", "name": "x", "kind": "d", "oid": 32768, "arrayName": "__x", "arrayOid": 19832}
  ]
}
```

Both names must occur in the closed namespace's type inventory. For a composite (`c`), the relation must also occur in `relations`. Domains (`d`), ranges (`r`) and multiranges (`m`) have no corresponding relation. An earlier opaque object or an incomplete namespace leaves lookup open. The [Lean search proof](../SQLean/PostgresGrammar/TypedModes/BoundTypes.lean) shows that the selected pair occurs in the supplied catalog and that every earlier namespace is known to lack the name.

Several familiar spellings also use the search path. For instance, with `public` before `pg_catalog` and a domain named `public.text`, the raw fragment `text[]` selects the domain's generated array. An incomplete earlier namespace or a matching opaque object blocks the built-in shortcut. The same rule covers `date`, `name`, `bytea`, `json`, `jsonb`, `uuid` and generic names such as `int4`. PostgreSQL's [type grammar](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/parser/gram.y#L13981-L14056) gives `integer` a direct system type reference even when a user type named `int4` is visible.

With this input, `SETOF x[]` resolves to array OID 19832 with `setOf` true. `__x[]` fails with `42704` because the generated array has no array type of its own. A modifier such as `x(5)` fails with `42601`. These judgments concern raw type-name lookup. Column eligibility and domain constraint evaluation require additional checks.

The [PostgreSQL comparison](../scripts/check_raw_type_bindings_cli.py) installs each of 352 requested domains in isolation. For both spellings it compares the selected OID, modifier and SETOF flag or SQLSTATE against PostgreSQL 16.15. It also checks 18 cases involving search order, array names, table row types, standalone composites and ranges. A further 17 comparisons exercise shadowed scalar names, quoted identifiers, modifiers and arrays. Controls cover the direct system type spelling, 14 partial inventories and six inconsistent inventories.

## Reusing a closed object name

In type-name mode, an empty table list can carry one of `objectOwners`, `renameState` or `catalogObjects`. The [lookup judgment](../SQLean/PostgresGrammar/TypedModes/OwnerTypes.lean) uses the owner inventory's effective search path, database, usable schemas and closed names. It checks the database and explicit schema before the leaf name. An absent name gives `42704` only when its `pg_type` lookup is closed. The ordinary role and object consistency checks apply to the complete registration.

A positive result reports the chosen type OID, schema, name, type modifier and `SETOF` flag. The supported rows include enums, composites, domains, ranges, multiranges, table row types, generated arrays and unmodified built-in base and pseudo-types. The array proof follows the base row's `arrayOid` to a registered array in the same schema. An array name collision can change the spelling PostgreSQL allocates. A missing array row, inaccessible schema, shell type or custom modifier handler can still require more evidence.

The [namespace proof](../SQLean/PostgresGrammar/TypedModes/NamespaceTypes.lean) uses `tableNamespace` alone for missing names. Every type-catalog completion that preserves the effective path and registered names must fail that lookup. A visible domain named `text` before `pg_catalog` prevents choosing the built-in type from the spelling alone. A namespace registration has no type OIDs.

The [PostgreSQL 16.15 comparison](../scripts/check_owner_type_names_cli.py) checks both spellings of all 349 type-name pairs deferred under open lookup. With a closed owner inventory before creating user types, 346 fail with `42704` and three match existing types. Installing the requested enum, composite, domain or table row type in a private transaction gives 349 successes. Both sets of 349 inputs were previously unsupported with these inventories. The controls check 57 further owner lookups, eight namespace refusals and 15 cases of incomplete, shadowed or conflicting information.
