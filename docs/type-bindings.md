# Type bindings for PostgreSQL 16 SELECTs

```sql
SELECT '123456'::domainvarchar, 'purple'::rainbow::rgb;
```

With the [reference declarations](../scripts/check_type_bindings_cli.py),
PostgreSQL accepts this projection at parse time. A view retains the two
domain types. A client using Describe sees `varchar` with modifier 9 and
`rainbow` with modifier −1. The `rgb` constraint excludes purple when
the expression runs. In contrast, `'mauve'::rainbow` fails with `22P02`
during analysis because the enum input routine has to read the literal.

## Contract

The [Lean checker](../SQLean/SelectContract/TypeBindings.lean) handles
source-free SELECT lists still deferred with `type_catalog_missing`
or `cast_type`. It accepts only `{"tables":[]}` with an optional empty
`rawModeVariables` array. The profile is `sqlean-pg16-type-bindings-v0.1`.
An empty table inventory supplies no facts about other objects. Each
decision requires the recorded bindings and external conditions.

* `requires` identifies the relevant domains and their bases, ordered
  composite fields, inheritance, enum labels, ranges, extension versions,
  roles, shell types or routine signatures. The path is `pg_catalog, public`
  with stock overloads. Enum labels must be committed. ISN input uses
  strict checksums.
* `descriptor` separates each logical `type` from the wire `pgType`,
  `typmod` and `collation`. The checker retains explicit aliases and
  distinguishes the default labels of literals, rows, arrays and calls.
  For example, `obj_description` returns text with the `C` collation
  inherited from its `name` argument. A nullable result permits null.
  Domain constraints, evaluation of casts on typed expressions, privileges
  and routine bodies remain outside the analysis.
* `sqlstate` reports the first modeled analysis failure. Rejected
  projections have an empty descriptor. Unmodeled expressions, unbound
  names and inputs outside the supported grammars defer.

The input rules include two-field text records with escaped delimiters,
strict publication numbers, enum literals, bounded range endpoints and
a restricted XML CONTENT grammar with a document type declaration and
empty elements. The operation rules cover selected coercions, array and
range operators, catalog lookups and routine signatures. A domain and
its base may share a wire representation while participating differently
in overload resolution.

`Certificate.precise` characterizes the modeled decision in environments
matching the required declarations. `Certificate.witness` constructs that
derivation in the reference environment. `Certificate.shadowed` excludes
the derivation when a binding changes. `Certificate.projected` shows that
a successful projection has no modeled input failure and returns the
prepared list. These theorems apply to the Lean model. The following
comparison checks the model against specific PostgreSQL inputs.

## Native replay

The [gate](../scripts/check_type_bindings_cli.py) checks 108 formerly
unsupported source and canonical SQL pairs on a private PostgreSQL
16.15 instance. They include 79 of 81 remaining named-type projections
and 29 of 60 remaining cast expressions from the two historical cohorts.
In a fresh database, three of these queries parse successfully. The
other 105 report 96 undefined objects, three undefined routines, three
malformed inputs and three XML errors. Under the reference declarations,
93 projections are valid and 15 are invalid. The errors comprise 11
malformed inputs (`22P02`), three XML document errors (`2200N`) and one
shell type (`42704`).

Both spellings undergo Parse in a fresh catalog and again after the
fixture installs the referenced objects. The gate compares each required
declaration with the live catalogs. Describe checks names, base types
and modifiers. Temporary views expose the logical types and
collations for the storable projections. Boolean, ACL item and void
outputs use Describe alone because the fixtures include non-storable
role constants and a void result. The fixture supplies inert SQL
signatures for optional language functions. No corpus query is executed.
The gate also checks both CLI assurance tiers, empty-variable behavior,
18 controls, richer schemas and a shadowing enum with different labels.

```sh
python3 scripts/check_type_bindings_cli.py --local-bin "$PG_BIN" --report-json type-bindings.json
```
