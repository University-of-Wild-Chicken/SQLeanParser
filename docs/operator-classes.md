# PostgreSQL 16 operator classes and families

The `sqlean-pg16-operator-classes-v0.1` contract covers CREATE and DROP OPERATOR CLASS and CREATE, ALTER and DROP OPERATOR FAMILY for the stock btree and hash access methods. Supply `operatorFamilyState` with the schema input. A successful check returns `outputOperatorFamilyState` and a Lean derivation of the transition between the two states.

A class name is scoped by its schema and access method. The checker resolves an explicit family along the effective search path. Omitting FAMILY selects or creates the same-name family in the class's own schema. Default-class uniqueness spans schemas and is indexed by access method and input type. Creation and family alteration require superuser authority. Drop checks effective ownership of the class, family or namespace.

The supported integer class definitions bind the PostgreSQL 16 smallint, integer and bigint strategies to their actual operator OIDs. Hash classes require equality and a standard hash function. Btree classes require all five ordered strategies and a comparator. All 69 stock integer comparison, equality and standard/extended hash identities are pinned in the independent catalog. The checker validates their signatures, strategy numbers, result types and associated types. STORAGE, ordering operators, other access methods and arbitrary support routines require further rules.

Same-type search operators and mandatory support functions acquire an internal dependency on the uniquely matching class, when present at installation time. Cross-type members and optional support functions attach to the family. DROP CLASS removes its internally dependent entries. DROP FAMILY also removes its auto-dependent classes and loose entries. RESTRICT checks external dependents, including indexes. CASCADE with unmodeled dependents and protected objects returns unsupported.

The profile assumes complete inventories for the indicated names in the relevant namespaces, the effective search path and privileges, stock method handlers, and complete dependency information. The native comparison reads these facts from catalogs before and after each statement. It checks qualified references, overloads across operand types, implicit family creation, index dependencies, guarded drops, default conflicts and the survival of loose members. The fixtures run in two disposable PostgreSQL clusters, once with original SQL and once with the renderer's spelling.

See [PostgreSQL 16 operator class creation](https://www.postgresql.org/docs/16/sql-createopclass.html) and [operator family alteration](https://www.postgresql.org/docs/16/sql-alteropfamily.html).

## Operator family namespace and method lookup

The `sqlean-pg16-operator-family-definitions-v0.1` contract accepts a smaller
`operatorFamilyAccess` inventory when the command can be decided before
binding an operator, function, class or family. For example, these names
describe an index method, a table method and one absent method.

```json
{
  "tables": [],
  "operatorFamilyAccess": {
    "namespaces": {
      "database": "postgres",
      "schemas": ["pg_catalog", "pg_toast", "information_schema", "public"],
      "createSchemas": ["public"],
      "creationSchema": "public",
      "closedNames": ["f"]
    },
    "closedMethods": ["btree", "heap", "missing"],
    "indexMethods": ["btree"],
    "tableMethods": ["heap"]
  }
}
```

Supply the complete namespace list and effective creation privileges.
`closedNames` lists target names covered by namespace lookup. Each name
in `closedMethods` must account for every matching `pg_am` entry. An
unlisted method stays unresolved. The caller is responsible for refreshing
these facts when the current role, search path or database changes.

For `CREATE OPERATOR FAMILY absent.f USING missing`, PostgreSQL checks the
creation namespace first and reports `3F000`. With
`DROP OPERATOR FAMILY IF EXISTS absent.f USING missing`, the missing method
gives `42704`. A table method such as `heap` gives `55000`. With the
index method `btree`, that guarded drop skips the absent namespace and
preserves the supplied catalog.

The [Lean judgment](../SQLean/OperatorFamilyDefinitionContract/Spec.lean)
quantifies over every full catalog with the same namespace projection and
the same method kind or absence. `Access.Forced.excludes` rules out a
successful certificate after a lookup error. `Access.Forced.unchanged`
proves that a certified skip preserves the entire underlying family state.

A lookup that reaches object binding requires the full
`operatorFamilyDefinitionState` and `conversionState` inventories. Existing
full and legacy catalog checks retain precedence. The compact profile
excludes temporary namespace aliases, extension scripts, event triggers
and concurrent changes.

## Explicit table-only contexts

With only `{"tables":[]}`, the parser reports the destination or object
lookup order, requested index method, guard, member count and registration
fields in `staticContract`. Successful definitions must resolve an index
method even for a guarded drop. A missing method inventory does not prove
that a method is absent.

The [member rules](../SQLean/OperatorFamilyDefinitionContract/Spec.lean)
rule out `ALTER OPERATOR FAMILY ... ADD STORAGE`, repeated class storage
types and operators added without operand types. The exclusion proofs cover
both the general definition and translated stock integer certificates.
These rules reject 19 of the 62 generated pairs and 2 of the 31 controls
in the explicit table-only context. All 19 exhibit multiple first SQLSTATEs
across the registered snapshots. The remaining 43 generated pairs and
29 controls retain their registration requirements.

## PostgreSQL 16.15 comparisons

The [pair replay](../scripts/check_operator_family_pairs_cli.py) covers
both spellings and both assurance levels for 62 generated commands plus
31 controls. Each full snapshot is compared with the first native SQLSTATE
or the reread `pg_opclass`, `pg_opfamily`, `pg_amop`, `pg_amproc` and
dependency rows in the registered projection. Each compact snapshot
reuses only the namespace and method evidence. The table counts generated
commands alone.

| Snapshot for the requested method | Full valid | Full invalid | Compact valid | Compact invalid | Compact unsupported |
| --- | ---: | ---: | ---: | ---: | ---: |
| Absent method | 0 | 62 | 0 | 62 | 0 |
| Table handler | 0 | 62 | 0 | 62 | 0 |
| Index handler, no family | 12 | 50 | 2 | 6 | 54 |
| Index handler with a family | 15 | 47 | 2 | 6 | 54 |
| Index handler with a class and family | 14 | 48 | 2 | 6 | 54 |

Additional checks use a role lacking schema creation privileges, test
incomplete and conflicting inventories, and pass a family and class through
creation and removal in statement order.
