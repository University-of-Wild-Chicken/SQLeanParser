# PostgreSQL catalog-backed casts and bit strings

The PostgreSQL parser retains a named scalar type as `Advanced.TypeName.named schema name`, including separately decoded quoted names. Array suffixes use the existing recursive array type. A source can parse and round-trip even when the type catalog needed for static validation is unavailable.

## Enum and regclass casts

Use `--assurance contract --schema schema.json` for a source-free SELECT of named casts. Its profile is `sqlean-pg16-catalog-cast-v0.1`. For example, `SELECT 'queued'::work.task_state AS state` uses this snapshot.

```json
{
  "tables": [],
  "typeCatalog": {
    "searchPath": ["pg_catalog", "work"],
    "enums": [{"schema":"work", "name":"task_state", "labels":["queued","running"]}],
    "relations": [{"schema":"work", "name":"task_id_seq"}],
    "otherTypes": []
  }
}
```

Supply the effective lookup path, including `pg_catalog` in its actual position. The snapshot must include every type or relation that can shadow a referenced name. List unmodeled type identities in `otherTypes`, including domains, composites and implicitly created array type names where they affect resolution. A lookup that encounters such an identity first returns `unsupported`. The contract checks uniqueness, identifier length and enum labels. An empty enum and an empty label are both legal in PostgreSQL. Enum labels are case-sensitive.

Each `NominalContract.Certificate` contains a parameter-environment proof and an `ItemsValid` derivation for the exact projection and its output columns. The rules bind a cast to the resolved schema/name identity, validate literal enum labels or registered relation names, and carry the cast input's nullability. Scalar and array parameters can use the same nominal type or the corresponding text input type. Dynamic input conversion may fail during execution. An explicit array constructor checks each scalar element. Array **type identity** follows PostgreSQL's element type independently of declared dimension count. Nested raw constructors, the full array-text input syntax, and mixed projections require further rules.

For a `regclass` literal the relation-name fragment covers ordinary lowercase unquoted names and a single optional schema qualifier. With a supplied `typeCatalog`, an unresolved name, quoted input spelling or numeric OID remains `unsupported`. A standalone table list can [rule out a missing literal input](select-dependencies.md) under complete relation coverage and stock type identity. A syntactically malformed unquoted name containing separated chunks returns `invalid`. A template comment *inside a string literal* remains part of the value. PostgreSQL rejects River's unchanged `'/* TEMPLATE: schema */river_job_id_seq'::regclass` with SQLSTATE 42602. A text parameter cast to `regclass` can prepare successfully and later fail lookup. PostgreSQL privileges, changes to the catalogs and runtime conversions are external conditions.

## BIT and BIT VARYING

The existing SELECT profile handles `BIT[(n)]`, `BIT VARYING[(n)]` and `VARBIT[(n)]` as concrete, noncollatable types. Widths range from 1 through 83,886,080. Bare `BIT` as a cast has width one. A direct explicit conversion from integer or bigint to fixed-width BIT preserves SQL nullability. PostgreSQL supplies no corresponding integer-to-VARBIT, smallint-to-BIT, or numeric-to-BIT cast. Bit-width coercion can pad or truncate a value on execution. Casts from raw strings check binary or hexadecimal input notation. Scalar bit strings can also convert to one another. The suite uses River's unchanged `nullif(unique_states::integer, 0)::bit(8)` expression to exercise nullable results.

The native gate in `scripts/check_catalog_casts_cli.py` compares original and canonical SQL, PREPARE outcomes, runtime conversions and result attributes in `pg_catalog`. Its checks include enum identity across schemas, a domain shadowing a later enum, a user enum shadowing `pg_catalog.regclass`, numeric OID input, bit typmods, and missing/duplicate metadata.

## CREATE TYPE and ALTER TYPE for enums

The `sqlean-pg16-enum-ddl-v0.1` contract covers `CREATE TYPE ... AS ENUM (...)`, `ALTER TYPE ... ADD VALUE [IF NOT EXISTS]` with optional `BEFORE` or `AFTER`, and `ALTER TYPE ... RENAME VALUE`. Its `EnumContract.Transition` judgment relates the original snapshot, typed command and successor snapshot. With a concrete type catalog the CLI returns `outputCatalog` as reusable schema JSON, including unrelated table, collation and application metadata. With only `{"tables":[]}`, the [conditional enum contract](enum-prerequisites.md) describes the label edit and its prerequisites.

For creation, add `"closedNamespaces": ["work"]` to the example snapshot. This asserts completeness of the `pg_type` names relevant to creation in that schema, including namespace objects that block a prospective type or its generated array. Unqualified creation also needs `"creationSchema": "work"`, the session's effective namespace for creating new objects. The creation rule checks both names and registers the generated array under `otherTypes`. Collisions that could relocate an existing array, and base names that would require truncation to form a generated array name, yield `unsupported`.

The contract preserves label order, including the position of a renamed value. It permits empty labels and an empty enum, rejects duplicate labels, and enforces the PostgreSQL limit of 63 UTF-8 bytes per value. If an existing label is added with `IF NOT EXISTS`, PostgreSQL leaves the enum unchanged even when the requested neighbor is absent. The successor describes committed catalog state. PostgreSQL can prohibit use of a newly added value inside the creating transaction. Ownership, schema CREATE privileges, concurrent DDL, locks and successful commit are external conditions.
