# Domains, composite attributes and base-type storage

The `sqlean-pg16-type-definitions-v0.1` profile accepts the independent
`typeDefinitionState` snapshot in the schema document and returns its
successor as `outputTypeDefinitionState`. The [minimal fixture](../fixtures/statement_families/type-definition-state.json)
supports the following sequence.

```sql
CREATE DOMAIN app.positive AS integer DEFAULT 5 CONSTRAINT above_zero CHECK (VALUE > 0);
ALTER DOMAIN app.positive ADD CONSTRAINT cap CHECK (VALUE <= 255) NOT VALID;
ALTER DOMAIN app.positive VALIDATE CONSTRAINT cap;
ALTER TYPE app.pair ADD ATTRIBUTE amount bigint;
```

The first three statements check the domain definition, record an unvalidated
constraint, and then certify validation against all supplied affected values.
The fourth adds a concrete 64-bit attribute to the existing composite type.

## Domains

Creation supports smallint, integer and bigint bases. The checker requires
schema creation and base-type USAGE privileges and checks both the domain name
and its implicitly generated array type. It records the base type, owner,
nullability, normalized typed constant default, named checks and their validation
flags. Defaults accept bounded decimal integers, canonical quoted integers and
NULL. Changing a default changes future inserts while preserving current
values. The rules for default coercion do not require the default to pass a
domain's checks during creation.

Recorded checks compare VALUE with a signed integer or test VALUE IS [NOT]
NULL. A comparison on NULL yields SQL unknown and passes a CHECK. Adding a
validated constraint and validating an existing one inspect the registered
stored values. Adding NOT NULL checks for existing NULLs. NOT VALID preserves
existing values and requires the constraint for subsequent assignments. A
snapshot may explicitly indicate incomplete row coverage with `values: null`.
Operations requiring the omitted scan then return `unsupported`. Rows from
composite or array containment, nested domains or unmodeled dependencies
require additional metadata. Named checks can be removed with optional IF
EXISTS and drop behavior when their dependencies are clear.

## Composite and base types

`CREATE TYPE ... AS (...)` creates a standalone composite and its array
type. An explicit empty table list gives a [conditional creation
effect](composite-creation.md) for stock layouts. An explicit inventory
can establish the concrete transition. The attribute checker covers
Boolean and integer types, text and varchar, numeric typmods, selected
floating-point, timestamp, JSON, geometric, network, monetary and text
search types, and one-dimensional arrays of supported unmodified
scalars. It records default collation identity and checks usage of both
the array and its element.
Isolated composites admit single ADD, DROP and ALTER ATTRIBUTE commands,
including explicit RESTRICT or CASCADE. A dropped attribute retains a
physical slot. The 1,600-attribute capacity check counts those slots. Names
such as `ctid` are usable in a standalone composite even though an ordinary
table has an implicit system column by that name. Typed table dependents and
columns containing the composite require further dependency rules.

Attribute changes resolve a relation along the effective search path.
Domain and base-type changes resolve a type. A domain and a standalone
composite in different schemas can therefore be selected by different
commands using the same unqualified spelling. The catalog separately tracks
other relations and types, including indexes that hide a composite relation.

`ALTER TYPE ... SET (STORAGE = ...)` checks the base type's owner, its
physical length, current storage strategy, and dependent-domain coverage.
Only variable-length types can use non-plain storage. Moving from plain to
a non-plain strategy requires superuser rights. PostgreSQL rejects moving
from a non-plain strategy back to plain. The present transition requires no
derived domains that would also need new storage metadata. Existing table
attribute storage choices are preserved.

The model describes static definitions and the observable value of a simple
default. Catalog OIDs, expression-tree serialization, physical attribute
alignment, extension-script hooks, storage allocation, concurrent DDL, and
commit are external. Effective search path, type namespace, schema
privileges, type ownership, stored values and dependency facts must be from
the same catalog snapshot. The profile assumes PostgreSQL built-in types and
operators are visible in pg_catalog first.

[Lean rules](../SQLean/TypeDefinitionContract/Spec.lean) ·
[PostgreSQL 16 differential replay](../scripts/check_type_definitions_cli.py) ·
[PostgreSQL CREATE DOMAIN](https://www.postgresql.org/docs/16/sql-createdomain.html) ·
[PostgreSQL ALTER DOMAIN](https://www.postgresql.org/docs/16/sql-alterdomain.html) ·
[PostgreSQL ALTER TYPE](https://www.postgresql.org/docs/16/sql-altertype.html)

## Shell and base type catalogs

The `sqlean-pg16-base-types-v0.1` profile checks `CREATE TYPE name`, completion of that shell with a base-type definition, and `ALTER TYPE name SET (...)`. Supply `baseTypeState` in the schema document. A single `STORAGE` change uses this profile when supplied and continues to accept the earlier `typeDefinitionState` representation. The output includes the successor `pg_type` projection and the normal and internal namespace, procedure and type dependencies of changed rows.

Shell creation requires a superuser and a free name. Completing a shell preserves its OID, checks the actual input/output function OIDs and signatures, validates the representation for a 64-bit Datum, and creates the companion array. The checker reads one- and three-argument input/receive overloads along the effective search path. It checks physical options, handles `LIKE`, and derives the array’s layout and support functions separately from those of its element type. The snapshot supplies fresh transaction-local OIDs and complete name inventories, including generated array names. An occupied companion name may require a numeric suffix.

Changes to support functions require a superuser. An owner can switch among existing non-plain storage strategies. `ALTER TYPE` propagates storage, send, and analyze settings through dependent domains, and typmod functions to the companion array. The catalog input identifies the complete set of descendants. Scope includes explicitly registered ordinary namespaces and function signatures. Relocating an existing implicit array to free the requested base name, truncated companion names, temporary namespaces, custom extension hooks, and type arguments that require resolving `%TYPE` or typmods need additional evidence. The certificates concern DDL. Executing user-supplied I/O routines, allocating real OIDs, concurrent catalog changes, and shared dependencies on ACLs or owners are external.

[Base type specification](../SQLean/BaseTypeContract/Spec.lean) · [Native catalog comparisons](../scripts/check_base_types_cli.py) · [PostgreSQL 16.15 type commands](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/typecmds.c)

## PostgreSQL domain definitions

The public parser also represents qualified domain names, array bounds, SETOF,
collations, column-style constraints and table-style ALTER DOMAIN constraints.
Supplying `domainState` selects `sqlean-pg16-domain-definitions-v0.1` for both
the original integer-domain AST and the extended AST. A successful transition
returns `outputDomainState` with the base and implicit array identities,
declared dimensions, type modifier, collation, default expression, nullability,
owner and named CHECK constraints.

The catalog closes names across the search path and records effective role
privileges, visible collations and routine names, the temporary schema, and
stock scalar operators and casts. Integer constraints can scan supplied values,
including NULLs. Other modeled scalar checks can be added to a new domain,
to an empty domain or with NOT VALID. Unmodeled scalar operators, modifiers,
dependency scans and input functions return an unsupported obligation.

The native gate checks all 100 generated examples and 82 unchanged PostgreSQL
regression statements for these two families, along with 30 controls. It runs
original and canonical SQL in rollback scopes, compares domain catalog fields,
and replays Lean proofs ruling out successor states for every rejection.

```bash
python3 scripts/check_domain_definitions_cli.py --local-bin /usr/lib/postgresql/16/bin
```

Domain defaults and CHECK expressions share an ordered transformation rule.
After target lookup, kind and ownership checks, an illegal `DEFAULT` raises
`42601`. A subquery raises `0A000` before its test expression is transformed.
A column reference is forbidden in a default expression, while a CHECK may
refer to `VALUE`. For `AT TIME ZONE`, the zone is processed first. A cast
resolves its target before its argument. Named targets require a closed type
inventory, and array targets need their element's registered array identity.
Unresolved overloads, modifiers and missing inventories stay unsupported.
Rejection evidence records the first failure of the ordered evaluator and
rules out a successful transition from that same catalog.

The production-pair gate covers 383 default-mode inputs and their canonical
forms in a fresh database and three supplied catalogs. It compares an absent
target, an integer domain and a same-named enum. It also verifies 33 precedence
controls. Every native DDL command runs inside a rollback scope on a private
PostgreSQL 16.15 instance. A tables-only snapshot supplies no domain facts.
A shared snapshot applies independently to every statement. To model a
sequence, pass the last successful `outputDomainState` as `domainState` in
the next entry of `statementContexts`. A failed statement produces no
successor. The gate rolls it back to a savepoint before reusing its input.

```bash
python3 scripts/check_domain_production_pairs_cli.py --local-bin /usr/lib/postgresql/16/bin
```
