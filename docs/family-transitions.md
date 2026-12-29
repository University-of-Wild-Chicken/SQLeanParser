# Conditional operator class and family transitions

The compact PostgreSQL 16.15 profile decides statements against an explicit
prerequisite catalog. Supply `{"tables":[]}` with optional empty
`rawModeVariables`. A supplied `operatorFamilyDefinitionState`,
`conversionState`, `operatorFamilyState` or `operatorFamilyAccess` keeps its
existing meaning. Other inputs cannot activate this fallback.

The public parser retains the declaration-level `staticContract`, including
lookup order and obligations. A structural contradiction still takes
precedence. When those checks leave a catalog question open, the new
`familyTransition` reports the method, two catalog projections, referenced
types and callable identities, and an optional SQLSTATE. The top-level
decision is conditional on the reported `externalConditions`. Replaying
consecutive statements requires the corresponding supplied catalog.
Each compact statement starts independently.

## Prerequisites

The session uses database `postgres`, superuser `sqlean_test` and search path
`pg_catalog, public` with no temporary objects, additional dependencies,
extensions or event triggers affecting resolution. The fixture adds
`alter1`, `alt_nsp6` and the index method `gist2` with the stock GiST handler.
The [Lean projection](../SQLean/OpFamilyContract/Transitions.lean) covers
eight access methods, 17 types, 23 functions, 107 binary operator signatures
and 27 initial default-class entries. These are signature counts, separate
from the statement counts below.

[The native fixture](../scripts/check_family_transitions_cli.py) defines
`public.myint`, `public.ctype` and `alter1.ctype` as enums and
`public.int8alias1` and `public.int8alias2` as distinct base types with the
representation and I/O of `int8`. It installs 14 named support functions
and 12 binary operators. The replay compares the identities, operand and
result types, and catalog dependencies. It never builds an index or assumes
the fixture's implementations define a correct comparison or hash function.
Stock OIDs are preserved. The fixture assigns logical identities beginning
at 20000 in access-method, type, procedure and operator order. New array
identities start at 20100.

| Operation | Assumption in the compact profile |
| --- | --- |
| Create family | A new user family in an existing namespace. |
| Create class | A new user class with an implicit new family or an explicitly named, precreated user family. |
| Add members | An empty user family. Stock btree `integer_ops` also permits successful insertions of new objects into slots involving a new type. |
| Remove members or drop family | A btree family with five `(int4,int2)` search operators, strategy 1 for `(int4,int4)`, and support slots 1, 2 and 5. A GiST family has an ordering operator using `float_ops`. Other user families are empty. |
| Drop class | An existing user class over `int4` with a bound strategy 1 operator for btree or hash, or an explicit storage declaration for other methods. |

Only existing namespaces and index methods receive prerequisite objects.
An unknown method or missing destination can therefore refute the command
before any such object is read. Guarded drops in missing namespaces can
succeed without mutation. Unknown signatures outside the projection and
potential collisions with unprojected stock entries defer to the existing
catalog obligations.

## Evidence and replay

`prepare` constructs prerequisite classes, families and members through the
same typed operations as the requested command. A Lean `Receipt` records
the compact input, preparation equality and well-formed initial state.
On success `Receipt.certificate` supplies an
`OperatorFamilyDefinitionContract.Certificate` with an exact successor
and its invariant. On SQLSTATE failure `Receipt.excludes` rules out such a
certificate under the same catalog, and the receipt retains the original
state. Stock additions additionally require fresh objects and disjoint
member slots. The proofs concern this projected contract. Equivalence to
server behavior is tested on a bounded corpus.

| Previously unsupported upstream inputs | Valid | Invalid |
| --- | ---: | ---: |
| Create family | 19 | 0 |
| Create class | 17 | 0 |
| Add members | 17 | 17 |
| Remove members | 5 | 1 |
| Drop family | 19 | 2 |
| Drop class | 8 | 2 |
| **Total** | **85** | **22** |

Of 85 successes, 83 change the projection and two are guarded no-ops. The
22 errors comprise 15 invalid definitions (`42P17`), five missing methods
(`42704`), one missing function signature (`42883`) and one malformed
member type list (`42601`). Another 43 generated grammar witnesses test
lookup ordering. They are counted separately.

Run `python3 scripts/check_family_transitions_cli.py --local-bin "$PG_BIN"`
with a built parser, psycopg and the PostgreSQL 16.15 binaries. The gate pins
the inputs, canonical forms, typed ASTs, historical prerequisite reports
and native observations. It checks both assurance tiers and both spellings
against a private rollback-only server, including class bindings, sort
families, protected members, dependency edges and default entries. Use
`--binary PATH --baseline` for the previous parser and `--report-json PATH`
to save either report.
