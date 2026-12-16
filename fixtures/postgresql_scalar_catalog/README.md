# Fixed scalar signatures from PostgreSQL 16.15

These three unmodified PostgreSQL sources come from commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. The generator checks each file's
SHA-256 before reading the bootstrap records. PostgreSQL's copyright and
license accompany the grammar snapshot. [PostgreSQL license](../postgresql_grammar/source/COPYRIGHT)

- [pg_proc.dat](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/include/catalog/pg_proc.dat) supplies the procedure OIDs, names, argument and result types.
- [pg_proc.h](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/include/catalog/pg_proc.h) supplies bootstrap defaults for omitted fields.
- [system_functions.sql](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/catalog/system_functions.sql) installs SQL bodies and default arguments during initialization.

The scalar table contains 893 fixed signatures across 760 names. The generator
retains the previous 145 names and checks the full filtered catalog for further
internal and SQL functions with stable or immutable volatility and concrete
argument and result types. A separate table describes 55 signatures across
49 names for calls in `FROM`, including set results and named output fields.
Known operands require exact type identities in the closed `pg_catalog`
environment. An unknown string literal or bare NULL can bind to a TEXT input
when the known positions exactly match and the remaining positions all accept
TEXT. PostgreSQL's candidate selection prefers the string category at unknown
positions and TEXT is its preferred type. The native gate checks every nonempty
combination of unknown TEXT positions for the selected signatures and observes
the chosen pg_proc OID. Other implicit casts and overloaded calls can still
return `unsupported`. [PostgreSQL function resolution](https://www.postgresql.org/docs/16/typeconv-func.html)
Existing contextual built-in families use their own rules. Any variadic or
defaulted competitor excludes the
entire name from the generated table. Procedures, aggregates, windows,
polymorphic signatures and unsupported types are filtered out. Set results and
OUT fields are excluded from the scalar table. The `stockTableFunction_sound`
theorem connects a selected FROM descriptor to the generated catalog.

The SELECT certificate derives the output base type without typmods, applies
the operand collation rules and reports conservative nullability. Strict
functions can still produce NULL from non-NULL inputs, as `regexp_substr` does
for a failed match. Argument identity and membership in the pinned table follow
from `resolveExactBuiltin_sound`. The companion `resolveSoleTextBuiltin_sound`
theorem supplies a positional argument derivation for unique candidates.
`resolvePreferredTextBuiltin_sound` establishes exact known and preferred unknown
positions for the selected catalog row.
Evaluation errors, environment-dependent
values and user-defined function resolution lie outside this contract.

Run `python3 scripts/generate_postgresql_scalar_catalog.py --check` to verify the
checked-in Lean table. Run `python3 scripts/check_exact_builtins_cli.py --local-bin
/path/to/postgresql/16/bin` to compare signatures against the initialized server.
For source and rendered SQL the gate inspects the chosen function OID in the
server's stored query tree and compares its output descriptor, including typmod
and collation, to the CLI certificate. It also observes values and SQLSTATEs for
calls near the type-resolution boundaries and checks River’s original
`PGGetProductAndVersion` SQL, output descriptor and row on stock PostgreSQL 16.
