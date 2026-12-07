# Fixed scalar signatures from PostgreSQL 16.15

These three unmodified PostgreSQL sources come from commit
`f0595c3d839debdb140903621c1b44a4f4d86256`. The generator checks each file's
SHA-256 before reading the bootstrap records. PostgreSQL's copyright and
license accompany the grammar snapshot. [PostgreSQL license](../postgresql_grammar/source/COPYRIGHT)

- [pg_proc.dat](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/include/catalog/pg_proc.dat) supplies the procedure OIDs, names, argument and result types.
- [pg_proc.h](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/include/catalog/pg_proc.h) supplies bootstrap defaults for omitted fields.
- [system_functions.sql](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/catalog/system_functions.sql) installs SQL bodies and default arguments during initialization.

The reviewed name set selects 222 ordinary fixed overloads for 145 built-in
names. It covers mathematical, string, byte, hash, date/time, JSON and regular
expression functions, catalog inspection, XML validity, privilege predicates and type input checks.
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
set-returning functions, polymorphic signatures, unsupported types and output
parameters are filtered out.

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
/path/to/postgresql/16/bin` to compare all 222 rows to the initialized server.
For source and rendered SQL the gate inspects the chosen function OID in the
server's stored query tree and compares its output descriptor, including typmod
and collation, to the CLI certificate. It also observes values and SQLSTATEs for
calls near the type-resolution boundaries and checks River’s original
`PGGetProductAndVersion` SQL, output descriptor and row on stock PostgreSQL 16.
