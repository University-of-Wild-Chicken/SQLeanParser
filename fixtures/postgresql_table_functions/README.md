# PostgreSQL test module functions

The four C and SQL files are unmodified source files from PostgreSQL 16.15
at commit `f0595c3d839debdb140903621c1b44a4f4d86256`.
The [PostgreSQL license](../postgresql_grammar/source/COPYRIGHT) applies.
The module directories contain the original implementations and declarations
for [test_regex](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/modules/test_regex)
and [test_predtest](https://github.com/postgres/postgres/tree/f0595c3d839debdb140903621c1b44a4f4d86256/src/test/modules/test_predtest).

The [native replay](../../scripts/check_postgresql_module_functions.py) verifies
the four input hashes, compiles both modules with the matching server headers
and installs their declarations in an isolated backend. It replaces the
extension loader's `MODULE_PATHNAME` placeholder with the temporary library path.
The Lean side receives only function names, input types and result descriptors.
The gate checks each original query and canonical spelling against temporary
view metadata and the native function OID. It never reads the views. The
results therefore cover query binding and output types. They make no claim
about regex behavior or predicate evaluation.

For 155 additional queries, the replay creates the upstream PL/pgSQL function
`check_estimated_rows(text)` from `src/test/regress/sql/stats_ext.sql`.
It verifies the creation certificate against the stored `pg_proc` row, then
uses the certified output names and types as the table function descriptor.
PostgreSQL analyzes these callers without running the embedded `EXPLAIN ANALYZE`.
