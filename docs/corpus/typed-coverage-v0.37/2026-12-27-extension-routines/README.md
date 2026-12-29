# PostgreSQL 16.15 extension commands

The [occurrence index](extensions.tsv) covers 3,121 commands from 161
packaged installation and upgrade scripts, with 3,053 distinct expanded
SQL strings. Both catalog profiles now decide every occurrence. Each
command gets its own snapshot, so a previous declaration in the same
script cannot satisfy a later dependency.

| Profile | Valid | Invalid | Previously unsupported | Still unsupported |
| --- | ---: | ---: | ---: | ---: |
| Fresh database | 747 | 2,374 | 1,063 | 0 |
| Explicit `{"tables":[]}` | 1,059 | 2,062 | 2,064 | 0 |

The two profiles answer different questions. For example, 117 parallel
property commands retain conditional contracts under which a matching
function exists in `public`. On a clean installation the missing target
causes a lookup error. In all, 312 commands have a valid conditional
result and an invalid fresh-database result. Read `externalConditions`
and any `staticContract` when applying a judgment.

The [previous audit](../2026-12-27-views/extensions.tsv) had 3,127
deferrals across 2,064 distinct file positions. Both spellings retained
the entire static report on the other 3,115 command/profile pairs.
The [diagnostic breakdown](lookup-changes.tsv) counts resolutions under
each profile and the [check index](checks.tsv) connects each tested
position to its evidence. Index positions use the original file, a
one-based statement ordinal, and the line in that file.

## What the contracts establish

* [Function registration](../../../../SQLean/InitialCatalog/ExtensionRoutine.lean)
  checks language, argument and result identities, defaults, name
  collisions, and positive links to 809 V1 exports in 50 packaged
  libraries or 14 internal symbols. The [registration replay](initial-extension-routines.json)
  includes 956 C and 18 INTERNAL declarations. PostgreSQL accepted 720
  and rejected 254 for missing input types. Of the accepted definitions,
  74 allocate a new undefined type. In that case `outputRoutine.result`
  is the symbolic value zero and `initialExtensionRoutine.shellType`
  supplies the name. A link does not establish a safe calling convention
  for the declared types. None of these functions was invoked.
* [Parallel properties](initial-extension-property.json) cover all 917
  commands, including the unchanged `gen_random_uuid()` row. The
  [identity parser](../../../../SQLean/AdvancedParser.lean) preserves
  type modifiers in routine property commands for static validation.
  PostgreSQL rejects `numeric(0)` with SQLSTATE 22023 before looking up
  an overload. The tests also exercise array syntax and time precision.
* [Class and family dependencies](initial-extension-opclass.json),
  [operator changes](initial-extension-operator.json) and
  [callable definitions](initial-extension-callable.json) distinguish
  missing input types from missing implementations. A well-formed
  `SORTOP` can be left unresolved when the input signature already fails.
  [Installed language checks](initial-installed-language.json) distinguish
  duplicate declarations from valid description changes.
* [Catalog lookups and bodies](initial-extension-lookup.json) include
  26 utility commands, 43 SQL functions and 13 PL/pgSQL blocks. SQL
  checks retain required callee bindings. The `hstore` upgrade block
  takes its `NOT FOUND` branch because the extension is absent. Its
  nested declaration then fails on the missing input type, before
  opening the library. The same proof applies to the placeholder and
  expanded module path. Supplied registries and bindings take priority.

## Native comparisons and limits

The [audit](extensions.json) pins input files, script substitutions,
server and parser. It blanks psql echo guards, uses `public` for the cube
schema and `sqlean_test` for the owner, and expands the control file's
module path. Substitutions changed 967 commands. All 3,121 original
and rendered statements passed PostgreSQL's raw parser, reproduced the
same typed AST, reached a rendering fixed point and retained each
profile's verdict and diagnostic code. PostgreSQL raw trees differ
on 142 pairs, comprising 83 C declarations, 46 SQL functions and 13
anonymous blocks. On the 13 blocks each spelling retains its own
`inlineCompilation.source`. These differences leave full native
round-trip equivalence open.

The targeted tests run 2,125 command pairs in isolated rollback
transactions, including 2,008 previously deferred positions and 117
existing conditional cases. The other 56 newly decided positions
use the [SQL body comparison](../../../../scripts/check_extension_sql_definitions_cli.py)
with controlled bindings and [read-only PL/pgSQL probes](../../../../scripts/check_extension_entry_cli.py).
A blank native SQLSTATE in the check index denotes those probes.
No complete install script, upgrade or anonymous block was executed.
The counts do not establish correctness for arbitrary catalogs,
sequential extension installation, or all PostgreSQL 16 statements.

## Reproduction

Use the Ubuntu amd64 packages and Python dependencies from
[CI](../../../../.github/workflows/ci.yml). From the repository root,
set `PG_BIN` to the PostgreSQL 16.15 binary directory.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/audit_postgresql_extension_statements.py --local-bin "$PG_BIN" --report-json .lake/extensions.json --index .lake/extensions.tsv
python3 scripts/check_postgresql_extension_coverage.py --report-json .lake/extensions.json
for group in extension_routines extension_property extension_opclass extension_operator extension_callable extension_lookup installed_language
do
  python3 "scripts/check_initial_${group}_cli.py" --local-bin "$PG_BIN" --report-json ".lake/initial-${group}.json"
done
python3 scripts/check_extension_sql_definitions_cli.py --local-bin "$PG_BIN"
```

For example, the first statement below registers a new shell result.
The second fails at argument type resolution with SQLSTATE 42704.

```sql
CREATE FUNCTION public.read_value(cstring) RETURNS new_value
  AS '$libdir/hstore', 'hstore_in' LANGUAGE C;
CREATE AGGREGATE firstval(missing_arg)
  (SFUNC = foldval, STYPE = int4, SORTOP = <, PARALLEL = SAFE);
```

[Verification](verification.json) identifies the local executables,
source digests and regression checks. The [upstream replay](supplied-statements.json)
compares all 37,385 PostgreSQL-accepted statements under the explicit
empty-table profile.
