# PL/pgSQL entry with caller-supplied command text

Parser `4451b942` adds a conditional body result for 36 PL/pgSQL
declarations in the [fixed CLI sample](../2026-12-16-execution/literal-statements.tsv).
The result applies to the command environments in `commandContext.bindings`.
A caller who has yet to supply text still has an unsupported
`plpgsql_dynamic_sql` obligation under `invocationAssurance`.

## What changed

PostgreSQL 16.15 accepted 7,828 of the 9,067 scripts. All 8,953 top-level
verdicts agreed with [the previous parser](../2026-12-27-initial-bodies/README.md).
The nested body comparison uses the same script digests and statement positions.

| CLI sample | Valid under stated conditions | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Top-level statements, both parsers | 3,147 | 5,806 | 0 |
| Previous nested bodies | 81 | 37 | 44 |
| Current nested bodies | 117 | 37 | 8 |

The 36 changes cover 17 discarded command results, two JSONB captures,
two catalog probes, ten PREPARE helpers and five temporary-view helpers.
The 36 source declarations have 35 distinct canonical spellings. Each
retains its typed tree, creation verdict and original caller obligation.
The [remaining eight cases](literal-deferred.tsv) consist of six polymorphic
SQL bodies and two declarations with unresolved signature types.

## What the entry certificate proves

The [Lean checker](../../../../SQLean/PLpgSQL/DynamicEntry.lean) checks the
stored definition at its installation site. For every environment in a
nonempty list it derives the corresponding dynamic command contract.
Each entry has a separate session. Thirty-five routines use a temporary
schema. The other requires an empty writable `enum_test` schema.
CREATE still fails with `3F000` if that schema is absent.

The [default replay](dynamic-entry.json) covers 77 bindings on each
spelling. The [caller-selected replay](dynamic-bindings.json) checks
72 more on each spelling. Both compare the native PostgreSQL result
for each call in isolation. The tests include handled errors, different
parameter types, Boolean branches, temporary objects and cleanup.
All 36 lists extended with an uncheckable final member lose certification
as a whole. The [entry guide](../../../plpgsql-dynamic-entry.md) explains
how to submit other command lists and interpret the remaining conditions.
Successful static checks cover command typing under those conditions.
Execution can still raise an exception.

## Independent upstream populations

The 37,385 accepted statements from PostgreSQL's source tree keep their
previous initial database verdicts of 9,570 valid and 27,815 invalid.
The [explicit empty-table replay](supplied-statements.json) also preserves
all verdicts, with 15,881 valid and 21,504 invalid.
The separate fresh-database comparison against the December 11 baseline
reproduced all 21,247 observation rows from the previous parser.

| Upstream declaration occurrences | Profile | Valid | Invalid | Unsupported |
| --- | --- | ---: | ---: | ---: |
| 434 SQL | Initial database | 253 | 181 | 0 |
| 434 SQL | Explicit empty tables | 291 | 143 | 0 |
| 585 direct PL/pgSQL | Initial database | 311 | 226 | 48 |
| 585 direct PL/pgSQL | Explicit empty tables | 340 | 245 | 0 |

The [48 upstream PL/pgSQL obligations](../2026-12-27-initial-bodies/initial-deferred.tsv)
remain separate. A missing type blocks creation in 38 cases and an absent
schema blocks another three. Seven DO blocks fail compilation on a missing
type before body entry. The accepted statements and declaration samples
overlap. These counts measure only the stated populations and contexts.

## Reproduction

Build from the repository root. Use Python with psycopg and set
`PG_BIN` to the PostgreSQL 16.15 executable directory.

```sh
lake -KwarningAsError=true build sqlean sqlean_pg_grammar sqlean_tests sqlean_scope_tests
python3 scripts/check_dynamic_entry_cli.py --local-bin "$PG_BIN" --report-json .lake/dynamic-entry.json
python3 scripts/check_dynamic_bindings_cli.py --local-bin "$PG_BIN" --report-json .lake/dynamic-bindings.json
python3 scripts/check_literal_statement_coverage.py --local-bin "$PG_BIN" --report-json .lake/literal-statement-coverage.json
```

The [verification record](verification.json) includes binary and source
digests, the upstream comparison, build and test results, and the
retained artifacts.
