# PostgreSQL 16.15 session commands and catalog decisions

The [checkpoint](checkpoint.json), [definition index](definition-replay.tsv) and [open index](open-obligations.tsv) compare with the [preceding run](../2026-12-16-execution/README.md). All counts below are local to their named inputs. A definition, a use of its body and a caller-supplied environment can yield different judgments.

## Literal statements

The [replay](../../../../scripts/check_literal_statement_coverage.py) reads Python literals as data and matches their hashes against the [fixed index](../2026-12-16-execution/literal-statements.tsv). PostgreSQL 16.15 checks raw parsing only. It accepts 7,828 of the 9,067 strings. SQLean supplies all 8,953 statement trees. The [results](literal-statement-coverage.json) compare decisions by script digest and position and preserve every prior valid or invalid status and diagnostic.

| Default environment | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Previous outer statements | 2,945 | 5,493 | 515 |
| Current outer statements | 2,979 | 5,562 | 412 |
| Nested body reports in both runs | 75 | 36 | 51 |

* The [operator gate](../../../../scripts/check_initial_operator_ddl_cli.py) accounts for 51 additional decisions, including 16 successes and 35 rejections. It checks 81 pairs in total plus 11 boundaries. Installed operator and family members, strategies, support functions and ordering dependencies are compared under rollback.
* The [call gate](../../../../scripts/check_initial_call_contexts_cli.py) accounts for 52 decisions, including 18 described queries and 34 analysis errors. Together with 55 variants and 39 boundaries, it checks 292 spellings. PostgreSQL describes queries without executing them. Explicit schema checks keep the previous dispositions.

## Conditional body checks

[Dynamic argument checks](../../../../scripts/check_plpgsql_command_binding_cli.py) cover 19 standalone and two embedded declarations. The [session command checks](../../../../scripts/check_plpgsql_session_commands_cli.py) cover a further 15 declarations. These 36 helpers depend on a value supplied at invocation. Their default nested judgments remain open. With the appropriate inputs the checker can establish the body contract in each case. In the session group, 18 environments in two spellings exercise prepared statements, temporary views or both. The native test verifies the returned value and checks that no prepared statements or temporary views remain. Twenty-one changed premises stay unsupported. See [scope and examples](../../../plpgsql-dynamic-sql.md).

### First use in the 13 extension PL/pgSQL blocks

The extension gate checks the 13 source blocks and their 13 canonical forms as standalone DO commands in a fresh PostgreSQL 16.15 database. Each retains its independent inline compilation and typed prelude. The separate `extensionEntry` record includes the previous deferral, evaluation order and first use of a catalog selector. This model assumes bootstrap access, an empty public schema, stock search path and settings, only the plpgsql extension, and no session objects, hooks or concurrent changes. Supplying any schema snapshot bypasses these defaults.

| First use | Blocks | Judgment under the specified order |
|---|---:|---|
| Cast to `regprocedure` in nonempty `pg_proc` or `pg_aggregate` | 3 | Two missing `public.citext` argument types give 42704. The absent `int_array_aggregate` signature gives 42883. The predicate runs before assignment expressions. |
| Scalar subquery of `pg_depend` | 2 | Missing cube and seg compression routines give 42883 if the scalar selector runs. Other predicates have zero candidates, so execution of this selector is a premise. |
| Extension join and `IF NOT FOUND` | 1 | With hstore absent the join is empty. After the search path is restored, parameter lookup rejects the nested definition with 42704 before any C loader, cast or later definition. |
| Soft `to_regprocedure` filters | 7 | All 66 VALUES keys and five later keys resolve to NULL. OID equality cannot select any row. Normal completion and path restoration require filtering before unmatched LATERAL and assignment projections. |

The soft cases check typed VALUES, unnest, array aggregation, casts and assignment types. They record unavailable `regtype` projections separately. Eager evaluation of such a projection can raise 42704 despite the empty target. The native gate checks signatures, casts, empty joins and first errors using read-only catalog queries and a synthetic nonempty projection. It neither installs nor runs an extension, executes a catalog update, nor loads a library. These controls leave actual upgrade state, planner order in a different environment and library behavior outside the claim.

Run `python3 scripts/check_extension_sql_definitions_cli.py --local-bin /usr/lib/postgresql/16/bin`. It imports the entry controls and checks 11 changed premises that must stay deferred.

## Verification

Parser SHA-256 `396ee82ef7a0cc6c5642a2695795dc69316bb12578535280686ac6e507dc2941` passed 318 local integration commands, both Lean executables, the 762-file trust audit, 1,561 Python tests and 89 fixture checks. The first integration run exposed a backend-dependent temporary schema in the table-creation comparison. The corrected test ran both spellings in independent transactions on the same backend and passed all 100 cases. The checkpoint and indexes reproduced byte for byte. All 21,247 earlier static rows and 37,385 accepted vendored statements retained their judgments. Cleanup removed 8,391 ignored intermediates. The four executable hashes and 252 typed smoke checks passed after cleanup.
