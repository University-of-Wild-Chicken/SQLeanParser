# PostgreSQL 16.15 statement and routine validation

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) use the same upstream inputs as the [previous comparison](../2026-12-16-bindings/README.md). The [open index](open-obligations.tsv) retains the 90 SQL bodies needing argument types and the 56 PL/pgSQL bodies whose registration or compilation is blocked in the initial environment. See the [conditional body checks](../../../routine-body-contract.md) for the environments under which those programs have further evidence.

## Additional syntax checks

A scan of literal SQL in the CLI tests found 27 inputs accepted by the PostgreSQL raw parser for which the previous typed parser had no tree. The [paired check](../../../../scripts/check_embedded_statement_shapes_cli.py) pins the input text and canonical renderings. It rechecks AST equality, registration or first failure on both spellings. These are additional test inputs. They are outside the fixed counts above.

* Fifteen PL/pgSQL helpers use DEALLOCATE or DROP VIEW. Registration includes checking the original embedded utility operands. The dynamic commands still depend on caller input.
* Three raw DO or CREATE commands contain PL/pgSQL syntax errors. The typed outer command retains the literal. The validator checks mismatched labels or a missing statement after THEN and reports 42601.
* Two SELECTs place INTO inside a scalar subquery or the right input of a set operation. The tree records the destination and its position. Each analysis fails with 42601.
* Seven inputs use a question mark followed by a number. PostgreSQL reads a prefix operator and numeric operand. The canonical form uses `OPERATOR(?)` to distinguish it from a template parameter. Only a binary overload exists in the stock catalog, so analysis fails with 42883.

## Built-in language bodies

The [command check](../../../../scripts/check_plpgsql_command_binding_cli.py) supplies one text argument for each of nineteen functions. Two depend on an explicit stock-catalog assumption. Other controls bind a local initializer or check a SETOF result and its parameters. A different argument needs a new check. See [command binding](../../../plpgsql-dynamic-sql.md).

The [entry check](../../../../scripts/check_initial_pl_entry_flow_cli.py) exercises eleven first uses, one compiler rejection and one missing signature. The [Lean judgments](../../../../SQLean/PLpgSQL/EntryFlow.lean) describe fallthrough witnesses, input conversion, a missing callee, a trigger environment and an enum argument. PostgreSQL checks the corresponding nonempty ranges and arrays, NULL inputs, trigger tables and helper registrations under rollback.

The [polymorphic replay](../../../../scripts/check_polymorphic_routine_bodies_cli.py) distinguishes a provable conflict in numeric element types, ranges or enums from a lack of binding evidence. A variadic array can supply a constant subscript alongside an aggregate over its generated subscripts. The [family replay](sql-polymorphic-families.json) continues to distinguish 621 successful calls from 57 rejections.

The [extension replay](../../../../scripts/check_extension_sql_definitions_cli.py) reads 59 occurrences in 25 pinned install and upgrade scripts. Of 46 SQL definitions, three register in a fresh database, 29 require missing types and fourteen refer to missing callees. Each of the fourteen also has a positive body derivation under supplied signatures. The thirteen PL/pgSQL blocks have separate compilation and initial expression checks. The tests use declaration substitutes and never install the extensions or run their anonymous blocks.

## Other catalog checks

| Area | Additional comparison |
| --- | --- |
| [Function and operator resolution](../../../../scripts/check_initial_call_resolution_cli.py) | 48 previously deferred inputs, 34 variants and 18 boundaries. PostgreSQL describes each spelling without executing it. |
| [Type changes](../../../../scripts/check_initial_type_transitions_cli.py) and [text search](../../../../scripts/check_initial_search_methods_cli.py) | 78 and 47 pairs respectively, including type dependencies and ordered method lookup. |
| [Query destinations](../../../../scripts/check_initial_destinations_cli.py) | 90 paired outcomes for query-created relations, EXPLAIN and destination placement, with 11 additional guard cases. |
| [Setting domains](../../../../scripts/check_initial_setting_domains_cli.py) | 58 accepted and 12 rejected settings. Five stay deferred. No preload or persistent system configuration change is executed. |
| [Language registration](../../../../scripts/check_initial_external_registration_cli.py) | 28 registration decisions and four retained boundaries. C bindings depend on package and ABI assumptions, checked with passive export inspection and SQL substitutes. |
| [Database changes](../../../../scripts/check_initial_database_transitions_cli.py) and [table creation](../../../../scripts/check_initial_table_inputs_cli.py) | Independent initial catalog checks use isolated PostgreSQL clusters. |
| [Catalog queries](../../../../scripts/check_initial_catalog_select_cli.py) | Joined, correlated and aggregate projections checked through PostgreSQL Parse and Describe, with explicit schema controls. |

The comparisons use overlapping inputs and cover different stages. A successful compilation does not settle execution, and a caller-supplied snapshot may change the result.

## Frozen CLI literals

The [literal index](literal-statements.tsv) identifies 9,067 distinct trimmed strings from the Python CLI checks by UTF-8 SHA-256. The selection used SQL command prefixes on non-interpolated literals with 8 to 11,999 characters, excluding NUL, placeholder patterns and sensitive keywords. It is a fixed diagnostic sample. It excludes generated strings, so it measures neither the complete CLI suite nor the PostgreSQL grammar.

The second column gives PostgreSQL 16.15 raw acceptance and statement count or the raw error SQLSTATE. No SQL from the scan is executed. PostgreSQL accepted 7,828 scripts containing 8,953 statements. The final column records ordered triples of AST constructor, outer judgment and optional nested body judgment. Each judgment contains status and diagnostic code.

| Result | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Outer statement | 2,945 | 5,493 | 515 |
| Nested body, when present | 75 | 36 | 51 |

All 7,828 accepted scripts have typed trees. Compared with the previous executable, 27 scripts gained trees with 15 successful and 12 rejected outer judgments. Of the previous 1,091 unsupported outer statements, 303 became valid and 273 became invalid. Among previously present body judgments, one became valid and eleven became invalid. The 15 newly typed routine declarations add 15 deferred body judgments. No earlier valid or invalid judgment changed status or diagnostic. These counts overlap other checks and have a different denominator from the vendored PostgreSQL scripts.

## Verification

Parser SHA-256 `5612a662fc2b60bb594df40166080cc5fd9da688398c4f4ba5fc420acfb93263` passed 314 local integration commands, both Lean test executables, the 758-file trust audit, 1,561 Python tests and 89 fixture checks. Regenerating the checkpoint and both indexes reproduced their bytes. All 21,247 prior static rows and all 37,385 accepted vendored statements retained their judgments. After cleanup the four retained executables matched their hashes and 252 typed smoke checks passed.
