# PostgreSQL 16.15 routine entry and utility contracts

The [previous checkpoint](../2026-12-16-obligations/README.md) left 41 additional outer statements and 381 local fixture statements undecided. Under the same assumptions, the public parser now decides all 41 and 258 of the 381. The checks retain the earlier statuses and diagnostics at each position. A separate body judgment describes what happens if a caller reaches a routine.

| Replay | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Original outer statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional outer statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |
| [Local fixture statements](postgresql-local-fixture-coverage.json) | 4,276 | 4,568 | 123 |

## SQL and PL/pgSQL

The [definition index](definition-replay.tsv) and [open invocation index](open-obligations.tsv) retain 90 polymorphic SQL cases and 56 PL/pgSQL cases. Each now has a conditional contract. The earlier [SQL replay](sql-polymorphic-families.json) covers 621 positive specializations. The [PL/pgSQL replay](plpgsql-entry-contracts.json) retains the registration or compilation failure, the unresolved invocation and the corresponding entry obligations. The [catalog replay](plpgsql-catalog-bodies.json) checks those same definitions under separate supplied assumptions.

* The [row controls](../../../../scripts/check_plpgsql_row_entry_cli.py) cover 18 named return descriptors. Six literal rows are instantiated against eight layouts each, distinguishing positional returns, assignment conversions and explicit casts.
* Twelve [input bindings](../../../../scripts/check_plpgsql_input_binding_cli.py) resolve references to unavailable argument types. Three more bodies require the missing-signature rule.
* The [value controls](../../../../scripts/check_plpgsql_value_entry_cli.py) cover five domain-dependent entry plans and one array-slice plan. Domain checks include the initial value and stop at the first failing write.
* The [entry checker](../../../../scripts/check_plpgsql_entry_contracts_cli.py) verifies all 56 in both spellings. Eleven depend on local types, including seven DO blocks. Six require specific execution sites, including a trigger, a record layout or cursor binding. The two SELECT INTO blocks are exercised 24 times across target widths, assignment modes and spellings.

For dynamic SQL the [collation helper](../../../../scripts/check_collation_inspection_cli.py) now checks handled errors as well as successful inspection. A missing relation during PREPARE leaves no prepared statement. Duplicate output names can fail later during CREATE TEMP VIEW and require deallocation. Both observations depend on the verified handler.

The [SQL installation checks](../../../../scripts/check_information_sql_bodies_cli.py) use copies in the public schema of 11 information schema definitions and four SQL bodies stored in the catalog source. The other 46 SQL entries in that source refer to the existing system function replay. Five polymorphic definitions separate registration from invocation. PostgreSQL Parse and Describe check 35 concrete type vectors. Creating a public copy does not replace a system routine.

## Utility commands and expressions

The [additional index](../2026-12-16-utilities/additional-literals.tsv) includes 1,029 inputs, of which PostgreSQL accepted 869 containing 940 positions. The final 41 decisions comprise 24 valid and 17 invalid statements. They cover [database options](../../../../scripts/check_initial_database_options_cli.py), [cast and object inputs](../../../../scripts/check_initial_cast_inputs_cli.py), [privileges](../../../../scripts/check_initial_privilege_controls_cli.py) and [subscriptions](../../../../scripts/check_initial_subscription_options_cli.py). The tests do not depend on an external publisher. External connection requirements remain explicit.

The [local source index](../2026-12-16-obligations/local-fixture-statements.tsv) freezes 9,390 inputs at 11,942 locations in [411 files](../2026-12-16-obligations/local-fixture-files.tsv). PostgreSQL accepted 8,967 as raw statements. Each is analyzed independently with a fresh catalog. The 64 new positive and 194 new negative decisions include [unexpanded module paths](../../../../scripts/check_initial_unexpanded_module_cli.py), [JSONB](../../../../scripts/check_initial_jsonb_expressions_cli.py), [prefix operators](../../../../scripts/check_initial_prefix_operators_cli.py), collation and ordering. The extension fixture assumes the literal module path is unavailable. Its 150 declarations produced 148 missing-file errors and two earlier type lookup errors.

Separate [array checks](../../../../scripts/check_array_bound_inputs_cli.py) require int4 conversion at each index and slice endpoint, including the first error when a later endpoint is also invalid. PostgreSQL checks 24 queries and three PL/pgSQL assignments in both spellings. The expanded SELECT checker continues to reject subscripts as a class. The independent contract and public typed parser use the new bound rules.

## Verification

The [checkpoint](checkpoint.json) binds the executable and the upstream reports. The [local fixture gate](../../../../scripts/check_local_fixture_coverage.py) only sends fixture text to the raw parser. The individual control suites separately check analysis, creation or invocation as applicable. A static decision in these replays makes no claim about every PostgreSQL execution environment.

Both Lean suites and 1,563 Python tests passed. All 354 integration checks passed for parser SHA-256 `48100b324e6fc49520796477a1542aa4dcbb29e80f6f16ad88ecc72a29200f4e` after targeted reruns. Those reruns verified the inline entry annotation, the changed subscript and foreign default errors, and all dependent invocation receipts. The trust audit checked 115,447 project declarations. All 786 inputs and 781 artifacts matched their recorded hashes. The summary and both indexes regenerated exactly. The 21,247 earlier static comparisons and 13,253 SELECT descriptors were unchanged. Cleanup removed 8,589 ignored Lean intermediates. All four executable hashes held and 252 typed smoke checks passed afterwards.
