# PostgreSQL 16.15 argument values, names and identity columns

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) replay the inputs of the [call and control-flow checkpoint](../2026-12-16-calls/README.md). The [conditional entries](open-obligations.tsv) still contain 90 polymorphic SQL bodies and 56 PL/pgSQL programs. A supplied invocation answers a different question from registration in the initial catalog.

## Additional comparisons

* The [control-flow replay](../../../../scripts/check_plpgsql_invocation_flow_cli.py) checks 27 original and rendered pairs with 87 argument vectors. It tracks selected branches, labels, integer loops and array elements, including null and empty arrays. The [RAISE checks](../../../../scripts/check_plpgsql_raise_cli.py) compare 130 bindings in both forms and distinguish failure to build an option from a well-formed exception raised at execution.
* The [alias replay](../../../../scripts/check_routine_aliases_cli.py) checks 144 name resolutions and eight function-on-row controls. A table alias can coincide with a SQL function name. Attribute lookup and visible functions on the row can take precedence over a qualified input argument.
* The [signature replay](../../../../scripts/check_routine_signature_types_cli.py) compares 209 stock relation types and their field orders and OIDs on both spellings. It also exercises user row types, result assignment and the argument limit. The [record checks](../../../../scripts/check_plpgsql_record_cli.py) include field projection on supplied descriptors.
* The [identity replay](../../../../scripts/check_supplied_table_declarations_cli.py) checks 47 DDL actions and 29 writes, plus a 10-statement sequence that passes each successful successor to the next check. The [snapshot rules](../../../table-ddl-contract.md#identity-columns-after-creation) require complete ownership and attribute facts.
* [Dynamic SQL](../../../../scripts/check_plpgsql_command_arguments_cli.py) compares 22 programs and 19 guards in both spellings. Paired session, collation and read-only controls exercise the positional vector and the older command or nullness fields against the same PostgreSQL calls.
* [Function-local settings](../../../../scripts/check_routine_settings_cli.py) compare stored options, entry, readback and restoration. [ALTER FUNCTION and PROCEDURE](../../../routine-properties.md) check decimal estimates and changes to the ordered configuration. [Language controls](../../../../scripts/check_language_routines_cli.py) exercise actual input and result OIDs, including domains that shadow built-ins.

## Replay

The populations overlap. Each report compares its preceding decisions under `sinceCalls`. A static acceptance is conditional on its profile. A rejection in a fresh database can reflect missing objects.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream scripts](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The original fixture set still needs command text for 36 bodies, polymorphic argument facts for 12 and missing signature types for two. Three additional helpers depend on command strings, including one that inspects collations. Their conditional contracts and supplied witnesses are stored separately in each report under `conditionalBodies`.

## Local verification

An earlier build failed the information-schema SQL body check when a more general composite-argument rule took precedence. The corrected build (`af0e7b71`) passed all 369 integration checks, both Lean suites and 1,563 Python unit tests. The trust audit checked 119,506 project declarations including 38,662 theorems. Seven `cardinality(int[])` calls now use the basic SELECT contract with unchanged verdicts, output names and types. The 21,247 saved decisions were unchanged. After removal of 8,721 Lean intermediates, the four binaries retained their digests and 252 typed smoke checks passed.
