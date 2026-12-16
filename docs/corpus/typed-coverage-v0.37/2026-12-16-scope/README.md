# PostgreSQL 16.15 catalog resolution and SQL body validation

The [checkpoint](checkpoint.json) reports the pinned parser and upstream replay. The separate [literal replay](literal-statement-coverage.json) compares each accepted script and statement position with the [session checks](../2026-12-16-sessions/README.md) and the [original index](../2026-12-16-execution/literal-statements.tsv). Raw parsing, catalog analysis and behavior at invocation have separate evidence.

## Routine bodies

The [per-body check](../../../../scripts/summarize_literal_bodies.py) revisits the 51 originally deferred nested judgments. It matches them by script digest and ordinal. It retains the current default status alongside each supplementary result.

| Earlier dependency | Bodies | Evidence |
| --- | ---: | --- |
| Runtime command text | 36 | 21 argument bindings, 13 prepared statement contexts and five temporary-view contexts across 39 distinct input combinations. |
| Polymorphic SQL | 12 | Symbolic results, binding-specific checks or an identified first error under stated assumptions. |
| Missing result or argument type | 2 | Registration fails with 42704. The separate body facts explain the missing void array and the required integer casts for a user type. |
| Temporary helper | 1 | The absent initializer fails before the dynamic command. The positive control supplies a checked helper. |

The [SQL definition tests](../../../../scripts/check_initial_sql_definitions_cli.py) evaluate eight declarations in isolation. Three inline calls have no callee in an empty public schema. Adding a matching declaration to a separate transaction permits each CREATE. The five successful definitions include two returning anonymous record. The latter use the actual SELECT list to construct a compatible descriptor and then require a routine derivation with that descriptor. Callers still need to supply their own. The catalog-predicate case uses the stock relation descriptor. No function body is invoked by this definition test.

### SQL body invocation conditions and CALL arguments

The 12 polymorphic SQL declarations in the literal controls still require the caller's types. Six retain their existing symbolic derivations. For the two variadic array aggregates, `bodyAssurance.independentBody` checks the exact generated-index query and both possible seed terms. At a legal binding it requires a homogeneous stock MAX and a compatible total order. The nullable maximum derivation covers actual lower bounds, reversed subscripts, null values, empty arrays, single indexing on multidimensional arrays, and the effect of the leading scalar. Its value claim assumes operations succeed and the order identifies ties. The seven checked bindings per declaration include two unavailable MAX overloads. The other four declarations distinguish omitted text defaults from explicit NULL, defer an absent FROM relation to first use, and preserve two missing-schema rejections while reporting their conditional symbolic results.

The PL/pgSQL `pg_temp` initializer fails at first use with 42883 when the temporary namespace contains only the function under test. This happens before the block's own handlers and before its dynamic command. No preceding fixture commands are assumed. A separate supplied snapshot requires a parsed and checked null JSONB helper and a specific, non-null, effect-free integer SELECT. That path reaches EXECUTE and returns the handler value 00000. It says nothing about other helper definitions or other command text.

Initial CALL argument checking distinguishes overload ambiguity (42725), forbidden aggregate or set-returning placement, left Boolean coercion, a missing inner function, and a type cast resolved as a nonprocedure. The standalone cast of parameter 1 to integer uses extended Parse and Describe with no supplied OIDs. An explicit parameter environment and a supplied procedure registry are tested separately.

Run `scripts/check_invocation_supplements_cli.py` and `scripts/check_initial_call_arguments_cli.py` with `--local-bin` pointing to PostgreSQL 16.15. The former pins 13 source/render pairs before exercising reviewed controls in rolled-back transactions. The latter tests 136 diagnostics using Parse and Describe without executing CALL.

## Catalog and session checks

* [Catalog queries](../../../../scripts/check_initial_catalog_scopes_cli.py) use native Parse and Describe on original and canonical text. The 118 earlier gaps give 51 descriptors and 67 first errors. The 62 additional controls retain their own denominator.
* [Object definitions](../../../../scripts/check_initial_catalog_inputs_cli.py) compare 88 pairs, including 53 earlier gaps, and keep 26 controls outside the covered environment. They check the packaged English stop list and stock operator classes separately.
* [Session commands](../../../../scripts/check_initial_session_cli.py) check cursor analysis before transaction requirements and preserve the lookup order of database, schema and constraint. PREPARE may add one trailing input when its sole occurrence is immediately under a supported explicit cast. Registry decoding repeats inference from saved SQL and rejects a changed signature. Holes and conflicting uses are outside this rule.

## Release-specific shell creation

[PostgreSQL REL_16_15](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/commands/functioncmds.c#L123-L167) and the [pinned grammar revision](https://github.com/postgres/postgres/blob/f0595c3d839debdb140903621c1b44a4f4d86256/src/backend/commands/functioncmds.c#L114-L151) differ on creation of missing array result types for internal functions. The tested 16.15 package registers a shell under the base name, with no array companion. The later source rejects it with 42704. The fresh-catalog result follows the release and includes the source difference in `arrayShellResolution`. An existing type such as `pg_catalog.text[]` keeps its array OID.

The [external registration tests](../../../../scripts/check_initial_external_registration_cli.py) check catalog rows under rollback. Internal links depend on the function manager inventory. The two negative C link cases use the packaged directory and export table, with explicit assumptions about library search and symbols. These tests do not load the libraries or invoke the declared functions.

## Fixed diagnostic population

Parser `4930e4f2` reproduced the original 7,828 native acceptances among 9,067 candidate strings. All 8,953 accepted statement positions have typed ASTs. Against the session checkpoint, 204 previously unsupported positions gained a default result. Of these, 91 were valid and 113 were invalid. Every previously decided position kept its result and diagnostic.

| Population | Valid | Invalid | Unsupported |
| --- | ---: | ---: | ---: |
| Statements | 3,070 | 5,675 | 208 |
| Nested body checks | 75 | 37 | 50 |

One body acquired the initializer failure described above. The other 50 still depend on types, command text or caller state. Their individual supplementary facts record those dependencies. This diagnostic is drawn from SQL strings in the repository checks and overlaps other populations. It does not estimate coverage of arbitrary user SQL.

## Local verification

All 322 integration commands and 1,561 Python tests passed. The Lean test executable originally expected four CALL cases to stay open. With those expectations updated to their checked SQLSTATEs, both Lean suites and the trust audit passed on the unchanged parser. The checkpoint and both indexes reproduced byte for byte. No decision changed among the 21,247 earlier static checks. The cleanup removed 8,413 ignored Lean intermediates. All four executable digests stayed unchanged through cleanup, and 252 subsequent smoke checks passed.
