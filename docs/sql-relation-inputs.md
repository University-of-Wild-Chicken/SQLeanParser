# SQL defaults and dependencies on relation names

The [SQL input resolver](../SQLean/RoutineContract/SQLInputs.lean) checks a string literal passed to stock `nextval(regclass)` at function definition time. PostgreSQL can bind that literal to a table or a sequence. The relation kind, permission to fetch the next value and sequence bounds matter later, when the routine runs.

For the regclass-only rule with an explicit empty table list, `languageRoutineState.visibleRelations` must describe every relation on the effective search path, including hidden ones. This rule handles paths beginning with `pg_catalog`, with no temporary namespace. For a wider path than the ordinary public profile, `closedRoutines` must include `nextval` and the only visible signature must be `pg_catalog.nextval(regclass)`. A competing text overload can bind the string without looking for a relation at all. An OID identity alone leaves the return type and function kind unresolved.

The first matching namespace determines `boundRelationSchema`. The proof shows that the selected relation exists there and no earlier namespace matches. A separate theorem relates an unsuccessful lookup to absence in every searched namespace.

For the two-integer composite literal, row input precedes field selection. When the supplied integer layout has the wrong arity, the input fails with `22P02` even if the field is absent. With two fields and a missing name, function lookup may affect the result and the checker leaves the request open.

The [native checks](../scripts/check_sql_relation_inputs_cli.py) compare both spellings of four upstream definitions. They inspect `pg_depend` in a rolled-back transaction and never call the installed functions.


## Competing nextval signatures

A [second rule](../SQLean/RoutineContract/SQLNextval.lean) checks an untyped string argument with `routineRegistry` and an empty table list. The registry supplies all competing application definitions on an ordered, usable search path after stock `pg_catalog`. If a language inventory is present, its path and all visible `nextval` input identities must agree. The rule requires ordinary unary IN signatures without defaults. The catalog must have no competing type named `nextval`.

For the supported input types, the first text signature takes precedence over varchar, even when the varchar signature appears earlier in the search path. With neither string input, a boolean candidate conflicts with the numeric category of regclass. Otherwise double precision is the preferred numeric input. Smallint, integer, bigint, numeric and real tie with regclass. A tie yields `42725`. The Lean proofs characterize the first selected signature, the absence of a winner, and uniqueness of the selected candidate and diagnostic.

A selected procedure fails with `42809` before literal conversion. An invalid double precision input can then fail with `22P02` for a selected function. A mismatched result gives `42804` in a parameter default and `42P13` in an SQL RETURN expression. When this rule applies, `nextvalOverload` records the path, literal, site, selected schema and input OID. Both selection fields are null for ambiguity.

The [PostgreSQL 16.15 replay](../scripts/check_sql_nextval_overloads_cli.py) combines two upstream definitions with 37 inventories. It checks the same 74 cases with the registry alone and with a matching language inventory. Twenty definitions register and 54 fail. Both spellings are checked in rolled-back transactions. For successful registrations `pg_depend` identifies the selected function and confirms that no relation dependency was recorded. Separate probes cover nonfinite floating inputs, unmodeled input syntax and incomplete or inconsistent inventories. No sequence is advanced.
