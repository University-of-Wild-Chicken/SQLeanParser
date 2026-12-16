# PostgreSQL 16.15 utility statements and query scopes

The [literal replay](literal-statement-coverage.json) retains the original 9,067 SQL strings. The native raw parser accepted 7,828 scripts with 8,953 outer statements. Compared with the [preceding replay](../2026-12-16-scope/README.md), the public parser made 208 additional decisions, 77 positive under the stated conditions and 131 negative. It preserved every earlier decided status and diagnostic code.

| Judgment | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| Outer statement | 3,147 | 5,806 | 0 |
| Nested body | 75 | 37 | 50 |

The [checkpoint](checkpoint.json) tracks the upstream cohorts separately. A positive result can cover only registration, planning or a conditional transition. The profile, assumptions and outputs in the public response specify the boundary. The nested counts concern invocations, including 36 runtime command inputs, 12 polymorphic bindings and two signatures whose types fail at definition time. See the [definition replay](definition-replay.tsv) for the independent upstream SQL and PL/pgSQL results.

## Query analysis and object changes

The [query scope checks](../../../../scripts/check_initial_query_scopes_cli.py) revisit 54 SELECTs and 57 variations. PostgreSQL Parse and Describe check each spelling, without executing the queries. Fifteen of the previously deferred SELECTs have descriptors and 39 have a first error.

The [catalog object checks](../../../../scripts/check_initial_stock_actions_cli.py) include 100 execution pairs, 12 passive subscription pairs and 34 controls. Nine of the 56 newly decided object sites need a publisher connection. They report a condition on that connection. They do not contact a publisher or supply a completed replication state.

The [environment checks](../../../../scripts/check_initial_utility_environment_cli.py) distinguish 34 local pairs, four extension pairs, 18 offline pairs and ten COPY controls. The extension tests verify package inputs and roll back the changes. The offline checks leave host files and external loaders untouched. For COPY, a reviewed client stream checks the common source analysis. The original server paths and programs are never opened. The tests distinguish option errors, planning failures and invalid path names in PostgreSQL order.

The [series checks](../../../../scripts/check_initial_series_population_cli.py) use nine symbolic populations and ten controls. They include four new table creation sites where enumerating the rows would be inappropriate. The Lean derivation relates inclusive series bounds to the population size, preserves destination width and keeps an individual term for each volatile draw. The server describes the source and the command without populating the tables.

### Fresh-catalog scalar and table diagnostics

The scalar boundary gate covers 29 previously deferred standalone queries and 26 variations. It compares source and canonical forms with PostgreSQL 16.15 through extended Parse and Describe with unspecified parameter OIDs. It checks early errors, output labels, OIDs, type modifiers and parameter types. Accepted descriptors give no execution guarantee for event-trigger functions, lock or notification calls, registry lookups or formatted text. Three additional expression-boundary controls check the array input before dimensions, an invalid repeat count before outer function lookup, and the text result of MD5 over formatted aggregate output. Supplying a catalog bypasses these fresh-database decisions.

The schema gate covers five schema definitions, one generated-column table and 14 variants. It checks list overlap, integer range bounds folded from pg_catalog.abs, incompatible foreign key column types, invalid sequence starts and table row types used as standalone composites. Table registration preserves generated expressions, check constraints and canonical decimal parallel_workers values from 0 through 1024. An out-of-range signed int4 setting can be rejected when the otherwise identical table would be registered at 0. All reviewed native DDL controls run in a private database under forced rollback and compare catalog effects. No rows are inserted.

## Additional diagnostic inputs

The [additional index](additional-literals.tsv) freezes another 1,029 distinct, stripped literal strings in the Python CLI checks, disjoint from the earlier 9,067 hashes. It includes shorter inputs, braces and the TABLE, ABORT and ANALYSE starters. Interpolations and parameter templates were excluded. The native raw parser accepted 869 scripts containing 940 statements. At this checkpoint two scripts lack a typed result. The remaining 938 positions contain 395 valid, 386 invalid and 157 deferred outer decisions. Three of those statements also have deferred invocations. The index records the raw outcome, typed kind and decision codes by digest and ordinal, with an empty list for untyped or rejected inputs. This separate baseline makes additional gaps visible without changing the original denominator.

## Verification

The local parser SHA-256 was `08413ee242c15bc53f282a33fc59b707c5c3a4cfc8a47400cc3c335094873eb6`. All 328 workflow integration checks passed, including reruns of three checks that initially expected older diagnostics or scope. Both Lean test binaries and 1,562 Python tests passed. The compiled trust audit checked 111,649 project declarations and the final inventory matched 773 inputs and 768 artifacts. Regeneration reproduced the summary and both indexes. All 21,247 earlier static comparisons were unchanged. Outside that progress cohort the earlier missing-table diagnosis for DROP TABLE pg_description became the PostgreSQL-confirmed protected-table error 42501. The two spellings were tested independently under forced rollback. After removal of 8,446 ignored Lean intermediates, all four binary hashes matched and 252 additional typed smoke checks passed.
