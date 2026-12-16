# PostgreSQL corpus replay for the v0.37 typed parser

The [December 16 checkpoint on SQL and PL/pgSQL validation](2026-12-16-namespaces/checkpoint.json) and [per-definition index](2026-12-16-namespaces/definition-replay.tsv) contain the latest SQL and PL/pgSQL results. See the [coverage guide](../../postgresql-16-typed-coverage.md) for the catalog assumptions and remaining gaps. The original v0.37 evidence below preserves the earlier comparison populations.

The [namespace replay](2026-12-16-namespaces/README.md) compares table commands, type and callable prerequisites, policy and trigger predicates, trigger firings and routine settings. The [contextual literal replay](2026-12-16-contexts/README.md) checks predicates, pagination, CYCLE marks, SQL utilities and PL/pgSQL first use. The [lookup and execution replay](2026-12-16-lookups/README.md) separates SQL field and function resolution, PL/pgSQL local type and cursor checks, CTE planning, and prepared statement effects. The [overload and invocation replay](2026-12-16-overloads/README.md) gives separate comparison counts for supplied arguments, schemas, keys and memberships. The [trigger and handler replay](2026-12-16-triggers/README.md) also compares the explicit empty catalog with first-use results for all 585 PL/pgSQL programs.

The typed parser accepted **276 of 276** pinned application inputs, covering all 260 distinct SQL texts. Matching each input by ID and SHA-256 against v0.36 gives 257 preserved acceptances, 19 gains and zero regressions. The change also adds 19 distinct SQL texts. The three input fixture digests and all 276 raw-parser outcomes match the preceding checkpoint. [v0.36 checkpoint](../values-queries-v0.36/README.md) · [Audit](audit.json) · [Per-input results](results.jsonl)

The gains comprise both TPC-H Q15 view statements, BenchBase Twitter's DEFAULT-valued insert, 15 River commands and Temporal's membership-pruning DELETE. River exercises writable common table expressions, a window inside a CASE, nominal casts, BIT(8), and index inference predicates. Temporal uses an array-valued subquery with ANY. The application syntax cohort contains 104 BenchBase, 56 River and 116 Temporal inputs. [Typed contract coverage](../../postgresql-16-typed-coverage.md)

The default PostgreSQL 16.15 grammar replay also preserved every expected disposition on its existing cohort. It produced 12,975 acceptances and three expected rejections on 12,978 inputs (12,844 distinct SQL texts), passed 44 protocol checks, and observed 125 outer statement families and 2,398 distinct reductions. The 54 fixture digests and the checker match base revision `ad15c585155ff7fc2c5fc4c9746905e4959ff5eb`. The separate production-witness population is outside this comparison. [Grammar replay with input hashes](grammar.json) · [v0.36 grammar counts](../../values-query-contract-v0.36.md)

The industrial syntax runner used `--assurance syntax` and pglast 7.21 with its PostgreSQL 17.7 raw parser. The grammar runner checked source-preserving derivations against the pinned PostgreSQL 16.15 grammar.

The static replay installed 15 hash-checked schema files in a private PostgreSQL 16.15 cluster. PostgreSQL described 270 of the 276 statements. SQLean certified **268**, comprising 100 BenchBase, 55 River and 113 Temporal statements. All 268 matched the server’s column count, ordered names and types, including type modifiers. Parameters used the server-inferred types and were declared nullable. PostgreSQL’s row descriptions omit expression nullability. [Per-input certificates and native results](application-contracts.json)

The two remaining described statements are TPC-H Q15’s CREATE VIEW, whose definition contains an external parameter, and DROP VIEW, whose target is absent in the replay database. SQLean reports both invalid. A separate native gate executes the two exact inputs and observes SQLSTATEs `42P02` and `42P01`. Six other inputs fail PostgreSQL’s Parse step in the pinned environment. [Q15 execution checks](../../../scripts/check_view_cli.py) · [Pinned schemas](../../../fixtures/external_postgresql/contract_schemas.json)

The family gate registers a positive independent certificate for **124 of 125** outer statement families. PostgreSQL 16.15 unconditionally rejects the remaining family, CREATE ASSERTION. The family witness identifies one derivation in each positive family. [Family witnesses](families.json) · [Assertion rejection rule](../../../SQLean/AssertionContract.lean)

```sh
lake build --wfail
python3 -m venv .lake/corpus-venv
.lake/corpus-venv/bin/python -m pip install -r scripts/requirements-corpus.txt
.lake/corpus-venv/bin/python scripts/audit_postgresql_corpus.py --output .lake/industrial-v037
python3 scripts/check_postgresql_grammar_cli.py --report-json .lake/grammar-v037.json
.lake/corpus-venv/bin/python scripts/audit_application_contracts.py \
  --local-bin /path/to/postgresql-16.15/bin --report-json .lake/application-contracts.json
```

The source-production suite exercised all 3,283 source-reachable grammar productions in six modes on 2,581 witnesses. Rule 148 requires a lookahead token the lexer cannot produce there. The separate default-mode typed replay accepts 1,251 of 1,305 generated SQL texts and certifies 132 under an empty table catalog. It observes 1,840 distinct reductions in typed inputs and 256 in positive certificates. [Raw production inventory](raw-productions.json) · [Typed production replay](typed-productions.json)

Across the 54 grammar fixtures the typed parser accepts **12,589 of 12,978** inputs. With no declared tables or parameters, 1,678 receive positive static certificates, 2,733 are classified invalid and 8,178 reach a contract boundary. The typed parser rejects 389. Typed inputs contain 2,333 distinct grammar reductions, of which 670 occur in at least one positive certificate. [Per-fixture and per-family results](typed-corpus.json)

The unchanged PostgreSQL PL/pgSQL corpus has 254 definitions and DO statements. The typed parser accepts 252. PostgreSQL rejects the two remaining source definitions with SQLSTATE `42601`. Lean checks that the offending fragments have no grammar derivation, and the native gate checks the error locations. [Rejection checks](../../../scripts/check_plpgsql_rejections_cli.py)

In the empty catalog, 70 receive positive certificates, 72 are classified invalid and 110 reach a contract boundary. [Individual PL/pgSQL body results](pl-bodies.json)

All 195 captured native workflow commands passed locally on PostgreSQL 16.15, using the same frozen executable as the application and family audits (`df8049c6bf19`). Both Lean test executables passed, including 4,144 binding and depth comparisons. The Python suite passed 1,393 tests. The compiled trust audit examined 82,098 project declarations. [Checks, executable and source inventory hashes](native-ci.json)
