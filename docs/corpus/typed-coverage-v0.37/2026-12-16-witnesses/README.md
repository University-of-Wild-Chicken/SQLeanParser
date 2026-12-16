# PostgreSQL 16.15 static decisions for raw actions and production witnesses

This [checkpoint](checkpoint.json) uses parser SHA-256 `ea638049f04b1bd7486d255cceaac351bc932ce5ec1aac4d188a26e76a9a7f8a`. The [replay](fresh-static-replay.json) records each source hash, raw parser result, typed report digest, decision and diagnostic. Each input starts a new public CLI process. For scripts, no schema or session overrides were supplied. For fragments, the input explicitly selects stock types and an empty variable list.

| Population | Submitted | Native successes | Valid | Invalid | Empty |
| --- | ---: | ---: | ---: | ---: | ---: |
| Distinct raw-action inputs | 12,844 | 12,413 | 3,237 | 9,176 | 0 |
| Production witnesses | 2,581 | 2,512 | 403 | 2,107 | 2 |

The [prior parser](../2026-12-16-conditional/README.md) left 212 accepted raw cases open. The new parser resolves 89 positively and 123 negatively, preserving all 14,711 earlier decisions. All 500 raw parser rejections are outside the static denominator. The two empty scripts produce no statements. This check measures decision coverage. It uses PostgreSQL to establish syntax acceptance.

## Analysis and utility evidence

* The [query controls](../../../../scripts/check_initial_query_children_cli.py) cover 77 prior gaps, including 19 COPY forms. Query analysis and COPY options are checked without starting COPY.
* The [description controls](../../../../scripts/check_initial_describe_cli.py) cover 40 gaps, with 32 native parameter and row descriptions and eight SQLSTATEs. The comparison includes both spellings, 15 variants, 11 negative controls and 40 explicit-schema exclusions. It never binds or executes a query.
* The [object controls](../../../../scripts/check_initial_object_alterations_cli.py) cover 35 gaps and 19 variants, including successful routine attribute changes. The [utility controls](../../../../scripts/check_initial_utility_inputs_cli.py) cover 60 gaps, with 58 ordinary inputs and 35 variants compared in pairs. Two password alias forms have local projection checks and NULL-only native controls. No credential values are compared with PostgreSQL.

The [whole-source comparison](postgresql-static-progress.json) remains separate. It preserves the earlier 21,247 comparisons and all 37,385 upstream initial decisions. The [146 conditional bodies](open-obligations.tsv) still depend on bindings, registration or entry assumptions. The [body contract](../../../routine-body-contract.md) describes the scope of those derivations. No finite population establishes complete validity of arbitrary PostgreSQL programs.

## Verification

All 296 integration commands passed locally, including a repeat of the context-value test after checking pgweb's nine-column result under the fresh-catalog profile. Both Lean test suites, 1,561 Python tests, 89 fixture and review checks, and the trust check passed. Rebuilding the summary from 18 reports reproduced [checkpoint.json](checkpoint.json) and both TSV indexes byte for byte. The 21,247 prior comparison rows were unchanged. Cleanup removed 8,226 ignored build intermediates. The four retained executable hashes were unchanged and 252 post-cleanup checks passed.
