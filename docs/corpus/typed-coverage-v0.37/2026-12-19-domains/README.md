# PostgreSQL 16.15 domains and routine inputs

The [checkpoint](checkpoint.json) and [definition index](definition-replay.tsv) use the same inputs as the [namespace replay](../2026-12-16-namespaces/README.md). Each script starts independently. A fresh PostgreSQL database supplies its initial catalogs. A caller that passes only `{"tables":[]}` supplies no closed inventory of types, routines, roles or dependencies.

## Generated statements with an explicit empty schema

In the [production replay](production-pairs.json), PostgreSQL accepts 6,207 default-mode inputs. Three are empty scripts. Of the 6,204 statements, 558 are valid, 2,290 invalid and 3,356 unsupported under the explicit empty schema. All previous decisions and diagnostic codes were preserved. The separate type-name replay remains at 103 valid, seven invalid and 352 unsupported.

The 362 new decisions all rule out success independently of the supplied catalogs. An intrinsic failure can be established even when the first SQLSTATE depends on an earlier name or privilege check.

* [Domain and type prerequisites](../../../domain-prerequisites.md) exclude 350 domain statements and one composite declaration. The other 86 cases carry registration requirements. Seven supplied inventories give 3,059 comparisons with the server.
* [Object addressing](../../../../scripts/check_address_production_pairs_cli.py) excludes four address operations, five owner changes and two comments. Native tests cover 371 production pairs, 64 corresponding extension operations and 38 controls under three catalog settings.

## Routine results

The explicit empty schema yields 203 valid, 157 invalid and 225 unsupported judgments for the 585 direct PL/pgSQL inputs. Of the 225, 132 have conditional judgments, up from 110. The 22 additions comprise nine domain inputs, four composite inputs, four server commands, two transition-table programs, an owner lookup, a population query and a truncate logger. Those judgments preserve the original diagnostic when required inputs are missing.

* [Domain calls](../../../plpgsql-domain-inputs.md) produced 152 successes, 134 null violations and 42 check violations in source and canonical form. The replay also checked 162 incomplete or incompatible inputs.
* [Composite arguments](../../../plpgsql-composite-inputs.md) produced 170 successes, 40 range failures and eight division errors across both spellings. Seventy controls check the input requirements.
* [Polymorphic NULLs](../../../polymorphic-nulls.md) cover 90 SQL and 18 PL/pgSQL definitions. The checks distinguish unknown argument types from null values of resolved types.

## Replay

There are still 90 SQL and 56 PL/pgSQL [conditional entries](open-obligations.tsv) in the initial database. Their contracts require facts about the call, registration or environment. Empty-catalog results and first-use outcomes answer different questions.

The populations overlap. Earlier statement decisions appear under `sinceNamespaces` in each fixture report. An acceptance is conditional on the indicated profile. A rejection in a fresh database can depend on a missing object.

| Population | Valid | Invalid | Deferred |
| --- | ---: | ---: | ---: |
| [Upstream scripts](checkpoint.json) | 9,570 | 27,815 | 0 |
| [Local fixtures](postgresql-local-fixture-coverage.json) | 4,371 | 4,596 | 0 |
| [Original statements](literal-statement-coverage.json) | 3,147 | 5,806 | 0 |
| Original invocations | 75 | 37 | 50 |
| [Additional statements](additional-statement-coverage.json) | 473 | 467 | 0 |
| Additional invocations | 1 | 0 | 3 |

The fixture reports keep conditional body contracts and observations with supplied values under `conditionalBodies`. In the original population 36 still require command text, 12 require polymorphic arguments and two require signature types. Three further invocations in the additional population require command strings.

## Local verification

The worktree built from `16af1cd6` produced parser SHA-256 `04a2a8ab0a6589220aaefd2ae03b004af8305df1b2c39a55e9386c01c33978c2`. This run included the CI dictionary preparation committed separately in `3bbe0db7`. The warning-as-error build, both Lean suites, 1,563 Python tests and 89 fixture and review checks passed. The trust audit covered 41,870 theorems. Its inventory matched all 858 inputs and 853 compiled artifacts.

All 412 integration checks passed against this binary. All 19 report hashes matched, and regenerating the checkpoint and both indexes reproduced the three files byte for byte. The replay preserved all 21,247 cumulative statement records. The separate comparison of 13,253 SELECTs found no decision, label or type changes. Results for all 3,284 scalar and 5,514 row cases matched the namespace checkpoint.

Cleanup removed 9,381 ignored Lean intermediates. The follow-up scan found none. The four executable hashes matched and 252 typed smoke checks passed after cleanup.
