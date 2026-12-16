# PostgreSQL 16.15 routine and parser replay

The [checkpoint](checkpoint.json) identifies the parser, grammar executable, PostgreSQL executable and eleven underlying reports by SHA-256. The [coverage guide](../../../postgresql-16-typed-coverage.md) explains the catalog snapshots, populations and reproduction commands. The earlier [December 11 checkpoint](../2026-12-11/checkpoint.json) supplies the empty-catalog comparison population.

The [definition index](definition-replay.tsv) lists 1,021 source locations. Each row gives the body representation, static body check with an empty catalog, declaration or inline compiler decision, native SQLSTATE and SQL digest for both spellings. A successful registration establishes agreement on the modeled catalog fields. Invoking that routine can require additional bindings, permissions or dynamic SQL. The [polymorphic call replay](polymorphic-source-calls.json) supplies concrete inputs for a subset of these declarations and retains both native observations for each of the 62 certified calls. These inputs overlap the index.

The [production pairs](production-pairs.json) and [raw actions](native-raw-actions.json) record separate parser populations. Raw acceptance and typed representation leave static validity as a separate question. The whole-source replay still has 21,014 unsupported results under the empty catalog.

## Local verification

The warning-free Lean build, Lean test executable, 4,144 scope comparisons, trust audit and 89 fixture and review checks passed. The trust audit covered 92,680 project declarations and recorded input inventory SHA-256 `e0e5353892c9f30cd2aa663a1289fd5ebc4768359cbd9656d4e7bb4bfcf2086d`.

Of the 241 integration checks, 240 passed in the initial run. The remaining subquery check still expected a positive certificate for `SELECT 'bad' IN (SELECT 1)`. The updated check requires PostgreSQL's `22P02` analysis error and passed on the same binary with the source registry enabled. All 268 application certificates matched PostgreSQL's ordered descriptors on the separate 276-input application replay.
