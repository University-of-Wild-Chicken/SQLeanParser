# Session arrays, collations and calls in SELECT lists

PostgreSQL 16.15 now agrees with the static contract on acceptance for
all 189 queries in the [previous session sample](../2026-12-28-catalog-parameters/session-boundaries.json).
SQLean also decides the last 17 supplied routine contexts in the earlier
85-case sample. These are checks of particular inputs, catalogs and calls.
Full PostgreSQL coverage remains open.

## An inferred parameter

```sql
SELECT current_schemas($1) @> ARRAY['pg_catalog'::name] AS v;
```

The argument of `current_schemas` fixes `$1` to Boolean. Its result and the
array on the right both have type `name[]`. The result column `v` therefore
has type Boolean. The earlier parser rejected this query for lack of a
parameter binding. This fixes case `t5689`, the only changed judgment among
8,967 typed fixture statements. The [comparison](session-boundaries.json)
includes the original and canonical SQL, parameter and field OIDs, and
report digests for this fixture and two neighboring controls.

The [array rules](../../../../SQLean/InitialCatalog/SessionArrays.lean)
cover Boolean, `name`, `bigint`, `integer`, `text` and `oid`. They prove
the type and array descriptor round trips and the uniqueness of an array
type when at least one operand fixes it. A constructor chooses a common
element type. Two concrete operands of the nine stock `anyarray` operators
must already have the same array type. The [parameter rules](../../../../SQLean/InitialCatalog/SessionParameters.lean)
propagate explicit array casts through nested constructors and track
repeated parameters. The session path is restricted to the supported
stock contexts.

## PostgreSQL comparisons

The two starting profiles are a freshly initialized catalog and an
explicit empty table list (`{"tables":[]}`). Each row below gives the
result for **one** profile. Both gave the same counts. The first sample
and the generated queries can overlap.

| Sample | Valid with matching fields | Matching error SQLSTATE | More general error | Total |
|---|---:|---:|---:|---:|
| [Archived queries](session-boundaries.json) | 120 | 60 | 9 | 189 |
| [Systematic operators and constructors](session-arrays.json) | 619 | 853 | 36 | 1,508 |
| [Seeded nested expressions](session-arrays.json) | 796 | 6,595 | 100 | 7,491 |
| [Distinct generated queries](array-transitions.json) | 1,414 | 7,448 | 136 | 8,998 |

One query occurs in both generated sets. The
[array driver](../../../../scripts/check_session_arrays_cli.py) checks
source and canonical forms, including AST equality and static reports.
It makes 17,998 PostgreSQL Parse attempts and describes successful inputs
without executing them. A temporary view supplies field types and
collations for 24 closed expressions because RowDescription omits
collations. The driver also checks the operator and function signatures
in the server catalog. All 3,016 reports with an extra variable in the
schema keep their previous digest.

The [comparison with the prior executable](array-transitions.json)
separates earlier deferrals from corrections to missing parameter errors.
Of the 8,998 distinct generated queries, 1,454 keep their earlier reports.

| Earlier diagnostic | Now valid | Now invalid | Total changed |
|---|---:|---:|---:|
| Unsupported cast type | 24 | 270 | 294 |
| Unsupported function signature | 161 | 1,891 | 2,052 |
| Missing type catalog entry | 26 | 47 | 73 |
| **Previously unsupported** | **211** | **2,208** | **2,419** |
| Previously rejected for missing binding | 853 | 4,272 | 5,125 |

The [archived sample driver](../../../../scripts/check_session_boundaries_cli.py)
resolves 58 previously unsupported nested queries and corrects 84 binding
diagnostics. The other 47 reports stay unchanged in each profile. It
also checks the [previously open query](../2026-12-28-catalog-parameters/parameter-open.json),
three fixtures and 12 multi-column projections. The [nested call rule](../../../../SQLean/InitialCatalog/SessionQueries.lean)
assigns collations `C`, `C` and `default` to the three
`pg_collation_for(current_setting(...))` results. The separate
[statement input audit](additional-comparison.json) verifies ten exact
projection corrections in each profile, with six valid results and four
PostgreSQL errors. The remaining 5,313 typed inputs in that comparison
keep their previous reports, including typed inputs rejected by the raw
PostgreSQL parser.

**Declared parameter limits.** With `--param-types`, the contract matches
PostgreSQL's acceptance on all 15 complete vectors. The independent
`--assurance checked` path rejects all 15, including nine valid uses of
`@>` or `<@`. The deliberately incomplete sixteenth vector gets
`parameter_binding` under the contract because the CLI treats its list as
complete. PostgreSQL extended Parse can infer an omitted slot. These
controls stay separate from the inference counts.

## Calls with a supplied routine registry

The [target list rule](../../../../SQLean/RoutineContract/TargetList.lean)
binds each call and checks argument errors before body failures.
A strict routine can skip a null input independently of another call
in the same list. Repeated body errors are accepted as a definite
failure only for identical expressions with the same missing-relation
diagnostic. Other ambiguous failure orders stay outside that rule.

The [invocation comparison](visible-invocation.json) preserves 68 earlier
decisions and resolves the other 17 cases from 29 declarations. Twelve
use packed variadic arguments, two use PL/pgSQL calls, two repeat the
same body failure and one mixes named and positional calls. Six extra
cases test argument types, null handling and error precedence. For each
spelling, 82 calls succeeded and nine failed on PostgreSQL (four
`42883`, two `42804` and three `42P01`). The driver executes only the
reviewed routine fixtures in a private cluster.

The rule assumes stock lookup first and a complete supplied registry
with the unrelated helpers installed. It makes no general guarantee about
runtime evaluation order. PL/pgSQL creation can still require a separate
catalog judgment even when a supplied call has a decision. Fourteen
boundary controls and 182 checks with extra context preserve the limits
of this rule.

## Statement and body replay

These are independent outer statement occurrences. The five inventories
have disjoint script digests. Statements can overlap the targeted samples
above. The two runs of each inventory agreed exactly.

| Inventory | Fresh valid / invalid | Explicit empty valid / invalid |
|---|---:|---:|
| [Main 11,026](literal-contexts.json) | 4,605 / 6,421 | 5,180 / 5,846 |
| [Follow-up 104](additional-literals.json) | 47 / 57 | 35 / 69 |
| [Session 37](session-literals.json) | 23 / 14 | 20 / 17 |
| [Parameters 18](parameter-literals.json) | 8 / 10 | 3 / 15 |
| [New driver literals 11](array-literals.json) | 4 / 7 | 1 / 10 |

The only [change in the earlier inventories](parameter-literals-changes.tsv)
is the three-column collation query. The new inventory includes literal
SQL from test drivers without their setup or supplied routine registries.
Its results can differ from the corresponding test calls.

The main sample retains [146 conditional invocation judgments](invocation-contracts.json)
across [78 occurrences](open-statements.json) without caller inputs.
With the [previous 145 supplied contexts](supplied-invocations.json), the
parser retains 138 successful and seven failing judgments and 116
separately reported valid registrations. Dynamic SQL and polymorphic
calls still depend on their concrete commands, arguments and catalogs.

## Reproduction

Use a PostgreSQL 16.15 installation with matching server headers, the
built SQLean CLI and the Python dependencies used by CI. Set `PG_BIN` to
the PostgreSQL binary directory and `PRIOR` to the parser from the
[previous checkpoint](../2026-12-28-catalog-parameters/verification.json).
The [verification manifest](verification.json) identifies the executable,
source files, reports, drivers and local checks.

```bash
dir=docs/corpus/typed-coverage-v0.37/2026-12-28-session-arrays
for group in session_boundaries session_arrays visible_invocation; do
  python3 "scripts/check_${group}_cli.py" --local-bin "$PG_BIN" \
    --report-json ".lake/${group//_/-}.json"
done
for sample in literal-contexts additional-literals session-literals parameter-literals array-literals; do
  python3 scripts/audit_cli_literal_contexts.py --local-bin "$PG_BIN" \
    --inventory "$dir/$sample.tsv" --prior-binary "$PRIOR" \
    --index ".lake/$sample.tsv" --deferred ".lake/$sample-deferred.tsv" \
    --stages ".lake/$sample-stages.tsv" --changes ".lake/$sample-changes.tsv" \
    --report-json ".lake/$sample.json"
done
python3 scripts/index_open_literal_contexts.py --replay-dir .lake \
  --report-json .lake/open-statements.json --invocations-json .lake/invocation-contracts.json
python3 scripts/audit_supplied_invocations.py --prior-binary "$PRIOR" \
  --report-json .lake/supplied-invocations.json
```

To reproduce the transition counts, compare full static reports on each
source once, preserving the order of the first occurrence. This also
checks that the two report digests match the archived comparison.

```bash
PYTHONPATH=scripts python3 - "$PRIOR" "$dir/array-transitions.json" <<'PY'
import json, sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_session_arrays_cli import queries, nested_queries

sources = list(dict.fromkeys(queries() + nested_queries()))
archive = json.loads(Path(sys.argv[2]).read_text())
with TemporaryDirectory() as tmp:
    for profile, schema in [("fresh", None), ("explicit", {"tables": []})]:
        def reports(binary):
            rows = typed(binary, Path(tmp) / "schema.json", sources, schema)
            return [row["static"] for row in rows]

        before, after = reports(sys.argv[1]), reports(".lake/build/bin/sqlean")
        expected = archive["profiles"][profile]["distinct"]
        assert fingerprint(before) == expected["priorSha256"]
        assert fingerprint(after) == expected["reportsSha256"]
        changes = Counter((x["diagnostic"]["code"], y["status"])
                          for x, y in zip(before, after, strict=True) if x != y)
        assert changes == {(reason, status): count
                           for reason, group in expected["changes"].items()
                           for status, count in group.items()}
        print(profile, changes)
PY
```
