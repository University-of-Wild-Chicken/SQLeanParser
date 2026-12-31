# Application routines on system columns

SQLean resolves **16,190 previously unsupported static checks** in
this PostgreSQL 16.15 replay. The first 1,792 come from the
[earlier application survey](../2026-12-29-system-arguments/system-applications.json).
The [same survey on the new parser](system-applications.json) has no
deferrals. The [14 open controls](../2026-12-29-system-arguments/visible-system-row-calls.json)
also have matching decisions. They are included once in the overload
and shadowing row below.

| Inputs | Contexts | Newly valid | Newly invalid | Unchanged |
| --- | ---: | ---: | ---: | ---: |
| [Application survey](visible-system-applications.json) | 2,520 | 896 | 896 | 728 |
| [Competition with stock calls and casts](visible-system-competition.json) | 13,048 | 8,660 | 2,948 | 1,440 |
| [Overloads and shadowing](visible-system-overloads.json) | 1,166 | 498 | 636 | 32 |
| [SQL and PL/pgSQL bodies](visible-system-application-bodies.json) | 1,260 | 954 | 306 | 0 |
| [Surrounding expressions](visible-system-application-expressions.json) | 396 | 313 | 83 | 0 |
| **Total** | **18,390** | **11,321** | **4,869** | **2,200** |

The new rejections comprise 2,649 ambiguous calls (`42725`), 1,593 missing
overloads (`42883`), 572 wrong object kinds (`42809`), 54 grouping errors
(`42803`) and one type mismatch (`42804`). The [inventory](population.json)
counts 1,118 SQL texts. A context includes the text, tables, installed
declarations and effective search path. Original and canonical spellings
share one context. The five row call replays together cover 161,495
distinct contexts on 84,704 texts. Of these, 155,973 became decidable
and 5,522 retained earlier decisions. These totals describe finite
catalog experiments. They do not measure the percentage of PostgreSQL
syntax covered. The [empty table catalog replay](supplied-statements.json)
preserves all 37,385 decisions on accepted upstream statements.

## How lookup works

The [registry decoder](../../../../SQLean/VisibleScalar/Lookup.lean)
retains installed input type OIDs, including array inputs before expansion.
It keeps types such as `cid` and `anyelement` available to the
[system column rule](../../../../SQLean/VisibleScalar/SystemCall.lean)
without treating them as ordinary scalar declarations. The
[expression checker](../../../../SQLean/VisibleScalar/Composition.lean)
checks that enclosing calls cannot skip these signatures.

* Omitted defaults and variadic expansion determine the effective
  signature. If two declarations have the same effective input, the
  earlier usable schema wins. Within a schema a fixed declaration beats
  an expanded variadic one. A tie between `f(tid)` and
  `f(tid, integer DEFAULT 1)` on `f(m.ctid)` gives `42725`.
* An exact routine can outrank a type-name cast. In `text(m.ctid)`,
  a visible application function declared as `public.text(tid)` wins.
  An earlier composite type named `text` can instead hide the stock
  cast. Qualifying the callee as `pg_catalog.text` bypasses both.
* A qualified application name searches only that schema. The effective
  search path lists usable schemas. Outside the path a registered object
  must witness schema existence. An extra control supplies neither kind
  of evidence. With the same registry, PostgreSQL gives `42883` if the
  schema exists and `3F000` if it does not. SQLean defers this case.
* A function with an `anyelement` input and an `anyarray` result returns
  `tid[]` on `m.ctid` and `xid[]` on `m.xmin`. The CLI records the formal
  input, declared result and instantiated result OIDs in
  `visibleSystemCalls`. For an application routine it also records the
  declared input vector and omitted defaults. An ambiguous call instead
  reports the competing input OIDs in `visibleAmbiguity`.

## Native evidence and limits

The comparison checks each spelling against PostgreSQL. It inspects
stored views for selected routine OIDs in the application and overload
surveys. The competition driver uses 466 query texts across 14 signatures
and two paths. Its application functions return `date`, which distinguishes
them from every stock result in that sample. It samples direct assurance
checks across outcomes. The other four drivers check both CLI assurance
tiers for every spelling.

The body driver exercises nine forms of 140 call contexts. It checks
SQL registration and distinguishes PL/pgSQL creation from first use on
an empty table. Inline blocks run in transactions that roll back.
The registry assumes installed routines, ordinary tables, stock types
and casts, and no inheritance. The analysis addresses static binding
and types. Privileges and the effects of executing the selected
application function remain external.

The [expression report](visible-system-application-expressions.json)
tracks **18 separate explicit grouping controls** outside the table.
PostgreSQL accepts each query, including
`SELECT sys_score(m.ctid) AS v FROM public.measurements AS m GROUP BY sys_score(m.ctid)`.
The contract still defers these cases. An executable rejection without a
derivation is excluded from the decision counts.

A [broader grouping survey](system-grouping.json) includes those same 18
controls. Across 174 SQL texts, ten application signatures and two paths,
SQLean defers all 3,480 contexts. PostgreSQL accepts 792 and rejects 2,688.
The survey tracks remaining work separately from the totals above.

## Reproduction

The [verification record](verification.json) identifies the local
executables, source inventory and checked reports. From the repository
root, with psycopg installed and `PG_BIN` pointing to PostgreSQL 16.15,
run the following commands. Each of the five drivers also accepts
`--prior-binary` to replay the recorded predecessor directly.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
for name in visible_system_applications visible_system_competition visible_system_overloads \
            visible_system_application_bodies visible_system_application_expressions
do
  python3 "scripts/check_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/${name//_/-}.json"
done
python3 scripts/check_visible_system_application_population.py --reports "$reports" \
  --report-json "$reports/population.json"
python3 scripts/audit_visible_system_applications.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-applications.json"
python3 scripts/check_visible_system_row_calls_cli.py --local-bin "$PG_BIN" \
  --report-json "$reports/visible-system-row-calls.json"
python3 scripts/audit_visible_system_grouping.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-grouping.json"
```
