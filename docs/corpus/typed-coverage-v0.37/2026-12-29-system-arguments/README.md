# System columns as routine arguments

The PostgreSQL 16.15 replay resolves **30,178 previously unsupported
contexts**. It includes all 11,198 calls left open by the
[preceding survey](../2026-12-29-row-projections/visible-system-row-calls.json).
All 8,276 existing decisions in this sample still agree with the earlier
executable.

| Inputs | Contexts | Newly valid | Newly invalid | Unchanged |
| --- | ---: | ---: | ---: | ---: |
| [Routine names on `ctid`, `xmin`, `cmin`](visible-system-row-calls.json) | 16,164 | 216 | 10,982 | 4,966 |
| [Additional type names on the same columns](visible-system-row-calls.json) | 2,460 | 4 | 2,456 | 0 |
| [All names on `xmax` and `cmax`](visible-system-siblings.json) | 12,416 | 146 | 8,960 | 3,310 |
| [All names on `tableoid`](visible-tableoid-calls.json) | 6,208 | 458 | 5,750 | 0 |
| [SQL and PL/pgSQL bodies](visible-system-call-bodies.json) | 1,044 | 684 | 360 | 0 |
| [Collation controls](visible-system-call-bodies.json) | 12 | 12 | 0 | 0 |
| [Surrounding expressions](visible-system-expressions.json) | 150 | 102 | 48 | 0 |
| **Total** | **38,454** | **1,622** | **28,556** | **8,276** |

The 37,248 direct calls use each of the six system columns with every
stock routine or type name, both unqualified and qualified by `pg_catalog`.
Of the 465 type names, 55 also name routines. The other
[410 type names](system-type-names.json) bring the 2,694 routine names
to 3,104 distinct names. The new errors comprise 28,250 missing routines
(`42883`), 276 wrong object kinds (`42809`), 24 grouping errors
(`42803`) and six type mismatches (`42804`).

The [inventory](population.json) counts each SQL text with its supplied
tables, installed signatures and effective search path once. Each original
and canonical pair represents one context. The first 16,164 contexts
also occur in the [previous inventory](../2026-12-29-row-projections/population.json).
Across the four row call replays, 83,592 distinct texts give 143,105
contexts, of which 139,783 became decidable and 3,322 kept existing
decisions. These counts describe finite samples. The separate
[empty table catalog replay](supplied-statements.json) preserves all
37,385 upstream decisions.

## What the checker establishes

* For `SELECT age(xmin) FROM public.measurements AS xmin`, column
  lookup finds the hidden `xid` attribute before the table alias.
  The [binding proof](../../../../SQLean/VisibleScalar/SystemCall.lean)
  checks the effective unary signatures, selection from the stock
  inventory and result substitution. The CLI records successful
  bindings in `visibleSystemCalls` and missing signatures in
  `visibleMissing`.
* The [tid, xid and cid inventory](system-stock.json) has no outgoing
  implicit casts from these input types. The [OID inventory](oid-stock.json)
  accounts for eleven implicit binary conversions to catalog aliases.
  A call written as `int4(tableoid)` can use an assignment cast. A
  routine expecting an integer cannot use that cast implicitly.
* The checker substitutes the attribute's actual type into polymorphic
  results such as `array_agg(m.ctid)`, which returns `tid[]`. It also
  checks the placement of aggregates, grouping, filters, ordering and
  nested calls. In the collation controls `name(ctid)::text` keeps
  the C collation while `text(ctid)::text` uses the default collation.

The drivers compare PostgreSQL parse and describe results for both
spellings and inspect stored views for successful bindings where possible.
They do not execute the stock routine inventory. The body tests use
116 queries in each of nine forms. SQL definitions are checked at
registration. PL/pgSQL definitions are checked both at registration
and on first use against an empty table. Inline blocks run in a
transaction that rolls back. Every body, collation control and surrounding
expression also runs directly at both assurance tiers.

## Limits

The stock tests assume ordinary tables without inheritance, the supplied
routine registry and PostgreSQL's built-in types and casts. The
[45 additional controls](visible-system-row-calls.json) are outside the
table above. They check alias precedence, qualified columns, competing
routines and type shadowing. Of these, 31 receive decisions and 14 remain
unsupported. Eight involve application signatures or schema qualification.
Six involve a function or composite type named `text` or `tid` that can
change the meaning of a cast written as a call.

A separate [application overload survey](system-applications.json) uses
126 queries under ten sets of installed signatures and two search paths.
It compares result types or SQLSTATEs for 728 decisions. Of the 1,792
deferred cases, PostgreSQL accepts 896, rejects 856 with `42883` and
rejects 40 ambiguous calls with `42725`. This survey measures outstanding
work and contributes no decisions to the replay totals.

## Reproduction

The [verification record](verification.json) identifies the local build,
checked inputs and reports. Set `PG_BIN` to the PostgreSQL 16.15 binary
directory. Run from the repository root with psycopg installed. The five
query and body drivers also accept `--prior-binary` for a direct comparison
with the recorded predecessor.

```bash
lake -KwarningAsError=true build sqlean
reports=$(mktemp -d)
cp docs/corpus/typed-coverage-v0.37/2026-12-29-system-arguments/system-type-names.json "$reports/"
for name in system oid
do
  python3 "scripts/generate_postgresql_${name}_stock.py" --check --local-bin "$PG_BIN" \
    --report-json "$reports/$name-stock.json"
done
for name in visible_system_row_calls visible_system_siblings visible_system_call_bodies visible_system_expressions
do
  python3 "scripts/check_${name}_cli.py" --local-bin "$PG_BIN" \
    --report-json "$reports/${name//_/-}.json"
done
python3 scripts/audit_visible_tableoid_calls.py --local-bin "$PG_BIN" \
  --report-json "$reports/visible-tableoid-calls.json"
python3 scripts/check_visible_system_argument_population.py --reports "$reports" \
  --report-json "$reports/population.json"
python3 scripts/audit_visible_system_applications.py --local-bin "$PG_BIN" \
  --report-json "$reports/system-applications.json"
```
