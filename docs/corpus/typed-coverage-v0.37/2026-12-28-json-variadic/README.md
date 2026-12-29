# JSON keys, VARIADIC and array result types in PostgreSQL 16.15

The [paired replay](transitions.json) covers 5,544 distinct programs.
In this sample the parser now decides every previously unsupported
statement and PL/pgSQL body in both stock catalog profiles. The table
counts each program once per profile, even when it belongs to several
test suites. Source and canonical SQL have identical outcomes.

| Catalog | Previously deferred check | Valid | Invalid | Total |
| --- | --- | ---: | ---: | ---: |
| Fresh | Statement, including SQL routines and DO | 1,823 | 749 | 2,572 |
| Fresh | PL/pgSQL function or procedure body | 614 | 250 | 864 |
| **Fresh** | **Combined** | **2,437** | **999** | **3,436** |
| Explicit empty schema | Statement, including SQL routines and DO | 1,821 | 749 | 2,570 |
| Explicit empty schema | PL/pgSQL function or procedure body | 614 | 250 | 864 |
| **Explicit empty schema** | **Combined** | **2,435** | **999** | **3,434** |

In each profile, PostgreSQL rejected 799 calls with `42883`, 184 with
`22P02` and 16 with `42804` at the applicable stage. The previous
parser already accepted two extra `array_append` queries under
`{"tables":[]}` using stock catalog assumptions. Both now have direct
evidence and a non-null result. Each profile retains 2,086 identical
reports, 20 verdicts with changed evidence, and two valid projections
with corrected types. The paired replay checks the typed AST and
canonical printing against the prior executable.

## Which overload applies?

The [552-program utility screen](json-key-calls.json) resolves all
[38 earlier deferrals](../2026-12-28-array-json/json-utilities.json).
Thirty succeed and eight fail with `42883`. The remaining 514 stay
valid. The driver checks seven signatures against `pg_proc`.

| Second argument to `jsonb_delete` | PostgreSQL resolution |
| --- | --- |
| `'a'` | One text key, OID 3302 |
| `0` | Integer index, OID 3303 |
| `'a','b'` | Expanded text keys, OID 3343 |
| `ARRAY['a','b']` | No matching overload, SQLSTATE `42883` |
| `VARIADIC ARRAY['a','b']` | Packed text keys, OID 3343 |
| `VARIADIC '{a,b}'` | One text key, OID 3302 |

The VARIADIC keyword suppresses expansion. Fixed signatures remain
eligible, so an untyped string that looks like an array can still be
a single key. The four JSON and JSONB path functions accept separate
keys or one packed array. The document counts toward PostgreSQL's
100-argument limit. Supplying 100 separate keys produces `54023`.
Packing those keys into an array succeeds.

[Integer-width checks](../../../../scripts/json_delete_widths.py)
exercise 155 contexts per spelling, including parameters, columns and
nested expressions. PostgreSQL accepts 93 and rejects 62 with `42883`.
The parser distinguishes an integer index from a bigint even if the
bigint's value fits in 32 bits. [Lookup controls](../../../../scripts/json_delete_overloads.py)
cover 74 query and 133 body contexts. If a visible caller declaration
could change the selected function, an unqualified call may still
require the caller's catalog.

## Queries and routine bodies

Each expression appears in SELECT, two forms of SQL function, two
forms of SQL procedure, a PL/pgSQL function, a PL/pgSQL procedure and
DO. The native checks distinguish query preparation and result types,
routine registration, first invocation and DO execution. In particular,
a PL/pgSQL routine can register before PostgreSQL analyzes an embedded
expression. All 864 new body decisions preserve registration.

| Suite | Programs | Shared with earlier rows | Native routine calls per spelling |
| --- | ---: | ---: | ---: |
| [Utility screen](json-key-calls.json) | 552 | 0 | 410 |
| [JSONB deletion](json-delete-bodies.json) | 808 | 40 | 466 |
| [JSON and JSONB path extraction](json-extract-bodies.json) | 1,728 | 96 | 880 |
| [Fixed array and JSON signatures](fixed-variadic.json) | 2,080 | 0 | 1,472 |
| [Array promotion](array-promotion.json) | 512 | 0 | 384 |

Eight deletion expressions pass static checks and fail during execution.
Seven report `22023` and one reports `2202E`. Four path expressions
fail during execution with `22P05`. These runtime failures are recorded
separately from the static verdicts.

The fixed-signature suite checks 33 declarations under 27 stock names.
PostgreSQL can select those declarations even with an explicit VARIADIC
marker. The array suite checks 16 input pairs in both argument orders,
with and without the marker. In `array_prepend`, the scalar comes first
when choosing a common element type. For example,
`array_prepend('b'::text, ARRAY['a'::varchar])` returns `text[]`.
Exchanging the casts produces `varchar[]`. The previous parser had
these two descriptors reversed.

## Regression checks and remaining work

The [catalog replay](catalog-comparison.json) retains all 2,801 verdicts.
The [literal inventory](literal-contexts.json) retains all 11,026
statement verdicts. Four catalog reports and three literal reports per
profile change evidence. The [reviewed SQL](array-json-evidence.json)
and [report changes](literal-contexts-changes.tsv) identify the exact
cases. The [additional inventory](additional-comparison.json) includes
5,326 typed programs per profile. Of these, 5,325 reports are unchanged.
One nested `array_append` query now gets a direct `42883` rejection
for its integer array and boolean element. Both assurance modes
identify the inner error before looking up the outer function. The
same query appears in the literal inventory.

The 37,385 PostgreSQL-accepted inputs in the vendored SQL corpus keep
their previous verdicts. In the fresh catalog 9,570 are valid and 27,815
are invalid. The [explicit empty schema](supplied-statements.json) gives
15,881 valid and 21,504 invalid verdicts on the same inputs. These counts
depend on the available catalog and describe this corpus only.

A [separate screen](fixed-scalar-screen.json) checks 24 fixed text
and numeric functions in the same eight contexts. PostgreSQL accepts
all 384 programs. The parser accepts the 192 ordinary calls and defers
the 192 with an explicit VARIADIC marker in both profiles. These are
24 qualified expressions, each checked in eight contexts. The open
checks comprise 144 statements and 48 PL/pgSQL bodies. For example,
`SELECT pg_catalog.lower(VARIADIC 'ABC'::text) AS v` still needs a
static rule. This screen compares query descriptors,
registration and invocation outcomes. It counts programs separately
from the 5,544-program replay.
The [literal inventory](literal-contexts.json) also has 78 obligations
across later stages that depend on caller context.

## Reproduction

The [verification record](verification.json) identifies the local
executables, PostgreSQL source revision, tests and reports. Set
`PG_BIN` to the PostgreSQL 16.15 binary directory and `PRIOR` to
the previous parser with the recorded digest. Run from the repository
root with the new parser installed at `.lake/build/bin/sqlean`.

```sh
python3 scripts/check_json_key_calls_cli.py --local-bin "$PG_BIN"
python3 scripts/check_json_delete_bodies_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/check_json_extract_bodies_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/check_fixed_variadic_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/check_array_promotion_cli.py --local-bin "$PG_BIN" --prior-binary "$PRIOR"
python3 scripts/audit_json_key_transitions.py --prior-binary "$PRIOR" --report-json /tmp/json-key-transitions.json
python3 scripts/audit_fixed_scalar_calls.py --local-bin "$PG_BIN"
```
