# Resolving variadic arguments, defaults and bare NULL on the search path

SQLean now checks **158 previously unsupported cases** from two existing
array and JSON tests. These comprise 67 SELECT queries, 52 SQL bodies,
26 PL/pgSQL routine bodies and 13 DO blocks. PostgreSQL 16.15 accepts all
158 at the tested stage. Both suites supply a complete registry of
installed application signatures alongside the built-in catalog.

## Why the VARIADIC marker matters

The [example registry](example.json) contains a fixed function taking
`(jsonb, text[])` and a variadic function taking `(jsonb, VARIADIC varchar[])`.
Both return an integer. PostgreSQL's built-in `jsonb_delete` has a
`VARIADIC text[]` overload returning JSONB. Try these two queries from
the repository root.

```sh
schema=docs/corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/example.json
echo "SELECT jsonb_delete('{}'::jsonb, ARRAY['a']) AS v" |
  .lake/build/bin/sqlean --schema "$schema" --assurance contract
echo "SELECT jsonb_delete('{}'::jsonb, VARIADIC ARRAY['a']) AS v" |
  .lake/build/bin/sqlean --schema "$schema" --assurance contract
```

| Supplied search path | Ordinary array | Explicit VARIADIC array |
| --- | --- | --- |
| `["public"]` | `public` returns integer | `pg_catalog` returns JSONB |
| `["public", "pg_catalog"]` | `public` returns integer | `public` returns integer |

Without the marker, the built-in expects individual text keys at that
position. The fixed application declaration accepts the array directly.
With the marker, the built-in accepts the array as a single argument.
Both exact candidates now have the same input types, so their order
on the effective path decides the result. Omitting `pg_catalog` places
it first.

## Existing array and JSON checks

The unit of comparison is a source statement in a catalog context at
the specified query or body stage. A canonical rendering is a second
check of the same case. The two direct assurance levels are checked
against the typed script report.

| Original test | Cases | Newly decided queries | Newly decided bodies | Prior decisions retained |
| --- | ---: | ---: | ---: | ---: |
| [JSON deletion and extraction](json-key-calls.json) | 207 | 43 | 49 | 115 |
| [Array and JSON transformations](array-json-bodies.json) | 102 | 24 | 42 | 36 |
| Total | 309 | 67 | 91 | 151 |

In the first row, 51 newly decided cases select a variadic declaration
with the marker, 15 expand a variadic parameter and 26 select a fixed
declaration. The second row includes calls inside scalar subqueries
and arithmetic on the returned value. Across both sets the parser
retains all 151 earlier results, including two `42883` errors.
The [array checker](../../../../scripts/array_json_overloads.py) and
[JSON checker](../../../../scripts/json_delete_overloads.py) verify
the earlier reports, function identities, source and canonical syntax,
618 typed reports and 1,236 direct assurance reports.

Each of seven body forms contributes 13 new cases. The SQL forms are
quoted functions, direct RETURN, quoted procedures and procedures with
BEGIN ATOMIC. PL/pgSQL covers RETURN, PERFORM and inline DO blocks.
The [body proof](../../../../SQLean/VisibleScalar/Body.lean) connects
the source to the projected expression and checks assignment where
required. PL/pgSQL routine registration is a separate judgment. With
only an installed signature inventory the 26 routine bodies are valid
and registration retains `plpgsql.creation_catalog`. Inline compilation
is also tracked separately.

## Search path, defaults and ambiguity

The [three-schema test](visible-variadic.json) checks 29 calls against
20 declarations in eight path orders, including 100 positional arguments.
The [driver](../../../../scripts/check_visible_variadic_cli.py)
checks the selected function OID, result type and collation using a
temporary view. It also reverses the input declarations and requires
identical reports. The 232 contexts include 216 valid calls and 16
ambiguities (`42725`). The earlier binary deferred 208, returned an
incorrect type for nine `make_interval` calls and gave the same output
descriptors for the remaining 15. The new parser preserves the non-null
result of the stock function when all actual and defaulted inputs
are non-null.

[Earlier path controls](visible-scalar-paths.json) retain all 128
previous decisions. Three of the eight earlier guard cases now resolve.
Two use a supplied default or variadic expansion. In the third,
`abs(NULL)` selects the preferred numeric type `double precision`
(stock OID 1395) even when `public.abs(integer)` appears first. Five
controls remain deferred, including a non-null string argument.

## Bare NULL in competing signatures

Both the previous checkpoint (`3c687bba`) and the
[intermediate build](unknown-before.json) with variadic and default
support (`35febbfa`) deferred every call in the
[ordered comparison](unknown-before.tsv) with `function_signature`.
The [new test](visible-unknown.json) checks 7,138 distinct queries under
two paths. It compares the source and canonical SQL with PostgreSQL
16.15 in both paths. Each path has 6,944 successful bindings and 194
ambiguous calls (`42725`). The two paths give **14,276 new decisions**.
These are generated call contexts, separate from the upstream replay.

| Bare NULL arguments | Distinct queries | Accepted per path | Ambiguous per path |
| ---: | ---: | ---: | ---: |
| 1 | 3,550 | 3,510 | 40 |
| 2 | 2,192 | 2,114 | 78 |
| 3 | 802 | 750 | 52 |
| 4 | 400 | 378 | 22 |
| 5 | 152 | 150 | 2 |
| 6 | 38 | 38 | 0 |
| 7 | 4 | 4 | 0 |

The [generator](../../../../scripts/audit_visible_unknown_calls.py)
starts from 989 concrete built-in signatures. For each name it installs
a matching set of application functions with different result types.
It replaces every nonempty subset of argument casts with bare `NULL`,
tries ordinary and explicit `VARIADIC` notation and deduplicates SQL
strings. This yields calls to 774 names. The test compares the chosen
schema, declared input OIDs, stock OID when present, result descriptor
and collation with a temporary view's analyzed expression. It also
compares the parsed AST and canonical SQL with the prior binary.

A [separate test](../../../../scripts/visible_unknown_bodies.py) varies
the competing input types. Its 80 previously deferred cases comprise
10 SELECT queries, 40 SQL bodies, 20 PL/pgSQL routine bodies and 10 DO
blocks. For example, `mod(1, NULL)` selects the stock integer overload
over an application declaration accepting `(integer, boolean)`. The
second argument has conflicting categories, so the known integer
supplies the final inference. For `length(NULL)` the selected schema
changes with the path even though both functions return integer.
The result is recorded under `bodyComparison` in the same report.
Routine installation and body checking remain separate judgments.

### What the NULL rule proves

The [inventory](visible-candidates.json) compares 1,063 rows of
`pg_proc` against the pinned catalog. It closes 864 combinations of
name and arity across 808 names. Alongside 989 concrete signatures,
67 wider input vectors participate in ranking. In four unary families
six polymorphic competitors lose to `text` for an unknown argument.
The two-argument polymorphic `width_bucket` remains outside this rule.

The [Lean ranking proof](../../../../SQLean/VisibleScalar/Ranking.lean)
requires an exact match at every known position before considering
unknowns. It compares distinct effective input vectors across schemas.
Each unknown position sees the same shortlist. A string category wins
when available. Otherwise the candidates must agree on a category to
apply its preferred type. When necessary, the checker tries the common
type of the known arguments. Every surviving vector comes from the
candidate list and matches every known argument exactly.

A unique vector passes to the ordinary path lookup. If distinct vectors
remain tied, `visibleAmbiguity.candidateInputs` lists them and
`candidates` gives their count. No routine OID is asserted for a tie.

## Generated catalog checks

The [inventory](visible-routine-inventory.json) verifies 195 declarations
across 175 names against the pinned PostgreSQL 16.15 server and source
catalog. The [generator](../../../../scripts/generate_postgresql_visible_routines.py)
reads both bootstrap declarations and installation-time replacements.
It records 39 concrete signatures, including five variadic and 19
defaulted declarations. Each of the other 156 has a required
polymorphic argument, which precludes an exact match on a vector of
concrete argument OIDs. A polymorphic declaration may still win if
there is no exact match.

The [catalog test](visible-additional.json) installs competing concrete
signatures and checks 388 calls under each of two search paths. The
[driver](../../../../scripts/check_visible_additional_cli.py) reads the
function OID from PostgreSQL's rewrite rule and compares output types
and collations on both spellings. Changing the path changes the winner
for 74 calls. A concrete application signature wins on both paths for
the other 314.

| Prior result | Implicit catalog first | Public first |
| --- | ---: | ---: |
| Previously unsupported | 331 | 331 |
| False rejection corrected | 9 | 9 |
| Return type corrected | 15 | 32 |
| Earlier binding or descriptor retained | 33 | 16 |
| Valid after this change | 388 | 388 |

These comparisons use separate populations. Their counts are not additive.

## Scope of the certificate

The [lookup proof](../../../../SQLean/VisibleScalar/Lookup.lean)
checks each effective input vector against the argument OIDs, taking
account of omitted trailing defaults and repeated variadic elements.
It excludes an earlier exact match and retains every tied declaration
in the winning group. Within a schema, a non-expanded match takes
precedence over an expanded one. A unique choice yields a declaration.
Two distinct declared argument vectors in the same winning group yield
`visibleAmbiguity` without a selected routine.

The [expression proof](../../../../SQLean/VisibleScalar/Checker.lean)
checks argument types, collations and the surrounding projection.
`visibleRoutine.inputs` records the declared types. A variadic
declaration also reports its element type and expansion count. A count
of zero means no expansion. `omittedDefaults` counts omitted positions
when defaults were used.

This rule assumes an empty table list, a complete registry of installed
signatures, an effective routine search path and stock types, operators,
casts and collations. Positional arguments can include bare NULL for
the closed arities above. It can defer when every candidate needs an
implicit conversion at a known position, or when a wider comparison
type wins without a supported result signature. Caller-dependent execution,
privileges, several competing calls in one expression and named argument
binding remain outside this rule.

## Reproducing the remaining gaps

These [seven controls](boundaries.json) include the full application
registry for each query, the canonical SQL, both parser judgments and the
PostgreSQL result. The following four still return `function_signature`.
The application function in each example returns boolean. The search
path places `public` before `pg_catalog`.

| Expression | Supplied signature | Result type or SQLSTATE | Function OID | Missing step |
| --- | --- | --- | ---: | --- |
| `abs('1')` | `abs(integer)` | `double precision` | 1395 | Non-null literal conversion |
| `pg_get_viewdef(NULL, 1)` | `pg_get_viewdef(boolean)` | `text` | 3159 | Certify a comparison-only winner |
| `power(1::smallint, NULL)` | `power(boolean, boolean)` | `double precision` | 1368 | Implicit cast on a known input |
| `abs(1) + abs(2)` | `abs(integer)` | `42883` | — | Analyze two calls and their operator |

The checker now decides `abs(NULL)`, `gcd(NULL, NULL)`
and `gcd(NULL, VARIADIC NULL)`. The latter two use an application
declaration with a variadic text array. The ordinary call expands
the array. The explicit marker prevents that expansion, leaving
an ambiguous stock call.

## Verification

Run the [NULL replay](../../../../scripts/check_visible_unknown_cli.py)
from the repository root with the built parser, the test Python environment
and the pinned PostgreSQL 16.15 binaries. Set `PG_BIN` to the directory
containing `postgres` and `initdb`. The replay creates a temporary cluster.

```sh
python3 scripts/generate_postgresql_visible_candidates.py --check --local-bin "$PG_BIN"
python3 scripts/check_visible_unknown_cli.py --binary .lake/build/bin/sqlean \
  --local-bin "$PG_BIN" --report-json .lake/visible-unknown.json \
  --index .lake/visible-unknown.tsv
```

The [upstream replay](supplied-statements.json) with an explicit empty
table list and no application declarations retains the prior decisions
on all 37,385 PostgreSQL-accepted SQL slices. The [verification record](verification.json)
identifies the binary, source changes and local regression evidence.
