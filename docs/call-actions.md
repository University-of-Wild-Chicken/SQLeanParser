# Conditional SELECT calls and relation inputs

A function name alone leaves the output type open. Consider these three
statements in a compact catalog with no user tables.

```sql
SELECT plus_two(plus_one(5));
SELECT pgstatindex('missing_call_index');
SELECT bt_index_check('missing_call_index');
```

The first needs two installed integer functions. With the indicated
declarations, its row has one nullable `int32` column named `plus_two`.
An earlier schema can supply a different result for the same input
signature. The CLI reports the required binding for each call.

The second needs the `pgstattuple` extension. Its text overload wins over
`regclass` for the unknown string literal. PostgreSQL can analyze the call
and describe a record column before execution touches the index.
The last statement needs `amcheck`, whose one-input overload requires
`regclass`. The string has to resolve to a visible relation during
analysis. When the supplied namespace covers that name and it is absent,
the result is `invalid` with `postgresql.42P01`.

## Contract

The `sqlean-pg16-call-actions-v0.1` profile applies after a
`function_signature` deferral and the existing extension projection rule.
It requires `{"tables":[]}` with at most an empty `rawModeVariables` list.
A supplied routine registry, other catalog fields, or nonempty tables keep
their own semantics. The previous `select-application` obligation remains
available as `application`.

The checker accepts a closed SELECT target list with positional,
unqualified calls. It preserves unknown string values while checking
input syntax, checks nested calls before their parents and permits
set-returning functions only at the outermost target. It also handles a
bounded set of casts, arrays, comparisons, IN lists, concatenation and
null tests. The resolver requires one compatible declaration after
handling trailing defaults and the specific text preference above.
Missing declarations, competing candidates, unsupported literals and
unmodeled contexts defer to the existing checks.

Each `staticContract.bindings` entry records the provider, name, actual
types, complete argument signature, defaults available and omitted,
result type and set mode. The contract assumes PostgreSQL 16.15 stock
inputs, casts, operators and collations, with `pg_catalog` then `public`.
Extension rows need the specified providers in `public`. Rows marked
`declared` need matching installed functions in `public`. They come from
reviewed function headers in the pinned source suite. These declarations
are independent catalog assumptions. A fresh database lacks many of them.

Successful decisions expose the ordered output columns and collations.
The nullable flag permits nulls conservatively. For an unresolved simple
`regclass` input the contract identifies the missing name in
`staticContract.missingRelation` and reports no output columns.
The missing-name premise includes any object able to supply that name on
the effective search path, including temporary objects, views, sequences
and indexes. An incomplete namespace can invalidate the conclusion.

The Lean module [CallActions](../SQLean/SelectContract/CallActions.lean)
proves each selected signature belongs to the checked inventory, has
matching arity with defaults and accepts every supplied argument. It
proves uniqueness for the same request, characterizes successful analysis
by exact agreement with each required binding and the computed descriptor,
and excludes analysis for a mismatched binding. For a missing relation,
`Missing.excludes` uses the closed relation lookup and nominal input rules
to contradict the required `regclass` witness. These results concern the
modeled analysis judgment. They give no guarantee about privileges,
routine bodies, embedded strings, evaluated defaults, side effects,
cardinality or runtime errors.

## PostgreSQL differential

Run the [call gate](../scripts/check_call_actions_cli.py) against the
pinned binaries and extension installation.

```sh
python3 scripts/check_call_actions_cli.py --binary .lake/build/bin/sqlean \
  --local-bin /usr/lib/postgresql/16/bin --report-json /tmp/call-actions.json
```

The gate pins the source and canonical forms, typed trees and previous
reports for all 836 compact SELECT statements deferred at this diagnostic
before this rule. Of those, 493 receive a conditional decision here.
The [next resolution step](call-resolution.md) decides a further 170 of
the other 343, leaving 173 deferred. The decisions cover 383 successful
descriptors with 395 columns and 110 missing-name rejections.

In a fresh PostgreSQL 16.15 database, 450 of those 493 statements produce
`42883` and 43 produce `42P01`. In the conditional fixture the gate
installs 15 extensions and creates inert SQL functions from 142 headers,
then checks all 248 signature rows against `pg_proc`. It parses and
describes each reviewed pair without binding or executing the SELECT or
installing the original bodies. A temporary view exposes the server's
resolved function OIDs. An unread inner query retains record and void
targets. For each missing name, the gate creates exactly the identified
temporary relation in a rollback-only transaction and repeats analysis.
This permits comparison of all 545 call sites, including those in
otherwise rejected queries. Both CLI assurance tiers are also exercised
directly on representatives covering all 205 distinct selected signatures.
Controls include shadowing, wrong arity, malformed inputs, qualification,
nested set-returning calls and expanded catalogs.

Use `--baseline` with the prior executable to verify the deferred reports
against the same native observations. The previous required-calls gate
also supports `--before-call-actions` to reproduce its older compact
fallback checks.
