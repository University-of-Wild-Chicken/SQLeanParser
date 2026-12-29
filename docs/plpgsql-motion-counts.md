# PL/pgSQL cursor counts

```sql
CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$
DECLARE
    c CURSOR FOR VALUES (10), (20);
    n int;
BEGIN
    OPEN c;
    MOVE abs(-1) FROM c;
    FETCH c INTO n;
    CLOSE c;
    RETURN n;
END
$$;
```

Calling `p()` returns 20. The count skips the first row. The default
direction for `MOVE abs(-1) FROM c` is forward, so the typed tree
contains the same expression as `MOVE FORWARD abs(-1) FROM c`.
The renderer writes the direction explicitly. The shorthand also works
with `IN` in place of `FROM`.

## Parsing and checking

PostgreSQL's [read_fetch_direction](../fixtures/plpgsql_grammar/pl_gram.y)
treats a leading PL/pgSQL variable as a cursor when the direction is
omitted. Declaring an integer named `abs` in the example makes creation
fail with SQLSTATE `42804`. Writing `MOVE FORWARD abs(-1) FROM c` makes
the call unambiguous. [The parser](../SQLean/AdvancedParser.lean) tracks
visible names across declarations, routine parameters, loop variables
and handlers. Leaving the scope of a declaration restores the previous
interpretation.

The count ends at a top-level `FROM` or `IN`. A quoted identifier,
string or comment cannot end a count. In
`MOVE CASE WHEN (1 IN (1,2)) THEN 1 ELSE 0 END FROM c` the inner
parentheses matter. Removing them makes the first `IN` terminate the
count early and PostgreSQL rejects the incomplete expression.

The [creation checker](../SQLean/PostgresScript/PLDefinition.lean)
checks the count as a PL/pgSQL expression. The [body contract](../SQLean/PLpgSQL/Spec.lean)
requires `MotionValid.many` with a count satisfying `ValueFits` for
nullable `int32`. The [checker](../SQLean/PLpgSQL/Checker.lean) rejects
counted `FETCH` with `plpgsql_cursor_multifetch`, even if the count
evaluates to one. PostgreSQL rejects the definition with `0A000`.
Portal state and expression evaluation remain [execution conditions](plpgsql-cursors.md).

## Paired checks

The [regression script](../scripts/check_plpgsql_motion_counts_cli.py)
includes the original [seven probes](corpus/typed-coverage-v0.37/2026-12-23-object-removal/new-pl-probe.json).
It checks grammar evidence, typed trees, canonical round trips and
registration and body results under an empty application catalog and
routine registry with creation rights in `public`. It pins the SQL,
canonical forms and AST digests before launching an isolated PostgreSQL
16.15 instance. An ordinary role creates and invokes accepted functions
in rolled-back transactions, checking the returned values. The same
test runs on every available canonical form.

```sh
python3 scripts/check_plpgsql_motion_counts_cli.py \
  --binary .lake/build/bin/sqlean --local-bin /path/to/pg16/bin
```

Use `--baseline` with the previous executable and `--report-json PATH`
to save either run. The 67 cases are a targeted sample.

| Among 44 definitions PostgreSQL accepts | Previous | Current |
| --- | ---: | ---: |
| Typed tree and valid body | 15 | 44 |
| Valid registration | 7 | 43 |
| Typed tree with registration deferred | 8 | 1 |
| Typed tree unavailable | 29 | 0 |

The other 23 definitions exercise 16 cursor type errors, two incomplete
count expressions and five multi-row `FETCH` errors. Only the five
`FETCH` errors have typed trees and static rejections in the current
sample. The other 18 remain untyped.

The procedural `CASE` arm still defers registration in this profile.
Both [label-qualified cursor](labelled-cursors.md) cases register successfully.

For a qualified count, the kind of a local declaration matters.
In the example, replace the `MOVE` with the following block.

```sql
DECLARE pg_catalog int;
BEGIN
    MOVE pg_catalog.abs(-1) FROM c;
END;
```

PostgreSQL still resolves the qualified function and returns 20. Changing
the declaration to `pg_catalog record` makes it interpret the dotted
name as a record field and reject creation with `42804`. Both forms
are preserved as controls. The parser follows
[`plpgsql_ns_lookup`](../fixtures/plpgsql_grammar/compiler/pl_funcs.c)
for known scalar declarations. Types whose composite status depends on
the catalog still require additional information.
