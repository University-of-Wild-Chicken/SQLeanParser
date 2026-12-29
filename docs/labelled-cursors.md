# Cursor names in labelled PL/pgSQL blocks

```sql
CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$
<<src>>
DECLARE
    select CURSOR FOR VALUES (10);
    n int;
BEGIN
    OPEN select;
    FETCH src.select INTO n;
    CLOSE select;
    RETURN n;
END src
$$;
```

PostgreSQL 16.15 accepts this definition and `SELECT p()` returns 10.
The second component of `src.select` names a variable in the block
labelled `src`. The [parser](../SQLean/AdvancedParser.lean) applies
PL/pgSQL's identifier rules after the dot. The SQL keyword `select`
can appear here unquoted. A PL/pgSQL reserved word such as `from`
needs quotes. The renderer preserves both components and writes
`FETCH NEXT FROM "src"."select" INTO "n"`.

## Static checks

The [creation checker](../SQLean/PostgresScript/PLDefinition.lean)
keeps the qualifier and simple cursor name together. The typed program
and the independently parsed stored body must agree with the token
projection. Each qualified cursor in this projection must refer to a
cursor declared in the outer named block. The checker defers nested
uses and possible conflicts with a record named like the block.

The raw SQL utility grammar has a single cursor name slot. For `FETCH`,
`MOVE` and `CLOSE` the checker can place the quoted cursor name there
after saving its PL/pgSQL qualifier. Count expressions keep their
original spelling. This also handles an unqualified `FETCH select`
without requiring the caller to quote the variable before registration.

For `FOR r IN src.select LOOP`, the [body judgment](../SQLean/PLpgSQL/Spec.lean)
looks up the bound cursor by both names. The [checker](../SQLean/PLpgSQL/Checker.lean)
requires an openable cursor, checked actual arguments and a usable
record descriptor. The loop variable receives that descriptor only
inside the loop. An inner scalar named `select` does not hide
`src.select`. Opening a qualified cursor supplies no proof of the
position of a different cursor with the same simple name. Portal state
and successful execution remain [external conditions](plpgsql-cursors.md).

## Reproducing the comparison

```sh
python3 scripts/check_labelled_cursor_cli.py \
  --binary .lake/build/bin/sqlean --local-bin /path/to/pg16/bin
```

Use `--baseline` with the preceding executable and `--report-json PATH`
to save either run. The [script](../scripts/check_labelled_cursor_cli.py)
replays all 13 [original cases](corpus/typed-coverage-v0.37/2026-12-23-sequences-and-roles/labelled-cursor-probe.json)
and 16 additional cases. It pins the source SQL, AST digests and
canonical SQL before execution. A quoted spelling provides the
reference tree when the preceding parser cannot read the unquoted
cursor name. The static inputs describe an empty application catalog
and routine registry with a writable public schema.

The PostgreSQL comparison runs as an ordinary role in a disposable
16.15 cluster with function body checks enabled. It compares creation
and invocation of every available spelling in separate transactions
that roll back. All 22 accepted definitions return 10. Seven negative
controls cover reserved words, missing or mis-cased bindings, a record
collision and incorrect cursor arity.
