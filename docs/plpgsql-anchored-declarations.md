# PL/pgSQL declarations that refer to existing types

A variable can use a table's row type and a cursor can copy the type
of a variable, a column or a table row. This example uses a table
`public.probe_source(id integer, tag text)`.

```sql
DO $$
DECLARE
    r CONSTANT public.probe_source%ROWTYPE NOT NULL DEFAULT ROW(7, 'seven');
    n integer;
    c CURSOR(x public.probe_source%ROWTYPE) FOR SELECT x.id;
BEGIN
    OPEN c(r);
    FETCH c INTO n;
    CLOSE c;
    ASSERT n = 7;
END $$;
```

## What the typed tree records

The [parser](../SQLean/AdvancedParser.lean) uses `rowSpecified` for
a row declaration with modifiers or an initializer. The tree records the
schema, table, optional collation, `CONSTANT`, `NOT NULL` and initial value.
`anchoredCursor` records each parameter in order, distinguishing ordinary
types, `%TYPE` references and `%ROWTYPE` references. Plain declarations
keep their previous constructors. The [renderer](../SQLean/AdvancedPretty.lean)
quotes names, prints initializers with `:=` and uses `FOR` for the cursor
query. The typed JSON interface exposes these choices directly.

## Static judgments

The [rules](../SQLean/PLpgSQL/Spec.lean) and [checker](../SQLean/PLpgSQL/Checker.lean)
keep an ordered field descriptor. They prefer a supplied row type over a
stock catalog descriptor, including when checking cursor arguments.
An unresolved supplied relation blocks fallback to a stock relation of
the same name. Stock references assume the pinned, unshadowed system
catalog. A list of table columns can omit system attributes such as
`tableoid`. Their absence from the projection leaves the lookup open.

A required row needs a non-null constructor. Each field is checked
against its own target type. A row constructed from two null fields
can initialize a required two-column row. Assigning a literal null to
the entire row fails with `22004`, including through a local alias.
A shadowing declaration receives its own constraints. A constant
rejects field writes. Unequal field counts, query initializers without
a single known composite descriptor and conversions beyond the
assignment rules remain deferred.

Cursor parameters enter scope in order. For example,
`c CURSOR(a int, b c.a%TYPE) FOR VALUES(a,b)` resolves the type of
`b` from the earlier parameter. A cursor's query sees its formal
parameters, while `OPEN` evaluates the actual arguments in the caller's
scope. Positional and named arguments must cover each slot exactly once.
The [Lean tests](../Tests/PLAnchoredDeclarations.lean) check arity,
supplied row priority, required initializers and duplicate argument targets.

A separate [namespace check](../SQLean/PLpgSQL/DeclarationLookup.lean)
can rule out a missing table in a row declaration or the first cursor
parameter. It requires a closed namespace and a resolved declaration
prefix. Later formals can depend on earlier ones, so a missing name
there requires their lexical context first.

## Reproduction

The [declaration comparison](../scripts/check_plpgsql_anchored_declarations_cli.py)
checks the public typed, contract and checked modes and runs source and
canonical forms on PostgreSQL 16.15. A named function and procedure
exercise creation and invocation separately. The explicit table projection
can establish body validity while registration still needs a creation
catalog.

```sh
python3 scripts/check_plpgsql_anchored_declarations_cli.py --local-bin "$PG_BIN"
python3 scripts/check_plpgsql_declaration_lookup_cli.py --local-bin "$PG_BIN"
```
