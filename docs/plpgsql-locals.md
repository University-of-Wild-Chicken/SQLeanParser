# PL/pgSQL local variables

The typed PostgreSQL block grammar includes scalar variable declarations and assignments. Each `PLLocalDecl` records the exact supported built-in data type and modifiers, the `CONSTANT` and `NOT NULL` attributes, and the optional initializer expression. Default expressions may follow `DEFAULT`, `:=` or `=`. The assignment AST records the destination name and expression. Canonical SQL quotes destination names and prints `:=`. [Syntax](../SQLean/AdvancedSyntax.lean) · [Parser](../SQLean/AdvancedParser.lean)

The independent `Declarations` judgment binds a declaration after checking its initializer. Earlier declarations and enclosing blocks are visible to the initializer. A nested declaration may shadow a variable of the same name, and its initializer can still refer to the outer variable. Duplicate declarations in one block are invalid. The nested block's environment ends at its `END`. A declaration may shadow the built-in Boolean `found` variable. The checker treats writable variables as potentially NULL unless their declarations require a non-null value. [Scope and typing judgments](../SQLean/PLpgSQL/Spec.lean)

Assignments require a visible, writable destination. The checker validates casts using the scalar implicit conversion rules shared with mutation typing, untyped NULL and string literals assigned to string types. A `NOT NULL` declaration needs an initializer. A literal NULL for that target is invalid. Expressions which may be NULL for a non-null target, and assignments needing additional PL/pgSQL conversion or input/output rules, receive `unsupported`. PostgreSQL can evaluate some of these successfully for specific runtime values. Both arms of a conditional and statements after RETURN receive static checks. [Checker](../SQLean/PLpgSQL/Checker.lean)

The profile admits simple local identifiers, including quoted names up to 63 UTF-8 bytes, and the built-in types supported by the typed SQL parser. The routine label qualifies an outer argument, and a labeled integer FOR qualifies its loop variable. Shadowed block labels, three-part qualified record fields, declaration collations, mutable RECORD aliases, domains and full scalar/routine lookup need additional rules. The judgment checks types and lexical resolution. Arithmetic, assertion outcomes and other value-dependent execution effects remain external.

```sql
DO $body$
DECLARE
    x integer NOT NULL := 2;
BEGIN
    DECLARE
        x integer DEFAULT x + 3;
        expected CONSTANT integer := 5;
    BEGIN
        ASSERT x = expected;
    END;
    ASSERT x = 2;
END
$body$;
```

The native gate checks 19 blocks in both original and canonical spelling, comparing command completion or PostgreSQL's SQLSTATE against expected results. Its cases exercise declaration ordering and shadowing, assignment to outer variables, `FOUND` shadowing, constants, non-null requirements, missing variables, quoted names and runtime conversions beyond the static profile. [Lean regressions](../Tests/PLLocals.lean) · [PostgreSQL gate](../scripts/check_plpgsql_locals_cli.py)

Table-backed SELECT INTO and query FOR loops assign result columns to declared, writable variables. [PL/pgSQL queries over tables](plpgsql-relational-queries.md)

A table row type supplies named, nullable fields. A RECORD obtains its descriptor from a query assignment. [Row variables and composite results](plpgsql-records.md)


A named block (`<<label>> DECLARE … BEGIN … END label`) introduces a qualifier for each of its scalar declarations and scalar aliases. Earlier declarations can already be qualified in a later initializer. A nested block that shadows a scalar can still read or assign the outer scalar through its label. A labeled EXIT can leave a BEGIN block. An unlabeled EXIT reaches its nearest loop, and CONTINUE requires a loop target. Possible exits from labeled blocks participate in the scalar-return fallthrough proof. The label checker currently declines duplicate labels and collisions with existing record or loop qualifiers. [Scope regressions and native SQLSTATEs](../scripts/check_plpgsql_labels_cli.py)

Array stores accept element and slice subscripts on writable array variables and known record fields. A slice takes an array value and an element takes the scalar element type. Each explicit index or endpoint needs a supported integer assignment cast. A source-free singleton scalar SELECT can supply an index or value. Assigning a cast row constructor to a RECORD establishes the source table's typed descriptor. Raw text supplied to a text-array field uses PostgreSQL's array input function.

The rules track up to six dimensions. NULL indices, existing array dimensions, extension of multidimensional arrays, slice lengths, array input syntax and domain constraints can affect execution. The native cases cover the original multidimensional store, composite field and domain fixtures as well as non-default lower bounds, constants and named block shadowing. The domain fixture receives a typed syntax tree and requires a domain contract before it can receive a positive body certificate. [PostgreSQL 16 array assignment checks](../scripts/check_plpgsql_subscript_store_cli.py)

A scalar local declared with `%TYPE` can copy the type and typmod of an earlier local, a qualified block variable, a routine input or a visible catalog column. Both `table.column%TYPE` and `schema.table.column%TYPE` use the supplied relation metadata. The new declaration specifies its own initializer, nullability and write permission. For example, an uninitialized local anchored to a `varchar(3) NOT NULL` column starts as NULL and retains the three-character limit when assigned. Nondefault column collations require additional binding evidence. The PostgreSQL checks include both firings of the upstream `tg_hslot_biu` trigger, whose local variable takes its type from `hslot.slotname`. [Native type-reference and TRIM checks](../scripts/check_plpgsql_type_refs_cli.py)
