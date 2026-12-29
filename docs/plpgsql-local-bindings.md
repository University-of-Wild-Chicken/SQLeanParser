# Local types and compilation in PL/pgSQL

With only `{"tables":[]}`, a named type can be visible even though the parser has no descriptor for it. The [local rules](../SQLean/PLpgSQL/ResolvedLocals.lean) return a conditional `staticContract` for eleven such programs and two compile-time checks in the direct PL/pgSQL replay. The body remains unsupported until the caller supplies enough information. The contract makes no claim about whether registration has succeeded.

## A numeric array cell

For an installed function that writes its numeric argument into a local of domain type `mynums` and returns that cell, this input describes a nullable domain over `numeric(1,-1)[]` with no additional checks or default.

```json
{
  "tables": [],
  "routineInvocationArguments": [45],
  "plpgsqlLocalBinding": {
    "layers": ["mynums"], "schema": "public", "baseOid": 1231,
    "typmod": 67587, "checks": [], "default": null, "notNull": false
  }
}
```

The result in `resolvedLocal.value` is `"50"`. An argument of 95 rounds to 100 and fails with `22003` on the first write. The modifier encodes precision in the upper bits and signed scale in the low eleven bits, with four added to the combined value. Precision ranges from 1 through 1000 and scale from −1000 through 1000. The checker rounds ties away from zero before checking precision. NULL survives a write and read. Reserved scale encodings keep the original unsupported result.

## Other bindings

* For an integer or integer array domain, `checks` contains the definitions of installed immutable PL/pgSQL predicates. Each predicate receives VALUE and compares its argument or its first array element with an integer literal. The contract checks writes in order and reports the first violation with `23514`.
* The hstore rule requires the public type from hstore 1.8 and the stock `hstore_subscript_handler`. It models assignment to an initially null local followed by a read of the same key.
* A FOR loop over a scalar refcursor without a bound query and GET DIAGNOSTICS into a composite each fail during compilation. The caller supplies the visible refcursor binding or the row type descriptor. The latter can come from either a standalone composite or a table. These judgments assume that compilation is reached. A missing input type can fail earlier.

The [PostgreSQL 16.15 replay](../scripts/check_plpgsql_local_bindings_cli.py) checks both spellings and both assurance modes. It compares 314 successful and 134 failed observations, including six compilation failures. Another 60 checks cover unresolved and incompatible inputs. The [earlier local replay](../scripts/check_plpgsql_resolved_locals_cli.py) also tests composite shapes, strict assignment, and changes to the installed predicates.

## Calls that need an argument or a caller descriptor

The [invocation rules](../SQLean/PLpgSQL/ConcreteEntry.lean) also retain the alternatives for three anonymous record returns before the selector is known. An IF comparison with NULL selects its ELSE row. Simple CASE uses the first matching key or the fallback row. The reported OIDs preserve column order. A FROM caller supplies an expected descriptor. In a SELECT target list, a SETOF record call without a materialization descriptor fails with `0A000`.

Two other conditional judgments cover conversion of an integer to a date and the [ordered comparison of two anonymous records](../SQLean/PLpgSQL/SuppliedResolution.lean). The [call replay](../scripts/check_plpgsql_concrete_entry_cli.py) checks all five open contracts before supplying arguments, varying results and testing type mismatches against PostgreSQL.

## Composite SELECT INTO

The [composite assignment rule](plpgsql-composite-into.md) handles literal SELECT results in inline blocks with a named local or a column list resolved by `%ROWTYPE`. It checks mixed field types, dropped columns, row count and assignment width. The report gives the completed local writes and the first failing write, when present.
