# PostgreSQL procedure calls and routine removal

The typed frontend represents positional, named and mixed-notation `CALL [schema.]name(arguments)` and PostgreSQL routine deletion with one or more targets. The declaration-based compatibility profile covers a single target with explicit input types in parentheses. Removal accepts `IF EXISTS`, `RESTRICT` and `CASCADE`. The public `StatementContract.parsePostgreSQL` API derives both the PostgreSQL grammar certificate and the statement-specific evidence. Both CLI assurance tiers accept the same registry under `--schema`.

```json
{
  "tables": [],
  "routineRegistry": {
    "searchPath": ["app", "public"],
    "definitions": [
      "CREATE PROCEDURE app.note(integer) LANGUAGE SQL BEGIN ATOMIC END",
      "CREATE FUNCTION app.echo(integer) RETURNS integer LANGUAGE SQL RETURN $1"
    ],
    "dropConditions": {"mayDropAll": true, "noDependents": true}
  }
}
```

Each registry entry is an actual schema-qualified routine declaration. The checker derives each header and body under the supplied table catalog using `RoutineContract`. The catalog must account for all competing ordinary routines of the target name, including functions. Its search path specifies the effective lookup order for this session, including system schemas wherever relevant. The profile accounts for registered IN, OUT and INOUT positions. A sole visible input-only variadic procedure accepts one or more expanded elements or a final VARIADIC array argument. Omitted parameters can use checked defaults in a sole visible declaration. Overloaded variadics, polymorphic declarations and additional unregistered candidates require further rules. Procedures with output parameters return the ordered declared columns. Quoted ordinary argument names such as `"out"` remain distinct from output modes.

**CALL.** Signature identity uses catalog types, ignoring modifiers of actual expressions. A signature in an earlier visible schema hides the identical signature in a later one. Differently typed overloads remain eligible across those schemas. An exact signature with known argument types wins. When only one candidate remains, arguments can use the supported PostgreSQL implicit coercions, untyped NULL, and unknown string literals targeting string types. Unknown literals requiring other input functions and non-exact ranking among competing overloads produce `unsupported`. A selected function is a wrong-kind error. The checker accepts literals, numbered parameters with declared types, casts and scalar unary/binary expressions. Its argument relation carries independent expression-type, collation, and parameter-use derivations. The certificate gives the selected procedure and its ordered OUT/INOUT row descriptor. Privileges, execution, effects and errors raised by the body are external. The JSON report includes `resolvedProcedure`.

**DROP.** The declared list of concrete input types must match exactly. DROP PROCEDURE and DROP ROUTINE can also match the full declared list for a routine with output parameters. Per-signature search-path precedence also applies to unqualified removal. `DROP ROUTINE` admits both procedures and functions. A missing exact signature can be skipped with `IF EXISTS`; an existing object of the wrong kind is an error even with that clause. For a successful removal, the snapshot must attest effective authority to drop every registered routine and absence of objects that depend on those routines. These are supplied effective facts, covering owners, role privileges and the dependency graph. Both RESTRICT and CASCADE produce the same exact single-removal state under those facts. With unknown prerequisites or dependent objects the checker returns `unsupported`. The prior and successor inventories contain certified definitions. `outputRoutineRegistry` retains the original source text of every surviving declaration. Use the OID catalog profile below to resolve omitted signatures, multiple targets, identity argument names and modes, aggregates, extension membership and cascading dependencies.

The native gate checks selected procedure identity through distinct effects, protocol parameter binding, the exact `pg_proc` entries left after removal, wrong-kind errors, and a view that prevents RESTRICT from dropping its function. It covers all 95 unchanged CALL and routine removal statements in the pinned registry. All 45 CALL statements and all 50 routine removals parse, including seven calls with named arguments. A second native gate checks the callee's observable effects and OUT values for all seven. Names may use `=>` or `:=`. With one visible declaration the checker maps each supplied argument to its formal position, checks required and defaulted positions, and rejects duplicate names or a positional argument after a named one. A procedural CALL also checks each matched OUT variable for writability. [Named CALL comparisons](../scripts/check_named_procedure_calls_cli.py)

```bash
python3 scripts/check_procedure_call_cli.py --local-bin /path/to/postgresql/16/bin
```

[Routine output parameter identity, lookup and replacement](routine-output-parameters.md)


## OID-backed routine deletion

Supply `routineDropState` inside the catalog JSON passed to `--schema` to use `sqlean-pg16-routine-drop-catalog-v0.1`. Lean clients pass `StatementContract.Context.routineDropState`. The typed parser retains the difference between an omitted signature and an explicit empty signature, named and mode-marked arguments, ordered target lists, SETOF, sized SQL arrays and column `%TYPE` references. IF EXISTS and the deletion behavior apply to the entire list. Invalid routine-name stars and subscripts receive PostgreSQL's parse-action SQLSTATE 42601.

The checker resolves input type OIDs, masks later search-path candidates having the same input signature, and uses the full PostgreSQL procedure signature when no parameter mode marker occurs. DROP FUNCTION rejects aggregates. Explicit OUT arguments skip type lookup. Privilege checks accept the routine owner, the owner's effective members, the schema owner and superusers. All targets must resolve and pass authorization before the deletion starts. IF EXISTS skips missing routines, argument types and schemas. Overload ambiguity and wrong-kind diagnoses remain errors under IF EXISTS.

`routineDropState.names` uses the same PostgreSQL namespace, type, routine, ownership and signature registry as RENAME. The session's temporary namespace, if any, is excluded from unqualified routine search. `columns` records physical attribute numbers, names and type OIDs for `%TYPE`. `additional` supplies addresses for objects such as rewrite rules. Each dependency carries a dependent and a referenced PostgreSQL address (catalog, OID, sub-ID) together with its actual `pg_depend.deptype`. The `closed` list attests complete incident deletion dependencies and ownership redirects. `pinned` identifies objects required by the installation.

The contract computes a single deletion closure across all requested targets. Normal dependencies block RESTRICT. CASCADE follows them. Automatic and internal dependencies participate in deletion, including the owning relation when a view's rewrite rule is reached. Pinned objects and directly requested extension members have separate rejection rules. The successor removes affected objects, routine signatures, attributes and dependency records. `resolvedRoutineOids` preserves input order, duplicates and IF EXISTS misses. `removedAddresses` represents whole-object and subobject removals.

The lookup assumes the supplied object names, visible overloads, role memberships and dependency component describe this database. Concurrency, event triggers and external resources remain outside the catalog judgment. Type lookup checks supported PostgreSQL typmod inputs before matching base or array OIDs. Numeric precision and signed scales, expression rejection, character and bit lengths, timestamp precision and database-qualified names have native controls. Custom typmod input functions and unrepresented type spellings require additional evidence. The native gate checks all 50 unchanged upstream inputs and all 12 production-generated syntax cases, then compares surviving catalog addresses, recorded pg_depend edges and SQLSTATEs on real overload, ownership, trigger, extension and view dependency graphs. [Declaration and transition](../SQLean/RoutineDropContract/Spec.lean) · [PostgreSQL comparisons](../scripts/check_routine_drop_catalog_cli.py)

The PostgreSQL DropStmt family uses this deletion graph through object-specific name resolution and a separate catalog profile. [Object deletion](object-drop-catalog.md)
