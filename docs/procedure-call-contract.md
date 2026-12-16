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

Each registry entry is a schema-qualified routine declaration. The checker derives each header and body under the supplied table catalog using `RoutineContract`. The registry must account for all competing ordinary routines of the target name, including functions. The search path specifies effective lookup order for the session, including system schemas wherever relevant. The checker accounts for IN, OUT and INOUT positions. Procedures with output parameters return the ordered declared columns. Quoted ordinary argument names such as `"out"` remain distinct from output modes.

## Procedure lookup

The contract checks argument expressions, collations and numbered parameter uses before lookup. Subqueries in CALL argument positions produce SQLSTATE `0A000`. Procedure identity uses catalog types with modifiers removed. A selected function is a wrong-kind error. The certificate identifies the selected procedure and carries its OUT and INOUT descriptor. JSON reports identify it in `resolvedProcedure`. Privileges, body effects and any errors raised during execution remain external.

For competing input-only procedures, the ranking rules cover Boolean, smallint, integer, bigint, numeric, real, double precision, text, varchar and their array types. They use PostgreSQL 16's stock implicit casts, type categories and preferred types. Named arguments are mapped separately for each candidate. A candidate can omit only positions that have defaults. A variadic argument expands to one or more elements in ordinary positional notation. Explicit `VARIADIC` suppresses array expansion. A named variadic call needs that marker. The checker verifies its final position after ranking.

The candidate rules follow [PostgreSQL 16.15 namespace lookup](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/catalog/namespace.c#L1112-L1210). Equal effective signatures prefer the earlier search-path schema. Inside one schema, a fixed signature takes precedence over a variadic expansion with the same argument types. For instance, `CALL v(0,1)` selects `v(integer,integer)` over `v(integer,VARIADIC integer[])`. The latter remains eligible for `CALL v(0,1,2)` and `CALL v(0,VARIADIC ARRAY[1])`.

The remaining signatures are ranked by [exact matches and preferred conversions](https://github.com/postgres/postgres/blob/REL_16_15/src/backend/parser/parse_func.c#L1059-L1340). Unknown positions are considered together. An available string category wins at a given position. Conflicting categories or an empty intersection of preferences leave the candidates available for the common-known-type tie breaker. No compatible candidate gives `42883` and an unresolved tie gives `42725`. A selected non-string target must accept the original unknown string through its literal input rule. A malformed integer can therefore fail with `22P02` even after lookup succeeds.

The pre-existing single-candidate and exact-signature rules also handle additional types and output modes. Mixed function and procedure ranking, combined variadic defaults, polymorphic signatures and unrepresented input conversions may still require further evidence. The [procedure gate](../scripts/check_procedure_call_cli.py) checks the stock catalog, selected overload through a distinct effect, and native SQLSTATE for each spelling. The [variadic gate](../scripts/check_variadic_routine_cli.py) checks packed and expanded array values.

## Routine removal

The declared list of concrete input types must match exactly. DROP PROCEDURE and DROP ROUTINE can also match the full declared list for a routine with output parameters. Per-signature search-path precedence also applies to unqualified removal. `DROP ROUTINE` admits both procedures and functions. A missing exact signature can be skipped with `IF EXISTS`; an existing object of the wrong kind is an error even with that clause. For a successful removal, the snapshot must attest effective authority to drop every registered routine and absence of objects that depend on those routines. These are supplied effective facts, covering owners, role privileges and the dependency graph. Both RESTRICT and CASCADE produce the same exact single-removal state under those facts. With unknown prerequisites or dependent objects the checker returns `unsupported`. The prior and successor inventories contain certified definitions. `outputRoutineRegistry` retains the original source text of every surviving declaration. Use the OID catalog profile below to resolve omitted signatures, multiple targets, identity argument names and modes, aggregates, extension membership and cascading dependencies.

The native gate checks selected procedure identity through distinct effects, protocol parameter binding, the exact `pg_proc` entries left after removal, wrong-kind errors, and a view that prevents RESTRICT from dropping its function. It covers all 95 unchanged CALL and routine removal statements in the pinned registry. All 45 CALL statements and all 50 routine removals parse, including seven calls with named arguments. A second native gate checks the callee's observable effects and OUT values for all seven. Names may use `=>` or `:=`. With one visible declaration the checker maps each supplied argument to its formal position, checks required and defaulted positions, and rejects duplicate names or a positional argument after a named one. A procedural CALL also checks each matched OUT variable for writability. [Named CALL comparisons](../scripts/check_named_procedure_calls_cli.py)

```bash
python3 scripts/check_procedure_call_cli.py --local-bin /path/to/postgresql/16/bin
```

[Routine output parameter identity, lookup and replacement](routine-output-parameters.md)


## Argument errors before procedure lookup

`ArgumentAnalysis.check?` follows a prefix of the argument list through literals that need no type or operator lookup. It can reject a misplaced DEFAULT, a prohibited subquery, a proven unbound column or an integer used as a Boolean operand. A subquery quantified comparison checks placement before its left operand. A cast can require type lookup first. The checker stops at an earlier expression outside this fragment. The SQL and PL/pgSQL entry points constrain name rejection to scopes that exclude local bindings, including the implicit PL/pgSQL variable `found`. In the top-level procedure contract, `Fails.excludesCall` proves that the rejected argument list cannot have a call certificate.

The [native comparison](../scripts/check_call_inputs_cli.py) checks 96 production inputs, including four routine drops, plus 261 SQL procedure, PL/pgSQL procedure and DO wrappers. Each spelling is compared with an empty inventory and a public inventory of same-name overloads. The omitted-inventory controls distinguish independent argument errors from lookups requiring the supplied registry. The PL/pgSQL body result is separate from installation. The comparison invokes the test wrapper to force deferred analysis.

## OID-backed routine deletion

Supply `routineDropState` inside the catalog JSON passed to `--schema` to use `sqlean-pg16-routine-drop-catalog-v0.1`. Lean clients pass `StatementContract.Context.routineDropState`. The typed parser retains the difference between an omitted signature and an explicit empty signature, named and mode-marked arguments, ordered target lists, SETOF, sized SQL arrays and column `%TYPE` references. IF EXISTS and the deletion behavior apply to the entire list. Invalid routine-name stars and subscripts receive PostgreSQL's parse-action SQLSTATE 42601.

The checker resolves input type OIDs, masks later search-path candidates having the same input signature, and uses the full PostgreSQL procedure signature when no parameter mode marker occurs. DROP FUNCTION rejects aggregates. Explicit OUT arguments skip type lookup. Privilege checks accept the routine owner, the owner's effective members, the schema owner and superusers. All targets must resolve and pass authorization before the deletion starts. IF EXISTS skips missing routines, argument types and schemas. Overload ambiguity and wrong-kind diagnoses remain errors under IF EXISTS.

`routineDropState.names` uses the same PostgreSQL namespace, type, routine, ownership and signature registry as RENAME. The session's temporary namespace, if any, is excluded from unqualified routine search. `columns` records physical attribute numbers, names and type OIDs for `%TYPE`. `additional` supplies addresses for objects such as rewrite rules. Each dependency carries a dependent and a referenced PostgreSQL address (catalog, OID, sub-ID) together with its actual `pg_depend.deptype`. The `closed` list attests complete incident deletion dependencies and ownership redirects. `pinned` identifies objects required by the installation.

The contract computes a single deletion closure across all requested targets. Normal dependencies block RESTRICT. CASCADE follows them. Automatic and internal dependencies participate in deletion, including the owning relation when a view's rewrite rule is reached. Pinned objects and directly requested extension members have separate rejection rules. The successor removes affected objects, routine signatures, attributes and dependency records. `resolvedRoutineOids` preserves input order, duplicates and IF EXISTS misses. `removedAddresses` represents whole-object and subobject removals.

The lookup assumes the supplied object names, visible overloads, role memberships and dependency component describe this database. Concurrency, event triggers and external resources remain outside the catalog judgment. Type lookup checks supported PostgreSQL typmod inputs before matching base or array OIDs. Numeric precision and signed scales, expression rejection, character and bit lengths, timestamp precision and database-qualified names have native controls. Custom typmod input functions and unrepresented type spellings require additional evidence. The native gate checks all 50 unchanged upstream inputs and all 12 production-generated syntax cases, then compares surviving catalog addresses, recorded pg_depend edges and SQLSTATEs on real overload, ownership, trigger, extension and view dependency graphs. [Declaration and transition](../SQLean/RoutineDropContract/Spec.lean) · [PostgreSQL comparisons](../scripts/check_routine_drop_catalog_cli.py)

The PostgreSQL DropStmt family uses this deletion graph through object-specific name resolution and a separate catalog profile. [Object deletion](object-drop-catalog.md)
