# DROP FUNCTION, PROCEDURE and ROUTINE

For unqualified names with an omitted or fixed IN signature the tables-only contract lists every target in source order. An omitted argument list requires a unique visible candidate of the requested kind. A written list, including `()`, selects an input identity before the kind check. The original `routine-drop-prerequisites` report kept `routine_drop.catalog` open for all 60 generated examples and their canonical forms. The [conditional deletion check](routine-drop-actions.md) now supplies a verified dependency graph for 48 and preserves the earlier request in `staticContract`.

A smaller specialization accepts an explicit `routineRegistry` with search path `["public"]`, complete installed ordinary routines in public, concrete input-only signatures, stock implicit pg_catalog and bootstrap authority. A selected routine requires both `dropConditions.mayDropAll` and `dropConditions.noDependents`. Missing names skipped by IF EXISTS consume no authority. A stock name without a public homonym can reuse the pinned or ambiguous classification. More complex visibility, ownership and dependency graphs still require `routineDropState` or `removalState`.

Every target reads the same registry. Success removes each selected routine once and preserves the remaining source definitions in order. Failure returns no successor, even after an earlier match. Lean proves the authority requirement, survivor membership, uniqueness and exclusion of a transition after failure. `scripts/check_routine_drop_registry_cli.py` compares both spellings with a fresh cluster and six isolated registry fixtures, including mixed kinds and overloaded signatures. It checks native SQLSTATEs and identifies survivors using the original pg_proc OIDs.

## Composite input types with an empty public registry

```sql
DROP FUNCTION f_field_select(t onek);
DROP FUNCTION IF EXISTS f_field_select(onek);
```

The [supplied target checker](../SQLean/SuppliedTargets.lean)
resolves both signatures against an ordinary table catalog and a
complete, empty public routine registry. A minimal input is

```json
{
  "tables": [{"name":"onek", "columns":[{"name":"unique1","type":"int"}]}],
  "routineRegistry": {"searchPath":["public"], "definitions":[]}
}
```

Here `t` labels the argument. The type `onek` denotes the table's row
type. The first statement fails with `42883`. The second succeeds
without changing the registry or removing any object. If the table
descriptor is missing, a type lookup could fail before PostgreSQL
looks for the function. The checker leaves that case open.

The rule covers explicit input lists for functions, procedures and
routines with public or unqualified names. Every argument must bind
to a supported scalar or a visible public row type, with at least one
row type across the command. The supported modes are IN and omitted.
The public tables must have unique names and be visible without
qualification. The supplied search path has stock `pg_catalog` before
`public`, with no temporary type shadowing. Stock routine names,
nonempty registries, arrays and additional catalog metadata stay
outside this specialization.

PostgreSQL checks its 100-argument limit at each visited target.
In an empty registry, an unguarded DROP stops at the first missing
name. With `IF EXISTS`, lookup continues through later targets and
can report `54023` for an oversized signature. The
[PostgreSQL comparison](corpus/typed-coverage-v0.37/2026-12-31-closed-targets/README.md)
tests this ordering in both source and canonical SQL.
