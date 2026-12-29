# Routine return facts and planner updates

An [owner inventory](routine-property-owners.md) can decide more
`ALTER FUNCTION`, `ALTER PROCEDURE` and `ALTER ROUTINE` properties by
reading only the return attributes that a command uses. The optional
`routinePlannerFacts` field can accompany `objectOwners`, `renameState`
or `catalogObjects` with `tables: []`.

Suppose `public.f()` has OID 18000 and `public.sup(internal)` has OID
18001. The ownership snapshot closes both `pg_proc` names, resolves
the caller as a superuser, and records 2281 as the argument OID of
`sup`. Add the following fields to identify a set-returning target and
a support function returning `internal`.

```json
{
  "routinePlannerFacts": {
    "returnsSet": [[18000, true]],
    "returnTypes": [[18001, 2281]]
  }
}
```

Both lists are required and either can be empty. Each entry maps one
registered function OID to `pg_proc.proretset` or `pg_proc.prorettype`.
Keys must be unique within each list. A missing entry leaves that fact
unknown. The example supplies enough information for
`ALTER FUNCTION public.f() STRICT ROWS 2.5 SUPPORT public.sup` to produce
the following update.

```json
{
  "routinePropertyUpdate": {
    "oid": 18000,
    "writes": [
      {"strict": true},
      {"rows": 2.5},
      {"support": 18001, "supportDependency": 18001}
    ]
  }
}
```

Apply each write in order. Replacing a support function also replaces
its normal dependency. For a pinned support function the dependency
field is null. The projection recognizes stock `pg_catalog` functions
below OID 12000 and ordinary user functions from OID 16384 onward.
It leaves the intervening range open. It reports neither an entire
attribute snapshot nor a claim that the catalog stayed unchanged.

## When the facts matter

* Positive `ROWS` needs only the target's set-returning bit. A scalar
  target fails with `22023`. Cost and row estimates follow the existing
  decimal-to-binary32 conversion.
* `SUPPORT` searches the closed name for exactly one `internal` argument.
  This argument is implicit. A missing match gives `42883` without any
  return facts. Ordinary roles need evidence of schema usage for
  qualified lookups. An existing match with the wrong return type gives
  `42P17`. If it returns `internal`, installation requires superuser
  status or fails with `42501`.
* An earlier schema can hide the stock `text` or `uuid` type. A closed
  type inventory can prove that the actual OID misses every represented
  input signature.
* Nested `signatures` in the rename inventory record all arguments,
  including outputs. The current routine-property AST erases the
  distinction between an explicit `IN` and an unspecified mode. For a
  procedure `p(OUT val integer)`, PostgreSQL 16.15 accepts
  `ALTER PROCEDURE p(integer) SECURITY DEFINER` and reports `42883` for
  `ALTER PROCEDURE p(IN integer) SECURITY DEFINER`. Both stay unsupported.
  The additional lookup admits a decision only when both interpretations
  give the same OID or the same SQLSTATE.

The [Lean contract](../SQLean/RoutinePropertyContract/PlannerFacts.lean)
checks actions in PostgreSQL order and certifies successful writes in
the written order. `Projected.complete` constructs a full transition for
every legal attribute state consistent with lookup, authorization, the
target's return flag and support bindings. `Edit.identity` preserves the
target OID. `Refusal.excludes` shows that other edits cannot repair a
failed planner prerequisite. `Lookup.conflict` excludes a decision from
the extra lookup if the two input-mode interpretations differ.

## PostgreSQL 16.15 evidence

The [paired test](../scripts/check_routine_planner_facts_cli.py) compares
both SQL spellings and both assurance levels. It replays accepted writes
against stored attributes and checks the complete set of normal support
dependencies on the observed routines, including removal of obsolete
edges. It also creates owner inventories identical up to OID allocation
with different native outcomes for `ROWS` and `SUPPORT`.

| Prior unsupported observations | Valid | Invalid | Still open |
| --- | ---: | ---: | ---: |
| Original 61 owner cases, unchanged inputs | 0 | 21 | 40 |
| Same 24 generated ROWS cases with a return flag | 12 | 12 | 0 |
| Other return, support and signature controls | 28 | 41 | 14 |
| Total | 40 | 74 | 54 |

The 21 newly decided unchanged inputs comprise 18 missing support
functions and three shadowed type names. The 40 still open comprise the
24 flag omissions, seven incomplete or conflicting registrations and
nine OUT lookups lacking full signatures. The extra 14 controls retain
four malformed snapshots, six missing support return types and four
input-mode conflicts.

Pass `--local-bin` with the PostgreSQL 16.15 binary directory. For the
preceding parser, add `--binary PATH --baseline`. Both runs require the
same native observation digest.
