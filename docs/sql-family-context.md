# Conditional SQL bodies in the initial catalog

The fresh PostgreSQL 16.15 profile gives a conditional body judgment for
all 90 previously deferred polymorphic SQL declarations in the
[434-declaration replay](sql-declaration-exclusions.md). These are 86
distinct source strings. Repeated occurrences count separately.

The [separate CLI replay](sql-entry-family.md) checks additional packed
arrays, omitted text defaults, qualified installations and first-use
relation failures. Those declarations have their own input population.

Consider declaration 207, using the replay's zero-based numbering.

```sql
create function polyf(x anyelement) returns anyelement as $$
  select x + 1
$$ language sql;
```

The server can install this definition before a caller supplies a type
for `x`. With no `--schema`, the body receives `valid` at the contract
tier and `checked` at the executable tier. Both return this
`familyContext` object.

```json
{
  "schema": "public",
  "domain": "broad",
  "policy": "partitioned",
  "count": 7,
  "admitted": 4,
  "refused": 3
}
```

Read the exact inputs under
`invocationAssurance.polymorphicFamily.broadDecisions`. Here `accepted`
contains integer, bigint, numeric and date. A date plus an integer yields
a date. The three `refutations` identify Boolean, text and JSON additions
that fail with SQLSTATE `42883`. The family’s earlier three-member
arithmetic certificate remains available under `polymorphicFamily.vectors`.

## Three separate judgments

* **Creation.** Direct assurance keeps `creationAssurance`. With
  `--postgres-typed`, the surrounding `static` result still describes
  creation, and `static.bodyAssurance` describes the body. The raw
  `definitionBody` still records type analysis at invocation.
* **Body.** The [initial certificate](../SQLean/RoutineContract/InitialFamily.lean)
  combines a [registration proof](../SQLean/RoutineContract/InitialFamilyRegistration.lean),
  a symbolic body rule and a [complete partition](../SQLean/RoutineContract/PolymorphicFamily.lean).
  Registration checks the header, the public overload and the stored
  body text. The body rule retains the entry conditions for
  [projections](sql-polymorphic-projection.md),
  [containers](sql-polymorphic-containers.md),
  [operators](sql-polymorphic-operators.md) or
  [array edits, text conversions and records](sql-polymorphic-frames.md).
  The positive judgment requires an admitted input and the stated
  conditions. Execution can still fail, for example through overflow.
* **Caller.** Without an actual call, `invocationAssurance.status` stays
  `unsupported` with diagnostic `routine_polymorphic_invocation` and the
  conditional `staticContract`. A caller must select this exact public
  overload. An explicit `{"tables":[]}` uses the symbolic body profile.
  Supplying `routineInvocationTypes` checks the specific arguments.
  Anonymous record results also need `plpgsqlExpectedRecord`.

## What the domain covers

The ordered product varies the traditional and compatible polymorphic
families independently. Each uses a single element type across its
inputs. The ordinary axis lists integer, bigint, numeric, Boolean, text,
JSON and date. The range and multirange axis lists integer, bigint,
numeric, date, timestamp and timestamptz. Calls supply all arguments in
declaration order, including packed variadics and the indicated record
descriptor. Mixed coercions within one family, omitted defaults and
other type choices require separate checks.

The proof gives each generated vector exactly one outcome and requires
at least one admitted vector. Each admission carries a routine certificate.
Each refusal requires a specialized first-failure derivation and agreement
with the checker. An unsupported vector cannot be dropped.

Across the 90 declarations, 68 have `uniform` policy and 22 have
`partitioned` policy. The **678 declaration and input pairs** comprise
621 admissions and 57 refusals. The 621 include 20 successes beyond the
earlier 601 members. Of the refusals, 43 concern addition, eight concern
`min`, two concern ordering and one concerns equality. These 54 have
SQLSTATE `42883`. Three procedure result assignments have `42P13`.

## Replay

Run the [focused gate](../scripts/check_sql_family_context_cli.py)
with psycopg 3 and local PostgreSQL 16.15 binaries.

```sh
python3 scripts/check_sql_family_context_cli.py \
  --local-bin /path/to/postgresql-16.15/bin \
  --report-json .lake/sql-family-context.json
```

Use `--binary /path/to/candidate` to choose a build. Use
`--baseline --binary /path/to/prior` to require the earlier deferrals.
Both modes verify the same source and canonical digests, typed trees,
creation results, raw checks, family data and conditional contracts.

The gate reconstructs every vector from argument OIDs. For each spelling
it runs 167 calls on a private PostgreSQL cluster, covering one member
per declaration, all 20 wider successes and all 57 refusals. It checks
returned fields and rows, SQLSTATEs and first failures. The
[full family replay](../scripts/check_sql_polymorphic_families_cli.py)
checks all 678 pairs. The focused gate also has 19 separate controls
covering other declarations, incomplete proofs, supplied types, nonempty
catalogs and missing, mismatched or exact record descriptors.
