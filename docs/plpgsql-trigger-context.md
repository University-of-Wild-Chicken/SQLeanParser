# Independent PL/pgSQL trigger checks

With the explicit schema `{"tables":[]}`, a data trigger can have an independent
body decision under a particular firing context. The typed script keeps
`plpgsql-creation` at the top level and `plpgsql-body` under `bodyAssurance`.
The direct assurance commands return the body with `creationAssurance`.
Each stage has its own assumptions. In particular, an ordinary role's
conditional registration does not establish a bootstrap installation.

The body retains the original `staticContract` for callers with a different
firing site. Its `bodyContext` records the prior diagnostic, the kind of
obligation, the selected site and the facts used there. A caller who supplies
a descriptor or full firing input gets the existing check for that input.

## Stock firings

For `bodyContext.site = "trigger"`, the stock validator must accept the
declaration. The body uses the same first-use rule as a fresh PostgreSQL
16.15 database. Read its `externalConditions` for the actual firing or
descriptor assumptions. A successful static typing judgment can still have
value-dependent execution failures.

The regression gate covers 57 previously open direct definitions from the
vendored SQL. The following counts are per definition. Each source and its
canonical rendering must agree independently.

| Original obligation | Stock registrations | Firing succeeds | Missing relation (42P01) | Missing function (42883) | Missing schema at CREATE (3F000) |
|---|---:|---:|---:|---:|---:|
| `trigger-fields` | 22 | 22 | 0 | 0 | 1 |
| `trigger-transfer` | 34 | 15 | 16 | 3 | 0 |

The 56 stock firings are row-level BEFORE triggers on 40 inserts, 15 updates
and one delete. The checks compare creation and firing markers, SQLSTATE,
primary errors, returned rows and expected notices where applicable.

## Descriptor after independent installation

In `postgres_fdw.sql` line 1462, the fresh server cannot install
`"S 1".f_brtrig` because schema `"S 1"` is absent. Its fresh CREATE
still fails with 3F000 and there is no stock firing.

For `bodyContext.site = "descriptor"`, the body assumes an installation in
the declared schema. [DescriptorInvocation](../SQLean/PLpgSQL/DescriptorInvocation.lean)
constructs up to 32 distinct nullable integer or text columns from a coherent
projection of NEW reads and writes. It checks that the displayed environment
decodes to that catalog and site, obtains a full `TriggerCertificate` for
the original body and proves every read and write requirement in the same
context. The JSON at `bodyContext.facts.environment` can be supplied directly
as a schema file. This establishes static typing and return coverage. Values,
size limits and execution effects remain external.

The separate native control creates `"S 1"`, installs the function and fires
it on `public.probe(c3 text)` inside a rolled-back transaction. It checks
the resulting suffix and NULL preservation. Removing the required field
produces 42703. Additional controls cover repeated reads and writes across
integer and text fields, conflicting projections, integer overflow (22003),
and a previously missing update target that is present in the caller's schema.

## Reproduction

Run the [trigger context gate](../scripts/check_plpgsql_trigger_context_cli.py)
against an existing build and a local PostgreSQL 16.15 installation.

```sh
python3 -B scripts/check_plpgsql_trigger_context_cli.py \
  --binary .lake/build/bin/sqlean --local-bin "$PG_BIN" \
  --report-json /tmp/plpgsql-trigger-context.json
```

Use `--baseline` with a pre-change parser to check the old unresolved
answers against the same native observations. The gate checks both assurance
tiers, the typed script, the pinned SQL and ASTs, and the unchanged obligations
and registration records. Adding `rawModeVariables: []` or one unrelated
table keeps the previous open body checks. These are bounded comparisons
under the displayed assumptions.
