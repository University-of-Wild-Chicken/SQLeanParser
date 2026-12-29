# Conditional CREATE SCHEMA effects in PostgreSQL 16

The compact table catalog `{"tables":[]}` supplies no roles or namespaces.
For a standalone header, `sqlean-pg16-conditional-schema-v0.1` describes
exactly which completions of those inventories admit the statement and
what each permitted completion changes. An empty `rawModeVariables` list
is optional. A full `schemaState` takes precedence and yields the
[concrete namespace judgment](create-schema-contract.md). The initial
catalog, malformed input, a zero depth budget, pre-existing refutations,
nonempty table lists and statements with children keep their own behavior.

For example, consider this command.

```sql
CREATE SCHEMA IF NOT EXISTS events AUTHORIZATION "current_user";
```

The compact reply includes the following `schemaEffect`.

```json
{
  "name": "events",
  "requestedOwner": {"name": "current_user"},
  "target": "written-name",
  "ifNotExists": true,
  "whenVacant": "create-with-requested-owner",
  "whenOccupied": "preserve-existing-owner"
}
```

The owner is the catalog role literally named `current_user`. The
unquoted keywords `CURRENT_USER`, `CURRENT_ROLE` and `SESSION_USER`
produce distinct symbolic values. Omitting authorization produces
`IMPLICIT_CURRENT_USER`. Without an explicit schema name, `name` is
null and `target` is `requested-owner`.

## Meaning of a decision

A `valid` or `checked` result in this profile is conditional on the
reported `externalConditions`. The role and namespace inventories must
be well formed. The owner must exist and the actor must hold database
CREATE and be able to become that owner. Those checks still apply when
`IF NOT EXISTS` finds a namespace. A name derived from the session must
avoid the reserved `pg_` prefix. Without a guard, `whenOccupied` is
`excluded` and the target must be absent. The report makes no claim
about the actual vacancy or privileges in a server.

If vacant, the statement adds exactly the target and its resolved owner.
A guarded skip keeps every prior entry, including a different existing
owner. Both outcomes have empty result columns and collations. The
symbolic report omits `schemaCreated`, `outputNamespaces` and
`catalogUnchanged` because no input namespace inventory was supplied.
Extension scripts, default ACL effects, hooks, concurrency and execution
are external to this namespace model.

## Proof and replay

The [independent specification](../SQLean/SchemaCreation/Spec.lean)
defines symbolic binding, residual requirements and the successor.
`Certificate.exact_effect` proves an equivalence for every context against
`SchemaContract.Transition`. It fixes the requested owner, creation flag
and complete namespace successor. `Certificate.possible` exhibits a
successful creation in the model, so an unsatisfiable condition cannot
suffice. The [checker](../SQLean/SchemaCreation/Checker.lean) proves the
binding from the typed header and constructs that existence witness.
The witness supplies no defaults to the caller.

The [comparison gate](../scripts/check_schema_creation_effects_cli.py)
pins 163 upstream spellings, including five raw parser rejections, and
37 generated inputs. It replays 158 typed upstream pairs and all 37
generated pairs. Previously 112 upstream and 16 generated headers
returned `unsupported` with `schema.environment` under the compact catalog.
The other 46 typed upstream and 21 generated reports are pinned unchanged.
The source and canonical SQL agree in both compact spellings. Direct
contract and checked mode replies are checked separately.

Each of those 128 headers is tested in six PostgreSQL 16.15 contexts.
The gate compares the symbolic prediction with the explicit
`schemaState` result and executes both spellings under forced rollback
in a private local cluster. It checks the entire namespace and owner
list on success and the SQLSTATE on failure. Across the 768 command
and context pairs, each counted once, the results are as follows.

| Outcome | Pairs |
| --- | ---: |
| New namespace | 453 |
| Guarded skip preserving prior owner | 18 |
| Occupied unguarded target | 110 |
| Missing database CREATE | 128 |
| Cannot assume requested role | 40 |
| Missing requested role | 15 |
| Reserved implicit target | 4 |

These counts apply to the pinned inputs and the six tested states.
The equivalence theorem relates Lean judgments. The native comparison
tests the correspondence to PostgreSQL.

```bash
python3 scripts/check_schema_creation_effects_cli.py --local-bin /path/to/postgresql/16/bin
```
