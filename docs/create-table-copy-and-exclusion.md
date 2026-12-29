# CREATE TABLE with LIKE sources and exclusion indexes

The two checks below use different inputs. Only the eight exclusion declarations change the decision count on the compact `{"tables":[]}` corpus.

## Exclusion indexes

`DDLContract.StandalonePlacement` accepts nonpartitioned `EXCLUDE` declarations when the existing storage checker derives their exact constraint definitions and the output namespace registers every backing index. `Certificate.exclusionIndex` proves membership of each exclusion index in the resulting relation inventory. The constraint keeps its `x` kind. Its backing index does not provide a primary or unique key for foreign-key lookup.

The public result includes a conditional `tableRegistration`. The effective destination must be empty, writable and visible, with PostgreSQL 16.15 stock operator classes, builtins and storage defaults. The checker models the declaration before commit actions. It makes no claim about data-dependent conflicts on later inserts.

Across 3,682 sorted upstream CREATE TABLE statements, eight earlier `ddl_shape` deferrals now produce registrations with nine exclusion indexes. The paired native check compares relation names, columns, constraints, method, operators, expression and predicate signatures, included columns, deferrability and existing unique keys where present. It also checks unsupported operator classes, a nonmember operator and a relation name collision.

## Required copy sources

A compact table list omits views and standalone composites. Either can satisfy a PostgreSQL `LIKE` lookup. Consequently the 100 upstream copy declarations in this check remain deferred on the compact input.

A supplied `tableNamespace` gives complete relation and type identities for the registered schemas, plus the effective search path including implicit namespaces. With those facts, an unguarded declaration must resolve **every** required `LIKE` source, even when mixed with explicit columns and constraints. `TableStorage.Certificate.copied` expresses this requirement. `CopyRequirement.Missing.excludes` rules out a successful storage certificate for the same namespace and command, independently of any supplemental storage facts. `Missing.unguarded` excludes `IF NOT EXISTS`, which can skip an occupied destination before reading the source.

The new refutation runs after existing precise checks. It emits `ddl.copy_source` with the missing identifier path and makes no claim about which error occurs first. The checker requires a well-formed, compatible namespace, a complete effective path and stable lookups. It declines this refutation for unknown qualified schemas, temporary aliases, reserved catalog names, unrecognized context fields and identifiers outside the supported length.

Using the actual fresh PostgreSQL 16.15 namespace of an ordinary role with CREATE on public, 83 declarations retain their exact `postgresql.42P01` reports and 17 acquire the new refutation. PostgreSQL returned `42P01` on both spellings of all 100 statements in that fixture. Controls cover missing and present views, a second missing source, occupied guarded destinations and a registered standalone composite whose copied column is checked against `pg_attribute`.

## Replay

Both scripts pin the upstream input population, the selected source and canonical pairs, and their static reports. Pass the earlier executable via `--baseline` to verify the historical cohort directly. Each script creates an isolated PostgreSQL 16.15 cluster and rolls back the DDL observations.

```sh
python3 -B scripts/check_exclusion_placement_cli.py --binary "$BINARY" --local-bin "$PG_BIN"
python3 -B scripts/check_copy_requirements_cli.py --binary "$BINARY" --local-bin "$PG_BIN"
```

The optional `--report-json FILE` records the paired observations. The exclusion script's `changed()` describes the compact changes. The copy script's `namespace_changes()` describes the additional refutations under the supplied namespace only.
