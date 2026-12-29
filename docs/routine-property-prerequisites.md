# ALTER FUNCTION, PROCEDURE and ROUTINE properties

With an explicit tables-only schema the 67 original property commands and their canonical renderings expose `routine-property-prerequisites`. The contract distinguishes a missing argument list from a typed identity and records each requested action in order. It names the `alterObjectState` and `routinePropertyState` obligations, including ownership, support functions and configuration policy where needed.

Under stock PostgreSQL 16.15 parameter registration, 19 commands cannot succeed in any supported inventory. Six repeat a singleton option, four request forbidden procedure attributes, four specify an invalid parallel mode, two use a nonpositive estimate and three refer to absent settings. `CertificateNecessary` and `noCertificate` prove exclusion from the property transition relation. The report gives the obstruction. The first SQLSTATE can still depend on an earlier lookup or ownership failure. The other 48 commands remain conditional. A complete successor snapshot still requires both metadata blocks.

Without a schema all 67 original commands fail with 42883 on the fresh profile. `scripts/check_routine_property_pairs_cli.py` tests both spellings against isolated empty, scalar function, procedure, set-returning function and overloaded catalogs. It compares every SQLSTATE and the stored attributes after successes. The supported special SET forms model configuration stored on the routine. Installing those values at invocation can still fail.

## Updating a routine from its identity

With `"tables":[]` and `alterObjectState`, the checker reads the same search path, input types, ownership and visible overloads as the full transition. The inventory covers all competing functions and procedures. It can establish missing or ambiguous identities, a wrong routine kind, insufficient ownership, option conflicts and invalid attribute values before reading a stored row. A supplied `routinePropertyState` always selects the full checker.

For example, `ALTER FUNCTION f(integer) STRICT COST 1.25` can produce the following field for a target at OID 18304.

```json
{"routinePropertyUpdate":{"oid":18304,"writes":[{"strict":true},{"cost":1.25}]}}
```

Apply the writes in order to that row. An omitted field keeps its old value. A configuration write with a null value deletes the key. Otherwise it replaces the existing value in place or appends a new assignment. A reset of all settings clears the list. The old values are unknown, so the report omits both `catalogUnchanged` and the full output snapshot. A positive ROWS estimate, SUPPORT and SET FROM CURRENT can still require stored or session data. The checker withholds the whole update if any action needs those facts.

[Projected.complete](../SQLean/RoutinePropertyContract/Projection.lean) constructs a full certificate for every legal attribute inventory containing the resolved row. [The write proofs](../SQLean/RoutinePropertyContract/Writes.lean) preserve the target OID and the catalog invariants. [resolution_failure](../SQLean/RoutinePropertyContract/Checker.lean) relates lookup errors to the full check.

The [PostgreSQL 16.15 comparison](../scripts/check_routine_property_projection_cli.py) replays 67 command pairs under five identity inventories. The preceding parser deferred all 335 cases. The new checker accepts 84 and rejects 237. For the 14 remaining cases it needs the target's set-returning flag or support-function information. Every accepted update is applied to the original native rows and compared with the actual stored attributes. Additional checks exercise pre-existing settings, ownership, LEAKPROOF and error order.

PostgreSQL checks a new time zone during ALTER. Both projected and full updates require a recognized zone or an accepted POSIX abbreviation and offset. Other zone names stay conditional until the zone data is known. For example, the test server rejects `SET TIME ZONE 'neverzone'` with `22023` during ALTER. A configuration that names an unknown role may instead fail at invocation.

An explicit search path such as `public, pg_catalog` lets a local type named `text` or `uuid` hide the built-in type. The routine inventory alone cannot exclude such a type. Both checkers defer these signatures. The test creates local enums with both names and verifies that PostgreSQL cannot find the routine whose argument has the built-in type.

A [closed ownership inventory](routine-property-owners.md) can also establish routine identity and authorize the same ordered writes without a separate `alterObjectState`.
