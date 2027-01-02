# Conditional effects of named SQL cursors

With only `{"tables":[]}`, a statement such as
`FETCH BACKWARD 2 FROM c` specifies an operation but leaves its portal
unknown. The `sqlean-pg16-named-cursor-v0.1` profile certifies the
conditional operation. The report retains the [session
requirements](cursor-contract.md#session-requirements) in
`staticContract` and adds a `cursorEffect`.

```json
{
  "kind": "conditional-named-cursor",
  "command": "fetch",
  "name": "c",
  "direction": "backward",
  "count": 2,
  "requiresScanPermission": true,
  "whenAbsent": "excluded",
  "whenBound": "advance",
  "descriptor": "bound-portal",
  "otherPortals": "preserve-order-and-revalidate"
}
```

The effect has status `valid` in contract mode and `checked` in checked
mode. A caller still has to discharge the prerequisites before applying
it. The cursor must be ready in a live session. The supplied position
must permit the scan or the portal must be scrollable. The declaration,
descriptor and registry must validate before and after the step. A
null count means ALL. MOVE changes position without returning fields.
CLOSE removes the named portal. FETCH inherits its descriptor from that
portal, so the conditional report omits output columns and collations.
It also omits `outputCursorState` for all three commands.

The [Lean specification](../SQLean/CursorContract/Scan.lean) proves
that the prerequisites are necessary and sufficient for a complete
cursor certificate. It determines the successor and output uniquely
and preserves every other name's entries in order. The
[checker](../SQLean/CursorContract/ScanJson.lean) constructs an example
with an independently checked scrollable VALUES cursor to prove that
the operation can succeed. The empty active registry is a counterexample
to unconditional acceptance. Neither example supplies state to the caller.

## Supplying the state

A full `cursorState` takes precedence. A separate `cursorPortals`
inventory retains its existing checks, including rejection of missing
names and deferral when a position matters. Phase-only session input
also retains its previous handling. The conditional profile accepts
only the table snapshot and optional empty raw-mode variable list
with no parameter declarations. Omitting the schema selects the fresh
database profile, where all three named operations fail with `34000`
if the cursor does not exist. CLOSE ALL keeps its previous rule.
With a nonempty table snapshot, DECLARE can instead derive a
[conditional opening](cursor-contract.md#conditional-declarations).

## PostgreSQL 16.15 comparison

The [gate](../scripts/check_cursor_scan_effects_cli.py) compares all
283 distinct cursor statements in the vendored SQL population. Under
the same table-only input, 142 FETCH commands, 12 MOVE commands and
30 named CLOSE commands gain conditional effects. The other 99 keep
their previous reports. All 184 earlier `cursor_environment` reports
are reproduced from the retained contract and checked against the
preceding digest.

The gate runs each of the 184 originals and canonical forms in five
separate rollback transactions under an ordinary role. It checks the
actual full-state judgment, result descriptor, returned values,
surviving portals and the next fetch from each surviving cursor.

| Supplied portal | Executions | PostgreSQL outcome |
| --- | ---: | --- |
| Absent | 368 | 368 missing cursor errors (`34000`) |
| SCROLL before the first row | 368 | 368 successful commands |
| NO SCROLL before, on the first row or after the last row | 1,104 | 768 successes and 336 backward-scan errors (`55000`) |

The [generated cursor gate](../scripts/check_cursor_requirements_cli.py)
checks all 94 adjacent grammar cases. That population overlaps the
kinds of command above and is counted separately.

```sh
python3 scripts/check_cursor_scan_effects_cli.py --local-bin "$PG_BIN"
python3 scripts/check_cursor_scan_effects_cli.py --binary "$PRIOR" --baseline --local-bin "$PG_BIN"
```
