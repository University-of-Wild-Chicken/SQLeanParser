#!/usr/bin/env python3
"""Compare entry paths of installed row triggers to private PG16 firings."""
import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_scalar_calls_cli import typed
from check_plpgsql_source_bodies import complete_definitions
from check_plpgsql_trigger_bodies_cli import TRIGGER_BINDING, trigger_output
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native

# These function bodies retain the downstream DML, including its missing
# relation. A firing in this fixture has a different target relation.
CASES = {
    130: ("wslot", ["roomno"]), 179: ("pslot", ["name"]), 232: ("iface", ["name"]),
    478: ("pslot", ["slotname"]), 507: ("wslot", ["slotname"]), 536: ("pline", ["slotname"]),
    565: ("iface", ["slotname"]), 594: ("hslot", ["slotname", "hubname"]),
    623: ("phone", ["slotname"]), 1137: ("child", ["aid", "val1", "val2"]),
    1233: ("self_ref_trigger", ["id", "parent", "nchildren"]),
    1247: ("self_ref_trigger", ["id", "parent", "nchildren"]),
}
PINS = {
    130: "99910f3ef00841939b29e7a38caaef242e05dfad931cb0bdfce240f9f16c3c53",
    179: "def6108bcb862502f0bc1dbcd75dbf21d41ff2b74237fefc1857748257ea361d",
    232: "64457681939767375e11efc81a2f9560a12e149d769fb6d09270bd8f67500a7b",
    478: "cce12f16c0e39398cc0767347c5a4d588e856736559aaf450269d04ad54a38df",
    507: "d68fc5bd5ad3ca51d3710ebb249f313b03382a5becaa6a94f3539d8b548de718",
    536: "89dce362c1ad0c74275ad39377631077cbf7b6318342b462a124a6b0b61115e5",
    565: "84e78fafcf5a57c95417f8586e03cefcee2916d396a6349c4b2ccd612ef5b4de",
    594: "59042b983a997540a10914e494e38157a2ea83304302b6729c9e0e87c41047bf",
    623: "f44b947f310554889a1046c1324bfa97337d953edacf886c0ac0d51524ca98fc",
    1137: "e13f378e77e0a08266e8e1a9cbed17714fdc2ddcab6ce5225df1028dd7749313",
    1233: "a575b4493e6becc091d4f504793fd154485c8bebbd06e71c379dd14b4fcdbc51",
    1247: "5bc908cf59883cf95fa34a4e3a0a7d966803ad56290cba18347abc2f520bf23a",
}


def sources():
    result = {}
    for (src, _, line, sql), *_ in complete_definitions([])[2]:
        if line not in CASES:
            continue
        name = "triggers" if line >= 1000 else "plpgsql"
        if src == "src/test/regress/sql/" + name + ".sql":
            assert hashlib.sha256(sql.encode()).hexdigest() == PINS[line]
            result[line] = sql
    assert result.keys() == CASES.keys()
    return result


def firings(line):
    if line in (1233, 1247):
        for v in (None, 1):
            row = [1, v, 0]
            yield (None, row, v is not None) if line == 1233 else (row, None, v is not None)
    elif line == 1137:
        for v in (7, None, 8):
            yield [5, 7, 2], [5, v, 2], v != 7 and v is not None
    elif line == 594:
        for x, y in [("s", "h"), ("s", None), (None, None), (None, "i"), ("z", None), ("s", "i")]:
            yield ["s", "h"], [x, y], x == "z" or y == "i"
    else:
        yield ["a"], ["a"], False
        yield ["a"], [None], False
        yield [None], ["a"], False
        yield ["a"], ["A"], True


def check_native(pg, line, sql, timing, old, new, taken):
    target, fields = CASES[line]
    fn = re.search(r"(?i)create function ([a-z_]+)", sql.replace(chr(34), ""))[1]
    kind = "int" if line >= 1000 else "text"
    attrs = [dict(name=f, type=kind, nullable=True) for f in fields]
    table = dict(schema="public", name="probe", exposeUnqualified=True, columns=attrs)
    event = "insert" if old is None else "delete" if new is None else "update"
    site = dict(schema="public", table="probe", operation=event, timing=timing, rowLevel=True)
    def values(row):
        return ",".join("NULL" if cell is None else sql_literal(cell) if isinstance(cell, str) else str(cell)
                        for cell in row)
    decl = ",".join(f + " " + kind for f in fields)
    setup = f"BEGIN; CREATE TABLE probe({decl}); {sql.rstrip(';')};"
    if old is not None:
        setup += f"INSERT INTO probe VALUES({values(old)});"
    setup += f"CREATE TRIGGER tg {timing} {event} ON probe FOR EACH ROW EXECUTE FUNCTION {fn}();"
    if event == "insert":
        fire = f"INSERT INTO probe VALUES ({values(new)})"
    elif event == "delete":
        fire = "DELETE FROM probe"
    else:
        fire = "UPDATE probe SET (" + ",".join(fields) + ")=ROW(" + values(new) + ")"
    output, error = trigger_output(pg, setup + TRIGGER_BINDING + fire +
        " RETURNING row_to_json(probe); ROLLBACK", "42P01" if taken else None)
    binding = dict(json.loads(output[0]), arguments=[])
    if taken:
        assert len(output) == 1 and f'relation "{target}" does not exist' in error, (sql, error)
    else:
        assert len(output) == 2 and json.loads(output[1]) == dict(zip(fields, new or old, strict=True))
    return dict(tables=[table], triggerInvocation=site, triggerBinding=binding,
                triggerImages=dict(old=old, new=new, absentTargets=[target]))


def observations(pg):
    for line, source in sources().items():
        for sql in (source, canonical(source)):
            for timing in ("before", "after"):
                for old, new, taken in firings(line):
                    schema = check_native(pg, line, sql, timing, old, new, taken)
                    yield sql, schema, taken


def verify(path, sql, schema, taken):
    path.write_text(json.dumps(schema))
    for tier, success, failure in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        run = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
        model = json.loads(run.stdout)
        status = "unsupported" if taken is None else failure if taken else success
        assert (run.returncode, model["status"]) == (EXIT_CODES[status], status), (sql, schema, model)
        creation = model.pop("creationAssurance")
        assert creation["status"] == "unsupported" and creation["stage"] == "plpgsql-creation"
        if taken is None:
            assert model["diagnostic"]["code"] == "plpgsql_trigger_images", model
        else:
            assert model["stage"] == "plpgsql-body" and model["triggerInvocationChecked"]
            assert model["controlStage"] == "trigger-firing" and model["controlRule"] == "trigger-images"
            assert model["wholeBodyDiagnostic"]["code"] == "relation_binding"
            assert model["triggerOid"] == schema["triggerBinding"]["triggerOid"]
            if taken:
                assert model["diagnostic"]["code"] == "postgresql.42P01"
                assert model["ifCondition"] and [model["missingTarget"]] == schema["triggerImages"]["absentTargets"]
            else:
                image = "old" if schema["triggerInvocation"]["operation"] == "delete" else "new"
                # On UPDATE these comparisons are UNKNOWN if an operand is
                # null and no disjunct was true. On INSERT and DELETE the
                # predicate is IS NOT NULL, which always returns a Boolean.
                images = schema["triggerImages"]
                update = schema["triggerInvocation"]["operation"] == "update"
                unknown = update and None in images["old"] + images["new"]
                assert model["returnedImage"] == image
                assert model["ifCondition"] is (None if unknown else False)
        if tier == "contract":
            row, = typed(EXE, [sql], path)
            assert row["static"] == {**creation, "bodyAssurance": model}, row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    counts = Counter()
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg, "SHOW server_version_num")) == 160015
        path = Path(tmp) / "schema.json"
        for sql, schema, taken in observations(pg):
            verify(path, sql, schema, taken)
            counts[taken] += 1
            if taken and schema["triggerInvocation"]["timing"] == "before":
                wrong = copy.deepcopy(schema)
                wrong["triggerImages"]["absentTargets"] = []
                verify(path, sql, wrong, None)
                wrong = copy.deepcopy(schema)
                wrong["triggerBinding"]["typeBits"] ^= 1
                verify(path, sql, wrong, None)
                wrong = copy.deepcopy(schema)
                wrong["triggerImages"]["new"] = []
                verify(path, sql, wrong, None)
    assert counts == {False: 124, True: 56}, counts
    print("PostgreSQL 16.15 confirmed 124 skipped arms and 56 missing relations. 84 metadata guards held.")


if __name__ == "__main__":
    main()
