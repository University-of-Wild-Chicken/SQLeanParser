#!/usr/bin/env python3
"""Compare session lookup with PostgreSQL 16.15 on an isolated cluster."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [14989, 15004, 23805, 23989, 23990, 23991, 23992, 23995, 24025, 24048, 24051, 24055, 24056, 24057, 24151, 24163, 24169, 24189, 24230, 24235, 24274, 24275, 24276, 24280, 24283, 32483]
GENERATED = [463, 585, 587, 589, 591, 592, 595, 596, 597, 605, 607, 608, 610, 612, 614, 615, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 666]
PINS = (
    "dd28a58047b07032899b2475b1ae738dc92dbbab5f2f641a3cb998c6e6e73382",
    "95fd9c291c1419f44493a22e1da6c41bfc9c6e643adec1a75c5b9673e0199328",
    "c8628333c3cfc3994d05cab8471780d105e12e62e5c6679f03fbae076904c1f6",
    "75c0520ec53bc3202c99180c8710ce576aafa3771f6635df629a6f04e916a8af",
)


def changed():
    return changed_inputs(INDICES, {'22023': [23805, 24048, 24051, 24055, 24151], '42602': [24025, 24189, 24230], '42704': [24169, 24274, 24275, 24276, 24280, 24283]})


def previous(row):
    code = row["sessionLookup"]["priorReason"]
    messages = {
        "guc_name": "The setting is outside the registered Boolean USERSET settings",
        "guc_catalog": "This command requires a session settings catalog",
    }
    reason = dict(code=code, message=messages[code])
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


TRACKED = ("default_table_access_method", "default_tablespace", "default_text_search_config",
           "effective_io_concurrency", "max_stack_depth", "temp_buffers", "TimeZone", "lc_time",
           "transaction_isolation", "transaction_read_only", "transaction_deferrable")


def observe(db, ast, query, tracked=TRACKED):
    import psycopg

    def image(conn):
        return dict(conn.execute("SELECT k, current_setting(k) FROM unnest(%s::text[]) k", (list(tracked),)))

    notices = []
    with psycopg.connect(db.info.dsn, autocommit=True, prepare_threshold=None) as client:
        client.execute("LOAD 'plpgsql'")
        before = image(client)
        client.add_notice_handler(lambda msg: notices.append(msg.message_primary))
        try:
            tag = client.execute(query).statusmessage
        except psycopg.Error as exc:
            require(before == image(client), query)
            return dict(state=exc.sqlstate, before=before)
        return dict(state="00000", before=before, after=image(client), warnings=notices, tag=tag)


def inspect(row, native):
    cert = row["sessionLookup"]
    require((cert["sqlstate"] or "00000") == native["state"], (cert, native))
    if native["state"] == "00000":
        require(row["commandTag"] == native["tag"] and row["warnings"] == native["warnings"] and
                row["resultRows"] == [], (row, native))
    else:
        require(cert["after"] is None, cert)
    for side in ("before", "after"):
        if side not in native:
            continue
        state = cert[side]
        actual = {x["name"]: x["current"]["display"] for x in state["entries"] if x["name"] in native[side]}
        require(state["phase"] == "idle" and
                all(native[side][k] == v for k, v in actual.items()), (side, actual, native))
        if side == "after":
            delta = {k for k in native["before"] if native["before"][k] != native["after"][k]}
            require(delta <= actual.keys(), (delta, actual))


def controls(args, db, path):
    sql = "SHOW custom.my_guc"
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL custom.my_guc = 'present'")
        require(db.execute(sql).fetchone() == ("present",), sql)
    item, = typed(args.binary, path, [sql], dict(tables=[], unrelated=[]))
    require("sessionLookup" not in item["static"] and item["static"]["status"] == "unsupported", item)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
