#!/usr/bin/env python3
"""Replay pinned PostgreSQL DDL against the transaction read-only guard."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_session_role_resolution_cli import native, observe, settings
from check_sql_polymorphic_families_cli import assurance

# Formerly conditional DDL under a table list alone. Use the pinned raw
# spellings and AST tags before executing any query in the disposable cluster.
IDS = (
    *range(15, 23), *range(24, 27), *range(28, 31), *range(33, 35), 38, 40,
    *range(42, 47), 52, 55, *range(60, 65), *range(68, 71), *range(72, 76),
    *range(80, 82), *range(85, 87), 89, *range(93, 97), *range(98, 101), *range(102, 104),
    *range(107, 111), 119, *range(121, 123), *range(125, 127), 128, *range(140, 145),
    *range(146, 149), *range(152, 157), *range(158, 167), *range(168, 179), *range(180, 206), *range(208, 224),
    *range(225, 227), *range(228, 232), *range(233, 237), 238, *range(240, 243), *range(244, 246),
    *range(249, 252), *range(255, 260), *range(261, 267), *range(273, 278), *range(279, 287), 288,
    291, *range(293, 298), 302, *range(304, 310), *range(311, 317), 318,
    *range(326, 328), *range(335, 337), *range(341, 343), *range(344, 356), *range(361, 365), 372,
    *range(375, 381), 388, 395, 397, 402, 404,
    406, 408, 410, 412, 414, 416,
    418, 420, 422, 436, *range(439, 444), *range(445, 447),
    491, 493, 496, *range(500, 502), 517, 519,
    521, 523, *range(525, 540), 547, *range(549, 551), *range(552, 564),
    *range(565, 567), 569, *range(572, 579), 580, 582, *range(668, 671),
    673, *range(675, 681), 682, *range(686, 690), *range(693, 699), 702,
    *range(704, 707), 708, 710, 714, *range(718, 722), *range(724, 726),
    *range(733, 737), *range(738, 745), 748, *range(750, 755), *range(756, 770), *range(773, 777),
    *range(778, 796), *range(798, 808), *range(810, 815), *range(816, 830), *range(833, 837), *range(838, 844),
    *range(863, 877), *range(880, 886), *range(887, 890), *range(891, 899), *range(900, 906), 920,
    922, 924, *range(927, 930), *range(931, 936), *range(938, 946), 1012,
    *range(1121, 1123), *range(1125, 1127), 1130, 1133, *range(1138, 1140), 1146,
    1158, *range(1160, 1163), *range(1164, 1166), *range(1167, 1185), *range(1186, 1188), *range(1251, 1258),
    *range(1259, 1261), 1262, 1264, *range(1268, 1276), *range(1277, 1279), *range(1280, 1283),
    *range(1286, 1294), *range(1295, 1297), 1298, *range(1300, 1312), *range(1313, 1315), *range(1316, 1323),
    1329, 1332, 1334, 1336, *range(1340, 1348), 1350,
    *range(1352, 1354), *range(1355, 1363), *range(1366, 1368), 1373, 1377, 1379,
    *range(1381, 1385), *range(1386, 1392), *range(1398, 1401), *range(1402, 1404), 1407, 1411,
    1415, 1422, 1429, *range(1495, 1516), *range(1594, 1618), 1631,
    *range(1906, 1909), 1910, 1913, 1917, 1919, *range(1984, 1990),
    *range(2036, 2043), *range(2044, 2052), 2053, 2057, 2060, 2062,
    *range(2067, 2069), 2072, 2076, *range(2083, 2085), 2088, *range(2091, 2097),
    2099, 2103, 2106, 2109, 2115, 2119,
    2125, *range(2131, 2144), *range(2148, 2152), *range(2153, 2155), 2156, 2158,
    2160, *range(2166, 2170), *range(2171, 2174), *range(2175, 2194), *range(2198, 2201), *range(2203, 2210),
    *range(2211, 2214), *range(2215, 2234), *range(2237, 2239), 2240, *range(2244, 2247), 2248,
    *range(2250, 2264), *range(2266, 2268), *range(2269, 2272), 2274, 2278, 2281,
    *range(2283, 2300), *range(2302, 2304), 2307, *range(2440, 2450), 2454, 2456,
    *range(2458, 2460), *range(2463, 2465), 2466, *range(2468, 2474), *range(2475, 2479), *range(2487, 2489),
    *range(2554, 2566), *range(2567, 2571), *range(2591, 2594), *range(2670, 2675), *range(2682, 2686), *range(2795, 2797),
    2798, 2800, *range(2802, 2810), *range(2813, 2815), *range(2828, 2830), *range(2831, 2834),
    2840, 2842, *range(2844, 2871), *range(2872, 2883), 2885, *range(2887, 2898),
    *range(2900, 2942), 2944, *range(2947, 2952), *range(2953, 2964), 2967, *range(2972, 2978),
    *range(2984, 2999), *range(3000, 3012), *range(3016, 3020), 3021, *range(3023, 3033), *range(3034, 3037),
    *range(3038, 3049), 3051, *range(3053, 3068), 3069, *range(3077, 3079), 3080,
    3082, *range(3084, 3097), *range(3101, 3107), 3108, 3112, *range(3114, 3117),
    *range(3118, 3122), *range(3123, 3125), *range(3181, 3221), *range(3222, 3249), *range(3250, 3276), *range(3279, 3281),
    *range(3282, 3321), *range(3325, 3330), *range(3344, 3350), *range(3351, 3358), *range(3360, 3369), *range(3371, 3381),
    *range(3383, 3393), *range(3394, 3400), 3401, *range(3403, 3411), 3412, 3416,
    *range(3419, 3435), 3437, 3503, 3506, 3509, *range(3535, 3548),
    *range(3549, 3553), *range(3555, 3579), *range(3768, 3780), *range(3781, 3783), *range(3793, 3795), *range(3796, 3799),
    *range(3800, 3803), *range(4032, 4034), 4036, *range(4042, 4044), *range(4046, 4058), *range(4061, 4074),
    *range(4075, 4097), *range(4108, 4125), *range(4140, 4150), 4151, *range(4153, 4155), *range(4168, 4172),
    *range(4173, 4177), *range(4179, 4198), 4200, 4202, 4205, 4208,
    4211, 4214, 4217, *range(4219, 4227), 4256, 4266,
    *range(4269, 4271), 4274, 4278, 4280, *range(4283, 4285), *range(4296, 4298),
    *range(4299, 4302), *range(4303, 4306), 4307, 4309, 4311, *range(4313, 4319),
    *range(4320, 4324), *range(4325, 4327), *range(4328, 4335), *range(4341, 4344), *range(4445, 4465), *range(4466, 4473),
    4475, *range(4482, 4492), *range(4493, 4498), *range(4499, 4539), *range(4542, 4545), *range(4546, 4549),
    4564, *range(4584, 4588), *range(4589, 4592), 4728, 4741, 4751,
    4757, *range(4765, 4771), *range(4775, 4785), *range(4786, 4811), *range(6465, 6472), 16162,
    16191, *range(16194, 16198), *range(16913, 17251), *range(17252, 17303), *range(18212, 18215), 18217,
    *range(18225, 18229)
)
PIN = "3eea93e41865fb9c5da2ae0019a7cfa758e697c630aed728c2f34fb9f67432c0"


def replay(binary, db, path, state, baseline):
    grammar = probes() + probes(True)
    env = dict(tables=[], sessionSettings=state)
    texts = [grammar[i]["sql"] for i in IDS]
    left = typed(binary, path, texts, env)
    pairs = [(i, text, item["canonical"], next(iter(item["ast"])))
             for i, text, item in zip(IDS, texts, left, strict=True)]
    require(len(set(IDS)) == 2151 and digest(pairs) == PIN, "changed DDL input pairs")
    require(db.execute("SHOW transaction_read_only").fetchone() == ("on",), "expected read-only transaction")
    right = typed(binary, path, [r[2] for r in pairs], env)
    counts = Counter()
    for (_, text, form, kind), a, b in zip(pairs, left, right, strict=True):
        doc = a["static"]
        require(a["ast"] == b["ast"] and doc == b["static"], (text, a, b))
        if baseline:
            require(doc["status"] == "unsupported" or
                    (kind == "roleDDL" and doc["diagnostic"]["code"] == "postgresql.25006"), (text, doc))
            counts[doc["status"]] += 1
            continue
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.25006" and
                doc["refutation"] == "transaction-read-only" and
                not any(k.startswith("output") for k in doc), (text, doc))
        for q in (text, form):
            checked_report(binary, path, q, doc)
            require(native(db, q) == "25006", q)
        counts[kind] += 1
    if baseline:
        require(counts == {"unsupported": 1755, "invalid": 396}, counts)
    else:
        require(len(counts) == 48, counts)
    print("Read-only DDL", len(pairs), "pairs", counts if baseline else len(counts))


def controls(binary, db, path, state):
    env = dict(tables=[], sessionSettings=state)
    # These commands either pass the utility check or analyze a child
    # before reaching it. ALTER SYSTEM is deliberately never executed.
    for q in ["ALTER SYSTEM RESET ALL", "CALL missing()", "DO 'BEGIN NULL; END'",
              "CLOSE ALL", "SHOW transaction_read_only", "EXPLAIN SELECT 1",
              "CREATE TABLE t AS SELECT * FROM absent_source", "SELECT * INTO t FROM absent_source"]:
        item, = typed(binary, path, [q], env)
        require(item["static"].get("refutation") != "transaction-read-only", item)
    for q in ["CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1'",
              "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'",
              "CREATE VIEW v AS SELECT 1 AS x", "TRUNCATE TABLE missing", "CREATE TEMP TABLE t (i int)"]:
        item, = typed(binary, path, [q], env)
        doc = item["static"]
        require(doc["diagnostic"]["code"] == "postgresql.25006", (q, doc))
        for sql in (q, item["canonical"]):
            if "LANGUAGE plpgsql" in q:
                for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                    body = assurance(binary, sql, tier, path)
                    creation = body.pop("creationAssurance")
                    require(creation["status"] == status and creation["diagnostic"] == doc["diagnostic"]
                            and creation["stage"] == "plpgsql-creation", creation)
                    require(body["stage"] == "plpgsql-body" and body.get("refutation") != "transaction-read-only", body)
                    if tier == "contract":
                        require(doc == dict(creation, bodyAssurance=body), (q, body, creation, doc))
            else:
                checked_report(binary, path, sql, doc)
            require(native(db, sql) == "25006", sql)
    for key in ("omit", "default", "off", "wrong-kind", "failed", "recovery", "actor"):
        image = deepcopy(state)
        row, = [e for e in image["entries"] if e["name"] == "transaction_read_only"]
        if key == "omit":
            image["entries"].remove(row)
        elif key == "default":
            row["name"] = "default_transaction_read_only"
        elif key == "off":
            row["current"]["display"] = "off"
        elif key == "wrong-kind":
            row["vartype"] = "string"
        elif key == "failed":
            image["phase"] = "failed"
        elif key == "recovery":
            image["recovery"] = True
        else:
            image["authenticated"] = "absent"
        item, = typed(binary, path, ["ALTER SCHEMA missing OWNER TO CURRENT_USER"], dict(env, sessionSettings=image))
        require(item["static"]["status"] == "unsupported", (key, item))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PG16.15")
        login = observe(db)
        with db.transaction(force_rollback=True):
            db.execute("SET TRANSACTION READ ONLY")
            image = settings(db, login)
            path = Path(tmp) / "session.json"
            if not args.baseline:
                controls(args.binary, db, path, image)
            replay(args.binary, db, path, image, args.baseline)


if __name__ == "__main__":
    main()
