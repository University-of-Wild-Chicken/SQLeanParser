#!/usr/bin/env python3
"""Compare previously unbound PG16 setting statements against fresh autocommit sessions."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import locale
import resource
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ASSURANCE, EXE, EXIT_CODES
from check_postgresql_cli import connection, sql_identifier, sql_literal
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_session_guc_cli import canon, observed, psql, seed, value
from check_vendored_postgresql_cli import vendored_sources


PROFILE = "sqlean-pg16-session-settings-v0.1"
COHORT = "8b35167061781c9d832b49f1d805c13f72cef788fc99c06abe2e723c92edd965"
# The December 11 binary checked this same cohort with the projected session
# catalog. Each character is the first letter of valid, invalid or unsupported
# in ascending SQL SHA-256 order. COHORT fixes all 659 keys before the join.
PRIOR_BINARY = "5f76d840a8076ccbe9042b7da845eb5b7788a53855832e0285f2637730490662"
PRIOR_RESULTS = (
    "vvvvvuvuiuviuuvvuuuiivviuvvviuvuvvivvvvvuiiivuiuvvvuiviivvivvvvvvvvvvivvuvuuvuvviiviiiuvuvviivuivvvu"
    "uvvvivuuiiuviviuvvvvivvvvivvvuvuuvuvuiviiuvuvvviuuvivvuiivvvivuiviuiuvivvviuuivivvivvuviuvvvuvvvivvv"
    "vvvviuivuviviviuvuiuviviuuiivvvuvvviuuvuiiviivvvvuuuvviviivviviuvvvuuvviiuvvuivivvuuvuvvvvvvvvviuvvv"
    "vvuuvuuiiuivuuiiuuvuvvvuiiuvvvuiuvvvivuvvuviivvivvvvviuiiuvvvvviivviiviuviviiuvvvvuuvuiuuivuuvvvvvvi"
    "vviuiivuvvvvivvvuvviviiiuivvuvvuviivvvvuiuvivvviuivuuuivvivvuvvivvvuuvvviiviiviiuuiivuuivvvuvvvivuii"
    "vvuvvvvuuvvuvviiuvuiiiiuiuvvvivuvivivvivvvuivvviuvvuviiuivivvviviuuvuvvvivvivvvvvvuuiuiivviivvuviuvu"
    "vuuiuvvuivuvvivuviuvuviuuvuvivvvvivvvvvivuivvuvviiivvvuuvvv"
)
# The preceding projected snapshot had exactly these gaps, indexed after
# sorting the frozen SQL hashes. The digest binds the other 635 statuses,
# SQLSTATEs and rendering hashes, including the 130 newer decisions that
# PRIOR_RESULTS does not protect.
PROJECTED_BINARY = "67392043e9ee1654fc12962063cde52dad88beabaa9207a751932eb1b0a37570"
PROJECTED_DIGEST = "0404e3206d2edc58564be4af83761c548f13cc2b1431680926d8c4ca1f872911"
PROJECTED_GAPS = {16, 29, 45, 72, 75, 77, 88, 99, 106, 141, 175, 273, 306, 323, 357, 382,
                  448, 451, 453, 460, 497, 599, 626, 641}
QUOTED_LISTS = {"session_preload_libraries", "output_plugin_libraries"}
KEYWORD_LISTS = {"restrict_nonsystem_relation_kind", "createrole_self_grant"}
POSIX_ZONES = ["UTC-2", "CST7CDT,M4.1.0,M10.5.0"]

FAMILIES = {"SET": "VariableSetStmt", "RESET": "VariableSetStmt", "SHOW": "VariableShowStmt"}
TX = {"transaction_isolation", "transaction_read_only", "transaction_deferrable"}
ROLES = {"role", "session_authorization", "is_superuser"}
CONTROLS = [
    ("SET min_parallel_table_scan_size TO '4kB'", "0"),
    ("SET min_parallel_table_scan_size TO '12kB'", "16kB"),
    ("SET min_parallel_index_scan_size TO '20kB'", "16kB"),
    ("SET min_parallel_table_scan_size TO 128", "1MB"),
    ("SET vacuum_cost_delay TO '1.125ms'", "1125us"),
    ("SET vacuum_cost_delay TO '1000us'", "1ms"),
    ("SET vacuum_cost_delay TO '100ms'", "100ms"),
    ("SET vacuum_cost_delay TO '101ms'", None),
    ("SET extra_float_digits TO -15", "-15"),
    ("SET extra_float_digits TO -16", None),
    ("SET hash_mem_multiplier TO 1000", "1000"),
    ("SET hash_mem_multiplier TO 1001", None),
    ("SET default_statistics_target TO 0", None),
    ("SET max_parallel_workers_per_gather TO -1", None),
    ("SET debug_parallel_query TO 'yes'", "on"),
    ("SET compute_query_id TO 'false'", "off"),
    ("SET synchronous_commit TO '1'", "on"),
    ("SET icu_validation_level TO debug", "debug2"),
    ("SET plpgsql.extra_warnings TO 'NoNe'", "NoNe"),
    ("SET max_stack_depth TO '100 kB'", "100kB"),
    ("SET max_stack_depth TO '99kB'", None),
    ("SET default_table_access_method TO 'HEAP'", None),
    ("SET temp_buffers = 99", None),
    ("SET temp_buffers TO '1 MB'", "1MB"),
    ("SET wal_skip_threshold TO '2 MB'", "2MB"),
    ("SET debug_discard_caches TO -1", None),
    ("SET debug_discard_caches TO '1kB'", None),
    ("SET wal_skip_threshold TO -1", None),
    ("SET output_plugin_libraries TO foo, 'a-b'", 'foo, "a-b"'),
    ("SET session_preload_libraries TO 'a,b'", '"a,b"'),
    ("SET restrict_nonsystem_relation_kind TO view, 'foreign-table'", "view, foreign-table"),
    ("SET restrict_nonsystem_relation_kind TO 'table'", None),
    ("SET createrole_self_grant TO 'Set, INHERIT'", "Set, INHERIT"),
    ("SET createrole_self_grant TO 'admin'", None),
    ("SET lc_numeric = 'POSIX'", "POSIX"),
    ("SET TIME ZONE 'utc-2'", "UTC-2"),
]


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def initial_cohort(rows):
    """Reconstruct the original 659 by syntax, independently of today's judgments.

    The legacy checker used guc_catalog for SET outside its three Boolean
    names and for dotted SHOW/RESET. The immutable input digest below
    prevents changing that selection by altering a node tag or spelling.
    """
    selected = []
    for row in rows:
        if row.get("native") != "accepted" or row["nativeNodeOrState"] not in FAMILIES.values():
            continue
        sql = row["sql"]
        tag, names = sql.split()[0].upper(), targets(sql)
        require(FAMILIES.get(tag) == row["nativeNodeOrState"], sql)
        if (tag == "SET" and names.isdisjoint({"enable_seqscan", "enable_indexscan", "enable_hashjoin"})
                or any("." in name for name in names)):
            selected.append(row)
    keys = sorted(sha(r["sql"]) for r in selected)
    require(len(selected) == len(set(keys)) == 659 and sha("".join(keys)) == COHORT, "setting cohort changed")
    return selected


def population(corpus):
    rows = initial_cohort(corpus["rows"])
    referenced = {loc[0] for row in rows for loc in row["locations"]}
    files = {k: path.read_text() for k, path, _ in vendored_sources()
             if k in referenced}
    for row in rows:
        sql = row["sql"]
        require(row["locations"] and all(files[f][a:b] == sql for f, _, a, b in row["locations"]),
                "setting source location mismatch")
    return rows


def targets(sql):
    """Read the affected names from the pinned originals, independent of the derived successor."""
    found = re.match(r'(?i)(?:SET|RESET|SHOW)\s+(?:(?:LOCAL|SESSION(?!\s+AUTHORIZATION))\s+)?'
                     r'((?:[a-z_0-9]+|"[^"]+")(?:\.(?:[a-z_0-9]+|"[^"]+"))*)', sql)
    require(found, sql)
    name = found[1].lower().replace('"', '')
    if name in ("session", "session_authorization", "role"):
        return ROLES
    if name in ("characteristics", "transaction") or name.startswith("default_transaction_"):
        return TX | {"default_" + key for key in TX}
    return {{"time": "timezone", "xml": "xmloption"}.get(name, name)}


def locale_fact(setting, spelling):
    """Observe the local backend host's libc before creating replay threads."""
    category = getattr(locale, setting.upper())
    previous = locale.setlocale(category)
    try:
        locale.setlocale(category, spelling)
        installed = True
    except locale.Error:
        installed = False
    finally:
        locale.setlocale(category, previous)
    return dict(setting=setting, spelling=spelling, installed=installed)


def hook_catalog(pg):
    """The private server inherits its stack limit from the replay process.
    Each comparison starts a new connection, with no prior local buffer use.
    """
    methods = json.loads(observed(pg, "SELECT json_object_agg(amname,amtype) FROM pg_am;"))
    require(set(methods.values()) == {"t", "i"}, methods)
    stack = resource.getrlimit(resource.RLIMIT_STACK)[0]
    if stack == resource.RLIM_INFINITY:
        # A finite representable bound above the largest GUC value.
        stack = (2**31 + 512) * 1024
    return dict(tableMethods=sorted(m for m, kind in methods.items() if kind == "t"),
                indexMethods=sorted(m for m, kind in methods.items() if kind == "i"),
                tablespaces=json.loads(observed(pg,
                    "SELECT json_agg(spcname ORDER BY spcname) FROM pg_tablespace;")),
                locales=[locale_fact(n, v) for n in ("lc_time", "lc_numeric", "lc_messages", "lc_monetary")
                         for v in ("C", "POSIX", "tr_TR")],
                stackLimitBytes=stack, tempBuffersUsed=False)


def with_hooks(pg, state):
    state = deepcopy(state)
    state["hooks"] = hook_catalog(pg)
    for e in state["entries"]:
        name = e["name"].lower()
        if name in QUOTED_LISTS | KEYWORD_LISTS:
            e.update(listInput=True, listQuote=name in QUOTED_LISTS)
    # pg_timezone_names omits POSIX specifications. Validate the strings
    # independently as time-zone operands, without issuing any SET command.
    for zone in POSIX_ZONES:
        require(observed(pg, f"SELECT timezone({sql_literal(zone)}, TIMESTAMPTZ '2000-01-01 00:00 UTC') "
                         "IS NOT NULL;") == "t", zone)
        if zone not in state["timeZones"]:
            state["timeZones"].append(zone)
    return state


def snapshot(pg, rows):
    state = seed(pg)
    # Keep every affected entry plus the settings consulted when resolving
    # unqualified names. A partial projection cannot justify SHOW/RESET ALL.
    names = {"quote_all_identifiers", "search_path"}.union(*(targets(row["sql"]) for row in rows))
    state["allSettings"] = False
    state["entries"] = [e for e in state["entries"] if e["name"].lower() in names]
    # PostgreSQL 16 still exposes this retired Boolean via SHOW but omits it
    # from pg_settings. Its check hook rejects every true spelling with 0A000.
    known = {e["name"].lower() for e in state["entries"]}
    if "default_with_oids" in names and "default_with_oids" not in known:
        current = value(observed(pg, "SHOW default_with_oids;"))
        require(current["display"] == "off", current)
        state["entries"].append(dict(name="default_with_oids", context="user", vartype="bool",
            min=0, max=0, unit="", enums=[], listInput=False, listQuote=False, showAll=False,
            resetAll=True, readRestricted=False, description=None,
            current=current, onCommit=current, onRollback=current, reset=current))
        known.add("default_with_oids")
    # Test absence even for names invisible in pg_settings. Unloaded modules
    # contribute placeholders here, while PL/pgSQL has reserved its prefix.
    state["closedNames"] = sorted(names - known)
    named = ",".join(map(sql_literal, state["closedNames"]))
    require(observed(pg, f"SELECT count(*) FROM unnest(ARRAY[{named}]::text[]) AS t(n) "
                     "WHERE current_setting(n,true) IS NOT NULL;") == "0", "incomplete settings projection")
    zones = json.loads(observed(pg, "SELECT json_agg(name ORDER BY name) FROM pg_timezone_names;"))
    state["timeZones"] = [z for z in zones if any(z.lower() in r["sql"].lower() for r in rows
                                                 if "zone" in r["sql"].lower())]
    return state


BOOTSTRAP_ZONES = ["UTC", "Europe/Helsinki", "Europe/London", "Europe/Moscow",
                   "America/New_York", "America/Chicago", "Asia/Tokyo",
                   "UTC-2", "CST7CDT,M4.1.0,M10.5.0"]


def fresh_inventory(pg, rows):
    """Observe the bootstrap session. No fixture roles, extra grants or settings."""
    names = {"quote_all_identifiers", "search_path"} | ROLES | TX | {"default_" + n for n in TX}
    names.update(*(targets(row["sql"]) for row in rows))
    if "timezone" in names:
        for zone in BOOTSTRAP_ZONES:
            require(observed(pg, f"SET TIME ZONE {sql_literal(zone)}; SHOW TimeZone;") == zone, zone)
    selected = ",".join(map(sql_literal, sorted(names)))
    data = json.loads(observed(pg, f"""
        SELECT json_agg(row_to_json(e) ORDER BY name) FROM (
          SELECT name, context, vartype, min_val, max_val, unit, enumvals, short_desc,
                 current_setting(name) AS display, setting IS NOT DISTINCT FROM reset_val AS at_reset
          FROM pg_settings WHERE lower(name) IN ({selected})
        ) e;"""))
    readable = set(json.loads(observed(pg, """
        SET ROLE pg_read_all_data;
        SELECT json_agg(name) FROM pg_settings;""")))
    entries = {}
    for e in data:
        n = e["name"].lower()
        require(e["at_reset"], ("non-default bootstrap setting", n))
        def bound(key):
            v = e[key] or ""
            return int(v) if v.lstrip("-").isdigit() else 0
        image = value(e["display"])
        entries[n] = dict(name=e["name"], context=e["context"], vartype=e["vartype"],
                          min=bound("min_val"), max=bound("max_val"), unit=e["unit"] or "",
                          enums=e["enumvals"] or [], description=e["short_desc"],
                          listInput=n in {"datestyle", "search_path"}, listQuote=n == "search_path",
                          showAll=True, resetAll=n not in TX, readRestricted=e["name"] not in readable,
                          current=image, onCommit=image, onRollback=image, reset=image)
    absent = json.loads(observed(pg, f"""
        SELECT json_object_agg(n,current_setting(n,true)) FROM unnest(ARRAY[{selected}]) AS t(n)
        WHERE NOT EXISTS (SELECT FROM pg_settings WHERE lower(name)=n);"""))
    for n, (context, kind) in {"role": ("user", "string"), "session_authorization": ("user", "string"),
                               "is_superuser": ("internal", "bool"), "default_with_oids": ("user", "bool")}.items():
        if n not in absent:
            continue
        image = value(absent.pop(n))
        entries[n] = dict(name=n, context=context, vartype=kind, min=0, max=0, unit="", enums=[],
                          description=None, listInput=False, listQuote=False, showAll=False,
                          resetAll=n == "default_with_oids", readRestricted=False,
                          current=image, onCommit=image, onRollback=image, reset=image)
    require(all(v is None for v in absent.values()), ("unaccounted hidden setting", absent))
    roles = json.loads(observed(pg, """
        SELECT json_agg(json_build_object('name',r.rolname, 'superuser',r.rolsuper,
          'readAllSettings',pg_has_role(r.oid,'pg_read_all_settings','USAGE'),
          'parameterGrants',(SELECT coalesce(json_agg(name ORDER BY name),'[]') FROM pg_settings
                             WHERE context='superuser' AND has_parameter_privilege(r.oid,name,'SET')),
          'catalogTextSearch',(SELECT json_agg(cfgname ORDER BY cfgname) FROM pg_ts_config
                               WHERE cfgnamespace='pg_catalog'::regnamespace
                                 AND has_schema_privilege(r.oid,cfgnamespace,'USAGE')),
          'settable',(SELECT json_agg(q.rolname ORDER BY q.rolname) FROM pg_roles q
                      WHERE pg_has_role(r.oid,q.oid,'SET'))) ORDER BY r.rolname)
        FROM pg_roles r;"""))
    keywords = json.loads(observed(pg, "SELECT json_agg(word ORDER BY word) FROM pg_get_keywords() WHERE catcode <> 'U';"))
    return dict(entries=entries, roles=roles, quoteKeywords=keywords, authenticated=observed(pg, "SELECT session_user;"))


def fresh_projection(inventory, names, result):
    """Check all projected metadata, including grants, identity and dependent settings."""
    required = names | ROLES | {"search_path", "quote_all_identifiers"}
    if required & (TX | {"default_" + key for key in TX}):
        required |= TX | {"default_" + key for key in TX}
    before = {n: e for n, e in inventory["entries"].items() if n in required}
    if result["status"] == "invalid":
        return before
    state = result["outputSessionSettings"]
    roles = [{**r, "parameterGrants": [k for k in r["parameterGrants"] if k.lower() in before]}
             for r in inventory["roles"]]
    require({k: v for k, v in state.items() if k != "entries"} == dict(
        phase="idle", snapshotTaken=False, recovery=False, authenticated=inventory["authenticated"],
        roles=roles, quoteKeywords=inventory["quoteKeywords"], allSettings=False,
        reservedPrefixes=["plpgsql"], timeZones=BOOTSTRAP_ZONES if "timezone" in names else [],
        closedNames=sorted(names - before.keys())),
        ("wrong bootstrap session projection", names))
    after = {e["name"].lower(): e for e in state["entries"]}
    require(len(after) == len(state["entries"]) and set(after) == required, ("wrong setting inventory", names))
    for n, e in after.items():
        old = before.get(n)
        if old is None:
            old = dict(name=n, context="user", vartype="placeholder", min=0, max=0, unit="", enums=[],
                       listInput=False, listQuote=False, showAll=False, resetAll=True,
                       readRestricted=False, description=None, reset=value(""))
        require(all(e[k] == v for k, v in old.items() if k not in {"current", "onCommit", "onRollback"}),
                ("wrong setting metadata", n, e, old))
    return before


def parse(exe, schema, sql, canonical):
    proc = subprocess.run([exe, "--postgres-typed", "--schema", schema], input=sql, text=True,
                          capture_output=True, timeout=30, check=True)
    item, = json.loads(proc.stdout)["statements"]
    require(item["canonical"] == canonical and "guc" in item["ast"], sql)
    answer = item["static"]
    status = answer["status"]
    require(answer["profile"] == PROFILE and answer["assurance"] == "declarative", (sql, answer))
    if status == "valid":
        output = answer["outputSessionSettings"]
        require(answer["evidence"] == "declarative-derivation" and output["phase"] == "idle", (sql, status))
        source = json.loads(schema.read_text())["sessionSettings"]
        require(all(output.get(k) == source.get(k) for k in ("hooks", "timeZones")),
                (sql, "changed backend check-hook metadata"))
    else:
        require(status in ("unsupported", "invalid") and answer["evidence"] == "none", (sql, status))
    return answer


def native(pg, sql, names, *, buffers=False):
    # Never send surrounding fixture SQL or a psql meta-command. Each setting
    # gets a new backend so that no change can feed the next input.
    require(not re.search(r"[\\\r\n;]", sql.removesuffix(";")) and sql.split()[0].upper() in FAMILIES, sql)
    named = ",".join(map(sql_literal, sorted(names)))
    setup = ("CREATE TEMP TABLE local_buffer_use(x int); INSERT INTO local_buffer_use VALUES (1);\n"
             if buffers else "")
    proc = psql(pg, setup + sql.removesuffix(";") + ";\n\\echo :SQLSTATE\n" +
                f"SELECT json_object_agg(n, current_setting(n,true)) FROM unnest(ARRAY[{named}]) AS t(n);")
    require(proc.returncode == 0, (sql, proc.stderr))
    *rows, state, after = proc.stdout.splitlines()
    require(re.fullmatch("[0-9A-Z]{5}", state), (sql, proc.stdout))
    warnings = [line.removeprefix("WARNING:  ") for line in proc.stderr.splitlines() if line.startswith("WARNING:")]
    return state, json.loads(after), rows, warnings


def compare(pg, sql, names, result, before, *, buffers=False):
    state, after, rows, warnings = native(pg, sql, names, buffers=buffers)
    status = result["status"]
    if status == "valid":
        require(state == "00000" and result["commandTag"] == sql.split()[0].upper(),
                (sql, state, result["commandTag"]))
        require(result["warnings"] == warnings and result["resultRows"] == [[r] for r in rows],
                (sql, warnings, result["warnings"], rows))
        entries = {e["name"].lower(): e for e in result["outputSessionSettings"]["entries"]}
        require(set(entries) - names == set(before) - names, (sql, "unexpected setting set"))
        for n, e in entries.items():
            if n not in names:
                require(before[n] == e, (sql, n, "unrelated setting changed"))
            else:
                require(e["current"] == e["onCommit"] == e["onRollback"], (sql, n))
        expected = {n: entries[n]["current"]["display"] if n in entries else None for n in names}
        require(after == expected, (sql, after, expected))
    elif status == "invalid":
        require(state != "00000" and result["diagnostic"]["code"] == "postgresql." + state,
                (sql, state, result["diagnostic"]))
        require(after == {n: before[n]["current"]["display"] if n in before else None for n in names},
                (sql, "rejected command changed a setting", after))
    return {"sqlstate": state, "values": after, "warnings": warnings, "rows": rows}


def replay(pg, exe, schema, before, row):
    sql, canonical = row["sql"], row["canonical"]
    original = parse(exe, schema, sql, canonical)
    rendered = parse(exe, schema, canonical, canonical)
    require(original == rendered, (sql, canonical, "different contract outcomes"))
    status = original["status"]
    receipt = {"sqlSha256": sha(sql), "canonicalSha256": sha(canonical), "status": status,
               "source": row["locations"][0][0], "line": row["locations"][0][1]}
    if status != "valid":
        receipt["diagnostic"] = original["diagnostic"]["code"]
    if status == "unsupported":
        return receipt
    names = targets(sql)
    receipt["native"] = compare(pg, sql, names, original, before)
    receipt["canonicalNative"] = compare(pg, canonical, names, rendered, before)
    require(receipt["native"] == receipt["canonicalNative"], (sql, receipt))
    return receipt


def baseline(results):
    codes = {"v": "valid", "i": "invalid", "u": "unsupported"}
    transitions = Counter()
    keys = sorted(r["sqlSha256"] for r in results)
    require(sha("".join(keys)) == COHORT, "setting comparison population changed")
    for row, code in zip(sorted(results, key=lambda r: r["sqlSha256"]), PRIOR_RESULTS, strict=True):
        old, new = codes[code], row["status"]
        require(old == "unsupported" or old == new, ("lost session decision", row["sqlSha256"], old, new))
        transitions[old + "/" + new] += 1
    require(transitions["unsupported/valid"] >= 123 and transitions["unsupported/invalid"] >= 7,
            "missing new session decisions")
    return {"parserSha256": PRIOR_BINARY, "transitions": transitions}


def supplied_comparison(results):
    ordered = sorted(results, key=lambda row: row["sqlSha256"])
    require(sha("".join(row["sqlSha256"] for row in ordered)) == COHORT,
            "supplied settings cohort changed")
    previous = [{key: row[key] for key in ("sqlSha256", "canonicalSha256", "status", "diagnostic")
                 if key in row} for i, row in enumerate(ordered) if i not in PROJECTED_GAPS]
    new = Counter(row["status"] for i, row in enumerate(ordered) if i in PROJECTED_GAPS)
    require(len(previous) == 635 and
            sha(json.dumps(previous, sort_keys=True, separators=(",", ":"))) == PROJECTED_DIGEST,
            "lost a previously checked explicit session result")
    require(new == {"valid": 17, "invalid": 7}, ("settings hook frontier", new))
    return dict(parserSha256=PROJECTED_BINARY, priorResultsSha256=PROJECTED_DIGEST,
                preserved=len(previous), resolved=new)


def check_controls(pg, exe, schema, before):
    for sql, wanted in CONTROLS:
        expected = "invalid" if wanted is None else "valid"
        canonical = canon(exe, sql) + ";"
        names = targets(sql)
        for spelling in (sql, canonical):
            result = parse(exe, schema, spelling, canonical)
            require(result["status"] == expected, (sql, result.get("diagnostic")))
            observation = compare(pg, spelling, names, result, before)
            if wanted is None:
                require(observation["sqlstate"] == "22023", (sql, observation))
            else:
                require(list(observation["values"].values()) == [wanted], (sql, observation))


def check_tiers(exe, schema, sql, expected):
    """Check the same session transition through the two public assurance modes."""
    for tier in ("contract", "checked"):
        status = expected["status"]
        if tier == "checked":
            status = {"valid": "checked", "invalid": "rejected"}.get(status, status)
        proc = subprocess.run([exe, "--assurance", tier, "--schema", schema], input=sql,
                              text=True, capture_output=True, timeout=30)
        result = json.loads(proc.stdout)
        require(proc.returncode == EXIT_CODES[status] and result["status"] == status
                and result["profile"] == PROFILE and result["assurance"] == ASSURANCE[tier],
                (sql, tier, proc.stderr, result.get("diagnostic")))
        for field in ("commandTag", "warnings", "resultRows", "outputColumns", "outputSessionSettings", "diagnostic"):
            require(result.get(field) == expected.get(field), (sql, tier, field))


def check_hook_changes(pg, exe, schema, rows, previous, state, before):
    """Check omissions, real backend changes and malformed snapshots separately."""
    def write(snapshot_state):
        schema.write_text(json.dumps({"tables": [], "sessionSettings": snapshot_state}, sort_keys=True))

    def inspect(sql, expected):
        canonical = canon(exe, sql) + ";"
        for form in (sql, canonical):
            result = parse(exe, schema, form, canonical)
            require(result["status"] == expected, (form, expected, result.get("diagnostic")))
            yield form, result

    ordered = sorted(rows, key=lambda r: sha(r["sql"]))
    for i in sorted(PROJECTED_GAPS):
        row = ordered[i]
        for sql in (row["sql"], row["canonical"]):
            expected = parse(exe, schema, sql, row["canonical"])
            check_tiers(exe, schema, sql, expected)
    # Old snapshots do not gain implicit catalogs, POSIX names or host facts.
    write(previous)
    for i in sorted(PROJECTED_GAPS):
        row = ordered[i]
        result = parse(exe, schema, row["sql"], row["canonical"])
        require(result["status"] == "unsupported", ("missing check-hook evidence", row["sql"]))
    damaged = deepcopy(state)
    damaged["hooks"]["indexMethods"].append("heap")
    write(damaged)
    for _, result in inspect("SET default_table_access_method = heap", "invalid"):
        require(result["diagnostic"]["code"] == "guc.catalog", result)
    missing = deepcopy(state)
    missing["hooks"].update(stackLimitBytes=0, locales=[])
    write(missing)
    for sql in ("SET max_stack_depth = '128kB'", "SET lc_numeric = 'C'"):
        list(inspect(sql, "unsupported"))

    used = deepcopy(state)
    used["hooks"]["tempBuffersUsed"] = True
    write(used)
    for sql, expected in (("SET temp_buffers = 100", "invalid"), ("SET temp_buffers = '8MB'", "valid")):
        for form, result in inspect(sql, expected):
            compare(pg, form, targets(sql), result, before, buffers=True)

    # This new table AM exists only in the private server after the entire
    # frozen cohort has run. It changes the outcome for two existing inputs.
    observed(pg, "CREATE ACCESS METHOD heap2 TYPE TABLE HANDLER pg_catalog.heap_tableam_handler;")
    registered = with_hooks(pg, previous)
    write(registered)
    changed = [r for r in rows if targets(r["sql"]) == {"default_table_access_method"}
               and "'heap2'" in r["sql"]]
    require(len(changed) == 2, changed)
    for row in changed:
        for form in (row["sql"], row["canonical"]):
            result = parse(exe, schema, form, row["canonical"])
            require(result["status"] == "valid", (form, result))
            compare(pg, form, targets(row["sql"]), result, before)
    write(state)


def run_cases(pg, exe, schema, rows, controls=False):
    previous = snapshot(pg, rows)
    state = with_hooks(pg, previous) if controls else previous
    schema.write_text(json.dumps({"tables": [], "sessionSettings": state}, sort_keys=True))
    before = {e["name"].lower(): e for e in state["entries"]}
    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(lambda row: replay(pg, exe, schema, before, row), rows))
    if controls:
        check_controls(pg, exe, schema, before)
        check_hook_changes(pg, exe, schema, rows, previous, state, before)
    return {"snapshotSha256": digest(schema), "inputs": len(rows),
            "counts": Counter(row["status"] for row in results), "rows": results}


def with_roles(args, rows, results, schema):
    # Recheck these same commands under a second explicit catalog. NOLOGIN
    # subjects need no credentials and receive no privileges or memberships.
    selected = [row for row, result in zip(rows, results, strict=True)
                if targets(row["sql"]) == ROLES and result.get("diagnostic") == "postgresql.22023"]
    names = set()
    for row in selected:
        role = re.search(r"(?i)\b(regress_[a-z0-9_]+)'?;$", row["sql"])
        require(role and len(role[1]) <= 63, row["sql"])
        names.add(role[1].lower())
    require((len(selected), len(names)) == (153, 136), "unexpected missing role population")
    with connection(args) as pg:
        observed(pg, "\n".join(f"CREATE ROLE {sql_identifier(n)} NOLOGIN;" for n in sorted(names)))
        report = run_cases(pg, args.binary, schema, selected)
        require(report["counts"] == {"valid": len(selected)}, report["counts"])
    return {"roles": sorted(names), **report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report_hash = digest(args.vendored_report)
    corpus = json.loads(args.vendored_report.read_text())
    require(corpus["sourceCommit"] == COMMIT and corpus["sha256"]["binary"] == digest(args.binary)
            and corpus["sha256"]["postgres"] == digest(args.local_bin / "postgres"), "mixed replay inputs")
    rows = population(corpus)
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-guc-") as work:
        require(observed(pg, "SHOW server_version_num;") == "160015", "PostgreSQL version changed")
        schema = Path(work) / "snapshot.json"
        primary = run_cases(pg, args.binary, schema, rows, controls=True)
        comparison = baseline(primary["rows"])
        preserved = supplied_comparison(primary["rows"])
        hooks = json.loads(schema.read_text())["sessionSettings"]["hooks"]
        bound = with_roles(args, rows, primary["rows"], schema)
        report = {"postgresCommit": COMMIT, "serverVersion": 160015, "profile": PROFILE,
                  "parserSha256": digest(args.binary), "postgresSha256": digest(args.local_bin / "postgres"),
                  "vendoredReportSha256": report_hash, "cohortSha256": COHORT,
                  "controls": len(CONTROLS), "previousSessionCatalog": comparison,
                  "previousProjection": preserved, "hookCatalog": hooks, "withRoles": bound, **primary}
    require(digest(args.vendored_report) == report_hash and report["parserSha256"] == corpus["sha256"]["binary"]
            and report["postgresSha256"] == corpus["sha256"]["postgres"], "replay inputs changed")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"PG16 autocommit over {len(rows)} previously unsupported inputs: {dict(primary['counts'])}")
    print(f"Rechecked {bound['inputs']} of these inputs with {len(bound['roles'])} NOLOGIN roles, "
          f"plus {len(CONTROLS)} independent controls")


if __name__ == "__main__":
    main()
