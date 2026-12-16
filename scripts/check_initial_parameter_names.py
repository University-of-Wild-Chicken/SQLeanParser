#!/usr/bin/env python3
"""Check PostgreSQL 16.15 stock and hidden parameter names for parameter grants."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

MODULE = Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/ParameterNames.lean"
# src/backend/utils/misc at f0595c3d839debdb140903621c1b44a4f4d86256
TABLES = "2e3efa81095d9fbc77afe7c3c0960f3440f33be768a1ac02461596161cf95468"
GUC = "6088c93e5060cc94e809989a3d5da37c50215b634f55df027a07b475801c99f8"
INVENTORY = "7e65424d8e2083735c6879a42c807bc236595beb48037f752d97e9d0f323edbe"


def inventory():
    module = MODULE.read_text()
    chunks = dict(re.findall(r"private def (\w+) : List String :=\s*(\[[^\]]+\])", module))
    visible = [name for i in range(6) for name in json.loads(chunks[f"names{i}"])]
    lists = [visible, json.loads(chunks["hidden"]), json.loads(chunks["optional"])]
    require(hashlib.sha256(json.dumps(lists).encode()).hexdigest() == INVENTORY, "changed parameter projection")
    aliases = re.findall(r'\| "(\w+)" => "(\w+)"', module)
    require(aliases == [("sort_mem", "work_mem"), ("vacuum_mem", "maintenance_work_mem")], aliases)
    return set(lists[0]), set(lists[1]), set(lists[2]), aliases


def check_sources(folder):
    """Independently reconstruct the name partition from pinned PostgreSQL sources."""
    def read(name, digest):
        raw = (folder / name).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == digest, ("changed upstream file", name))
        return raw.decode()

    tables, guc = read("guc_tables.c", TABLES), read("guc.c", GUC)
    source = {n.lower(): body for n, body in re.findall(r'{\s*"([^"]+)"\s*,\s*PGC_(.*?)}', tables, re.S)}
    visible, hidden, optional, aliases = inventory()
    require(set(source) == visible | hidden | (optional - {"extension_destdir"}), "missing stock parameter")
    require({n for n, b in source.items() if "GUC_NO_SHOW_ALL" in b} == hidden, "changed hidden parameters")
    switches = re.findall(r"^#ifdef (?:BTREE_BUILD_STATS|LOCK_DEBUG|TRACE_SORT|TRACE_SYNCSCAN|"
                          r"DEBUG_BOUNDED_SORT|WAL_DEBUG)\n(.*?)^#endif", tables, re.S | re.M)
    guarded = {n.lower() for section in switches for n in re.findall(r'{\s*"([^"]+)"\s*,\s*PGC_', section)}
    require(guarded == optional - {"extension_destdir"}, "changed conditional parameters")
    mapping = guc.split("map_old_guc_names[] = {", 1)[1].split("};", 1)[0]
    require(re.findall(r'"(\w+)",\s*"(\w+)"', mapping) == aliases, "changed parameter aliases")


def check(conn):
    """Compare both inventories on the same fresh connection as the GRANT replay."""
    require(conn.info.server_version == 160015, "wrong parameter server")
    visible, hidden, optional, aliases = inventory()
    # Extension parameters are dotted and outside registered?'s domain.
    observed = {n for n, in conn.execute("SELECT lower(name) FROM pg_catalog.pg_settings WHERE name NOT LIKE '%.%'")}
    require(visible <= observed <= visible | optional, (visible-observed, observed-visible-optional))
    # pg_settings omits GUC_NO_SHOW_ALL. A true missing_ok probe must
    # resolve every hidden entry, including entries with no SET privilege.
    resolved = dict(conn.execute("""
        SELECT name, pg_catalog.current_setting(name, true) IS NOT NULL
        FROM unnest(%s::text[]) AS p(name)
    """, (sorted(hidden | optional),)).fetchall())
    require({k for k, present in resolved.items() if present} == hidden | (observed & optional), resolved)
    for old, current in aliases:
        require(conn.execute("SELECT current_setting(%s) = current_setting(%s)",
                             (old, current)).fetchone() == (True,), (old, current))


if __name__ == "__main__":
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--source", type=Path, help="Pinned src/backend/utils/misc directory")
    args = parser.parse_args()
    if args.source:
        check_sources(args.source)
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                                                 dbname="postgres", autocommit=True) as conn:
        check(conn)
    print("PostgreSQL 16.15 stock, hidden and conditional parameter names and aliases matched.")
