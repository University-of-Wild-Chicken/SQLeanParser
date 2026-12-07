#!/usr/bin/env python3
"""Distinguish PL RETURN QUERY SELECT INTO table creation from procedural assignment."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    original = next(s for i, _, s in statements(SOURCE.read_text()) if i == 691)
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        path = Path(folder) / "catalog.json"
        path.write_text(json.dumps({"tables": [{"name":"src","schema":"public","exposeUnqualified":True,
                                                  "columns":[{"name":"v","type":"int","nullable":True}]}]}))
        native(pg, "CREATE TABLE src(v int); INSERT INTO src VALUES(1),(3)")
        for ddl, name in [
            (original, "rttest"),
            (function("", "setof integer", "DECLARE made int; BEGIN RETURN QUERY SELECT v INTO made FROM src; END"), "f"),
            (function("", "setof integer", "BEGIN RETURN QUERY SELECT v INTO TEMP TABLE tmp_target FROM src; END"), "f"),
            (function("", "setof integer", "BEGIN RETURN QUERY WITH q AS (TABLE src) SELECT v INTO public.made FROM q; END"), "f"),
        ]:
            for spelling in (ddl,canonical(ddl)):
                report(path,spelling,"invalid","postgresql.42601")
                native(pg,"BEGIN;"+spelling+";ROLLBACK")
                native(pg,"BEGIN;"+spelling+";SELECT * FROM "+name+"()","42601")
        good = function("","setof integer","DECLARE dest int; BEGIN SELECT v INTO dest FROM src ORDER BY v LIMIT 1;"
                                           " RETURN NEXT dest; RETURN QUERY SELECT v FROM src ORDER BY v; END")
        for spelling in (good, canonical(good)):
            report(path,spelling)
            assert native(pg,"BEGIN;"+spelling+";SELECT array_agg(i) FROM f() i;ROLLBACK") == "{1,1,3}"
        unresolved = function("", "setof integer", "BEGIN RETURN QUERY SELECT missing INTO dst FROM src; END")
        for spelling in (unresolved, canonical(unresolved)):
            doc = report(path, spelling, "invalid")
            assert doc["diagnostic"]["code"] != "postgresql.42601"
            native(pg,"BEGIN;"+spelling+";SELECT * FROM f()","42703")
    print("PostgreSQL 16 accepted the four definitions, rejected reached table-creating RETURN QUERY with 42601, and matched procedural INTO output and source error precedence")


if __name__ == "__main__":
    main()
