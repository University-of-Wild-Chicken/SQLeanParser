"""Reviewed report transitions for the frozen catalog and literal inventories."""
from functools import lru_cache
import hashlib
import json
from pathlib import Path

from check_postgresql_grammar_cli import require


@lru_cache(maxsize=1)
def _pins():
    root = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
    files = {
        "2026-12-28-scalar-coercions/scalar-coercion-evidence.json":
            "82d7059072cde84c74818865f30b319d35b6a3c0f309260545692fd24bb42487",
        "2026-12-28-catalog-coercions/catalog-call-evidence.json":
            "89c1cd7bbadd5d02e486b4cbcffa4e7b38c65cc83660fb21bbdf7a1e686b4278",
    }
    pins, latest = {}, {}
    for name, expected in files.items():
        data = (root / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, ("changed scalar coercion evidence", name))
        # A later pass can refine a previously reviewed report. Check the
        # shared endpoint and keep each reviewed transition separate.
        for key, row in json.loads(data).items():
            for profile in ("fresh", "explicit"):
                if profile not in row:
                    continue
                before, after = row[profile]
                scope = row["inventory"], key, profile
                if scope in latest:
                    require(latest[scope] == (before, row["sqlstate"]),
                            ("disconnected report history", name, scope))
                require((*scope, before) not in pins, ("duplicate reviewed transition", name, scope))
                pins[(*scope, before)] = after, row["sqlstate"]
                latest[scope] = after, row["sqlstate"]
    return pins


def reviewed(inventory, key, profile, verdict, before, after):
    # Keys are whole input hashes. Two literal scripts also contain ROLLBACK.
    transition = _pins().get((inventory, key, profile, before))
    if transition is None or transition[0] != after:
        return False
    state = transition[1]
    return verdict == (("valid", "") if state == "00000" else ("invalid", "postgresql." + state))
