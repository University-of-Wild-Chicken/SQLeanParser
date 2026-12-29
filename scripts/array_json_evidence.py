"""Reviewed catalog-to-direct report changes on the two frozen SQL inventories."""
from functools import lru_cache
import hashlib
import json
from pathlib import Path

from check_postgresql_bootstrap_cli import sha
from check_postgresql_grammar_cli import require


@lru_cache(maxsize=1)
def _pins():
    root = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
    pins = {}
    for folder, expected in (
        ("2026-12-28-array-json", "9dffbd195b61552e280a94742af2bb459f5332b3b1feca8ed82f1c81402dcf5c"),
        ("2026-12-28-json-variadic", "c2a47de4829d62950a4dfee0db8c4d10b853d54aa2ff91513b161c49eb573dc9"),
    ):
        data = (root / folder / "array-json-evidence.json").read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, ("changed array/JSON evidence", folder))
        for sql, row in json.loads(data).items():
            key = sha(sql)
            require(key not in pins, ("duplicate array/JSON review", sql))
            pins[key] = row
    return pins


def reviewed(inventory, key, profile, verdict, before, after):
    """Match both whole reports, the profile, SQL text, and the native verdict."""
    row = _pins().get(key)
    if row is None or row.get(inventory, {}).get(profile) != [before, after]:
        return False
    state = row["sqlstate"]
    return verdict == (("valid", "") if state == "00000" else ("invalid", "postgresql." + state))
