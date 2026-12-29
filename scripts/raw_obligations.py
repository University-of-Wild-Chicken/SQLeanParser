"""Reviewed deferred inputs from the PostgreSQL 16.15 supplied-catalog audit."""
from hashlib import sha256
import json

from check_assurance_cli import ROOT
from check_fresh_static_replay import populations
from check_postgresql_grammar_cli import require

INDEX = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-27-generated-catalog/remaining-raw.tsv"
INDEX_SHA = "b3db3116f7b893a118e5ce49be3d3d464a69363b23810cb00d3a84375c72b7a8"


def deferred(*diagnostics):
    """Select by earlier diagnostic and preserve first-occurrence raw fixture order."""
    raw = INDEX.read_bytes()
    require(sha256(raw).hexdigest() == INDEX_SHA, "deferred input inventory changed")
    entries = {}
    for line in raw.decode().splitlines()[1:]:
        _, diagnostic, label, mode, digest, encoded = line.split("\t")
        sql = json.loads(encoded)
        require(label not in entries and mode == "default" and sha256(sql.encode()).hexdigest() == digest, label)
        entries[label] = diagnostic, sql
    require(len(entries) == 227 and set(diagnostics) <= {d for d, _ in entries.values()}, diagnostics)
    result = []
    for row in populations()[0]:
        label = row["id"]
        if label in entries:
            diagnostic, sql = entries.pop(label)
            require(row["origin"] == "raw" and sql == row["sql"], label)
            if not diagnostics or diagnostic in diagnostics:
                result.append((label, sql))
    require(not entries, list(entries))
    return result
