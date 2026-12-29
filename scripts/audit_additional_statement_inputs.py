#!/usr/bin/env python3
"""Find deferred checks in literal test inputs outside check_initial_* drivers.

The PostgreSQL bridge calls raw_parser on text data. Neither database setup
from the test drivers nor the sampled statements are executed.
"""
import argparse
import ast
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_initial_catalog_inputs import population as initial_population
from audit_postgresql_extension_statements import analyze
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import BRIDGE, compile_oracle, digest, oracle

SCRIPTS = Path(__file__).resolve().parent
PREFIX = re.compile(
    r"^(CREATE|ALTER|DROP|REFRESH|TRUNCATE|VACUUM|EXPLAIN|INSERT|UPDATE|DELETE|MERGE|WITH|COPY|"
    r"SELECT|TABLE|SET|SHOW|RESET|DO|GRANT|REVOKE|DECLARE|CALL|LOAD|COMMENT|ANALYZE|REINDEX|CLUSTER|"
    r"PREPARE|VALUES)\s"
)


def candidates():
    """Match the catalog sample's lexical filters and deduplicate by source text."""
    result = defaultdict(set)
    for path in sorted(SCRIPTS.glob("check_*_cli.py")):
        if path.name.startswith("check_initial_"):
            continue
        for item in ast.parse(path.read_text()).body:
            if not isinstance(item, ast.Assign) or not isinstance(item.value, (ast.List, ast.Tuple, ast.Dict, ast.Set)):
                continue
            group = ast.unparse(item.targets[0])
            if not group.isupper():
                continue
            for node in ast.walk(item.value):
                if not isinstance(node, ast.Constant) or not isinstance(node.value, str):
                    continue
                sql = node.value.strip().removesuffix(";").rstrip()
                if not PREFIX.match(sql) or any(x in sql for x in ("--", "/*", "\\", "\0", "{", "}")):
                    continue
                parts = sql.split("$$")
                if ";" in sql and (len(parts) != 3 or ";" in parts[0] + parts[-1]):
                    continue
                result[sql].add(path.stem + "." + group)
    return result


def inspect(binary, schema, texts):
    # Some test constants end in an open quote. Never bind two such
    # fragments into one statement. The batch reader checks every source span.
    fragments, ordinary = [], []
    for q in texts:
        target = fragments if any(q.count(quote) % 2 for quote in ("'", '"', "$$")) else ordinary
        target.append(q)
    rows = analyze(binary, schema, ordinary)
    for q in fragments:
        rows.update(analyze(binary, schema, [q]))
    return rows


def pending(item):
    return "unsupported" in (item.get("status"), item.get("body"))


def summarize(rows, accepted):
    return dict(outer=Counter(rows[q]["status"] for q in accepted),
                bodies=Counter(rows[q]["body"] for q in accepted if rows[q]["body"]),
                pending=Counter(rows[q]["reason"] for q in accepted if rows[q]["status"] == "unsupported"),
                reportsSha256=fingerprint([rows[q]["staticSha256"] for q in accepted]))


def identity(q, locations, row):
    return dict(sqlSha256=sha(q), driverGroups=",".join(sorted(locations[q])),
                astSha256=row["astSha256"], canonicalSha256=sha(row["canonical"]))


def judgments(prefix, proof):
    body = proof.get("bodyAssurance", {})
    return {prefix: proof["status"], prefix + "Reason": proof.get("diagnostic", {}).get("code", ""),
            prefix + "Body": body.get("status", ""), prefix + "BodyReason": body.get("diagnostic", {}).get("code", "")}


def write_resolved(target, binary, path, locations, views, earlier, resolved):
    """Index changes by the old outstanding obligation, counting a source once."""
    groups = {"sequence.catalog": "sequences", "conversion.catalog": "conversions", "guc_catalog": "settings",
              "record_comparison": "records", "distinct_composite": "records",
              "routine_polymorphic_invocation": "bodies", "routine_plpgsql_fallthrough": "bodies",
              "routine_utility_execution": "bodies", "plpgsql.creation_catalog": "bodies"}
    for family, reasons in {
        "tables": ("ddl_shape",),
        "queries": ("derived_locking", "index_environment", "index_maintenance.state",
                    "materialization.catalog", "query_materialization.coverage"),
        "addresses": ("rename.catalog", "alter_object.state", "schema_move.catalog", "object_address.catalog"),
        "principals": ("role.catalog", "foreign.catalog", "foreign_table.catalog", "database_reference",
                       "database.inventory", "extended_privilege.catalog", "schema.environment"),
        "definitions": ("type_definition.catalog", "base_type.coverage", "structured_type.coverage",
                        "operator_object.catalog", "domain.catalog", "create_text_search.catalog"),
        "routines": ("routine_property.state", "language_routine.catalog", "routine_signature",
                     "routine_drop.catalog", "call_environment"),
        "session": ("replication.catalog", "extension.catalog", "guc.catalog", "guc_name"),
        "commands": ("copy.catalog", "environment_type", "having", "execute_into.coverage",
                     "prepare_inference"),
        "expressions": ("composite_field", "function_signature", "generate_series_overload",
                        "table_function_descriptor", "pg_scalar_operands", "row_sublink",
                        "jsonpath_input", "system_catalog_snapshot", "literal_input", "unnest_argument",
                        "lateral_source"),
    }.items():
        groups.update(dict.fromkeys(reasons, family))
    records = {}
    for q in sorted(resolved):
        old = earlier[q]
        reasons = {old[key + "Reason"] for name in views for key in (name, name + "Body")
                   if old[key] == "unsupported"}
        family = sorted({groups.get(r, r) for r in reasons})
        records[q] = dict(group=",".join(family), **identity(q, locations, views["fresh"][q]), **old)
    for name, rows in views.items():
        docs = typed(binary, path, list(records), None if name == "fresh" else {"tables": []})
        for q, doc in zip(records, docs, strict=True):
            row, check = rows[q], doc["static"]
            require(doc["source"] == q and fingerprint(doc["ast"]) == row["astSha256"] and
                    fingerprint(check) == row["staticSha256"], ("changed resolved report", name, sha(q)))
            records[q].update(judgments("after" + name.capitalize(), check))
            records[q][name + "ReportSha256"] = row["staticSha256"]
    fields = ["group", "sqlSha256", "driverGroups", "astSha256", "canonicalSha256"]
    suffixes = ("", "Reason", "Body", "BodyReason")
    fields.extend(name + suffix for name in views for suffix in suffixes)
    for name in views:
        fields.extend("after" + name.capitalize() + suffix for suffix in suffixes)
        fields.append(name + "ReportSha256")
    with target.open("w") as f:
        writer = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(sorted(records.values(), key=lambda r: (r["group"], r["sqlSha256"])))


def reviewed_change(q, profile, old_status, old_reason, status, reason):
    """Permit only transitions checked by the corresponding native drivers."""
    from check_session_boundaries_cli import projection_change
    projection = projection_change(q, profile)
    if projection is not None:
        return projection == (old_status, old_reason, status, reason)
    # check_quantified_parameters_cli.inventory_controls verifies both
    # spellings independently with Parse and Describe in stock contexts.
    if q == "SELECT $1,ARRAY[$2]" and profile in ("fresh", "explicit"):
        return (old_status, old_reason, status, reason) == ("invalid", "parameter_binding", "valid", "")
    # Both operands are resolved before deciding whether to skip a missing
    # operator. A missing left type can still select a pinned prefix operator.
    if q in {"DROP OPERATOR IF EXISTS +(missing.x,int)", "DROP OPERATOR IF EXISTS ~(missing,int)"}:
        expected = ("valid", "", "invalid", "postgresql.2BP01")
    elif profile == "fresh":
        expected = {
            "DROP OPERATOR IF EXISTS ~(missing,numeric(2000))":
                ("valid", "", "invalid", "postgresql.22023"),
            "DROP OPERATOR otherdb.public.~(int,NONE)":
                ("invalid", "postgresql.42601", "invalid", "postgresql.0A000"),
            "CREATE TRANSFORM FOR void LANGUAGE missing (FROM SQL WITH FUNCTION authorization)":
                ("invalid", "postgresql.42704", "invalid", "postgresql.42809"),
        }.get(q)
    else:
        return False
    return expected == (old_status, old_reason, status, reason)


def compare_prior(binary, path, views, native, initial):
    """Compare both input contexts, tracking earlier proof changes separately."""
    texts = sorted(q for q in native if views["fresh"][q]["syntax"] == "typed")
    before, after, earlier = set(), set(), defaultdict(dict)
    profiles = {}
    for name, rows in views.items():
        prior = typed(binary, path, texts, None if name == "fresh" else {"tables": []})
        gained, bodies, updated, corrections = {}, {}, [], []
        for q, doc in zip(texts, prior, strict=True):
            row = rows[q]
            require(doc["source"] == q and doc["canonical"] == row["canonical"] and
                    fingerprint(doc["ast"]) == row["astSha256"], ("prior syntax changed", sha(q)))
            old = doc["static"]
            earlier[q].update(judgments(name, old))
            body = old.get("bodyAssurance", {}).get("status")
            if old["status"] == "unsupported" or body == "unsupported":
                before.add(q)
            if pending(row):
                after.add(q)
            if fingerprint(old) == row["staticSha256"]:
                continue
            if body in ("valid", "invalid"):
                require(body == row["body"], ("changed body verdict", name, sha(q)))
            if body == "unsupported":
                require(row["body"] in ("valid", "invalid", "unsupported"), ("missing body", name, sha(q)))
                if row["body"] != "unsupported":
                    bodies[q] = row["body"]
            else:
                require(row["body"] != "unsupported", ("newly deferred body", name, sha(q)))
            prior_reason = old.get("diagnostic", {}).get("code", "")
            if old["status"] == "unsupported" and row["status"] in ("valid", "invalid"):
                require(native[q] == "00000", ("raw rejection gained a decision", sha(q)))
                gained[q] = row["status"]
            elif (old["status"], prior_reason) == (row["status"], row["reason"]):
                updated.append(sha(q))
            else:
                require(native[q] == "00000" and reviewed_change(
                    q, name, old["status"], prior_reason, row["status"], row["reason"]),
                    ("changed verdict", name, sha(q), old["status"], prior_reason, row["status"], row["reason"]))
                corrections.append(dict(sqlSha256=sha(q), priorStatus=old["status"], prior=prior_reason,
                                        currentStatus=row["status"], current=row["reason"]))
        profiles[name] = dict(resolved=Counter(gained.values()), bodyResolved=Counter(bodies.values()),
                              sameVerdictChangedReport=updated, diagnosticCorrections=corrections,
                              unchanged=len(texts) - len(gained) - len(updated) - len(corrections))
    require(after <= before, ("newly deferred statements", sorted(map(sha, after - before))))
    resolved = before - after
    return dict(binarySha256=digest(binary), typedIncludingNativeErrors=len(texts), profiles=profiles,
                previousPending=len(before), distinctResolved=len(resolved), stillDeferred=len(after),
                resolvedOverlap=len(resolved & initial)), earlier, resolved


def audit(args, tmp):
    locations = candidates()
    texts = sorted(locations)
    bins = args.local_bin.resolve()
    with connection(args) as pg:
        version, native = oracle(pg, compile_oracle(bins, tmp), texts)
    require(version.startswith("16.15 ") or version == "16.15", version)
    accepted = [q for q in texts if native[q] == "00000"]
    empty = tmp / "empty.json"
    empty.write_text('{"tables":[]}')
    views = {"fresh": inspect(args.binary, None, texts), "explicit": inspect(args.binary, empty, texts)}
    fresh, explicit = views.values()
    for q in texts:
        a, b = fresh[q], explicit[q]
        require(all(a.get(k) == b.get(k) for k in ("syntax", "astSha256", "canonical")),
                ("catalog-dependent syntax", sha(q)))
        if native[q] == "00000":
            require(a["syntax"] == "typed", ("accepted input missing typed AST", sha(q)))
        elif a["syntax"] == "typed":
            require(a["status"] == b["status"] == "invalid" and
                    a["reason"] == b["reason"] == "postgresql." + native[q], ("missed raw rejection", sha(q)))
    initial = set().union(*initial_population())
    todo = [q for q in accepted if pending(fresh[q]) or pending(explicit[q])]
    records = {q: identity(q, locations, fresh[q]) for q in todo}
    profiles = {}
    for name, rows in views.items():
        reports = typed(args.binary, empty, todo, None if name == "fresh" else {"tables": []})
        reasons = Counter()
        for q, result in zip(todo, reports, strict=True):
            check = result["static"]
            require(result["source"] == q and fingerprint(check) == rows[q]["staticSha256"] and
                    fingerprint(result["ast"]) == rows[q]["astSha256"], ("changed pending report", sha(q)))
            body = check.get("bodyAssurance", {})
            reason = body.get("diagnostic", {}).get("code", "")
            if body.get("status") == "unsupported":
                reasons[reason] += 1
            records[q].update(judgments(name, check))
        profiles[name] = dict(summarize(rows, accepted), pendingBodies=reasons)
    result = dict(binarySha256=digest(args.binary), driverSha256=digest(Path(__file__)),
                  postgresSha256=digest(bins / "postgres"), bridgeSha256=digest(BRIDGE), version=version,
                  candidates=len(texts), candidatesSha256=fingerprint(texts),
                  drivers=len({g.split(".")[0] for groups in locations.values() for g in groups}),
                  initialOverlap=len(set(texts) & initial), acceptedOverlap=len(set(accepted) & initial),
                  accepted=len(accepted), acceptedSha256=fingerprint(accepted),
                  nativeAndSyntax=Counter(native[q] + "/" + fresh[q]["syntax"] for q in texts),
                  profiles=profiles, distinctPending=len(todo), pendingOverlap=len(set(todo) & initial))
    if args.prior_binary:
        result["prior"], earlier, resolved = compare_prior(args.prior_binary, empty, views, native, initial)
        if args.resolved_index:
            write_resolved(args.resolved_index, args.binary, empty, locations, views, earlier, resolved)
            result["resolvedIndexSha256"] = digest(args.resolved_index)
    if args.index:
        fields = ["sqlSha256", "driverGroups", "astSha256", "canonicalSha256"]
        fields.extend(name + suffix for name in views for suffix in ("", "Reason", "Body", "BodyReason"))
        with args.index.open("w") as f:
            writer = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(records.values())
        result["indexSha256"] = digest(args.index)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--index", type=Path)
    parser.add_argument("--resolved-index", type=Path, help="write newly decided texts from the prior comparison")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    if args.resolved_index and not args.prior_binary:
        parser.error("--resolved-index requires --prior-binary")
    with TemporaryDirectory() as directory:
        result = audit(args, Path(directory))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["accepted"], "accepted and typed,", result["distinctPending"], "with deferred checks")


if __name__ == "__main__":
    main()
