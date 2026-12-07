#!/usr/bin/env python3
"""Audit all pinned PostgreSQL regression, module and contrib SQL source files.

A span is an unchanged slice of the original file. psql directives, client
variables, and COPY input data are recorded separately. The PostgreSQL 16
server's raw_parser checks the statement count, root tag and raw action state.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

import postgresql_raw_tree_differences
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import ROOT, connection, sql_literal
from postgresql_raw_tree_differences import classify_pairs, summarize
from check_postgresql_raw_actions_cli import BRIDGE, compile_oracle, contract, digest

MANIFEST = ROOT / "fixtures/statement_families/concrete_sources.json"
WORD = r"[A-Za-z_\u0080-\U0010ffff][A-Za-z0-9_$\u0080-\U0010ffff]*"
TOKEN = re.compile(r"\s+|--[^\n]*|/\*|[eE]'|'|\"|\$(?:[A-Za-z_][A-Za-z0-9_]*)?\$|"
                   r"\\;|\\[^\n]*|::|:=|:(?:'[^']*'|\"[^\"]*\"|\{\?[A-Za-z_][\w]*\}|[A-Za-z_][\w]*)|"
                   + WORD + r"|.", re.DOTALL)
COPY_END = re.compile(r"(?m)^\\\.[ \t]*\r?$")
META_SEND = re.compile(r"^\\(?:g(?:x|set|desc|exec)?|watch|crosstabview)\b")
TAG = re.compile(r"\bT_(\w+)\s*=\s*(\d+)")
EXIT_CODES = {"typed": 0, "grammar-rejected": 1, "typed-unavailable": 3, "inconclusive": 4}


def source_spans(source):
    """Yield (kind, start, end) character offsets. Preserve client-dependent input."""
    i, start, atomic, words, has_var = 0, None, [], [], False
    parens = 0
    while i < len(source):
        m = TOKEN.match(source, i)
        fragment, at, i = m[0], i, m.end()
        if fragment.isspace() or fragment.startswith("--"):
            continue
        if fragment == "/*":
            depth = 1
            for marker in re.finditer(r"/\*|\*/", source[i:]):
                depth += 1 if marker[0] == "/*" else -1
                if not depth:
                    i += marker.end()
                    break
            if depth:
                yield "unterminated-comment", start if start is not None else at, len(source)
                return
            continue
        if fragment.startswith("\\"):
            # A same-line bind followed by a send still has a complete SQL prefix.
            sends = fragment == "\\;" or META_SEND.match(fragment) or re.search(r"\s\\g(?:x|set|desc|exec)?\b", fragment)
            if start is not None:
                kind = "psql-variable" if has_var else ("sql" if sends else "psql-interrupted")
                yield kind, start, at
            yield "psql-command", at, i
            if re.match(r"\\copy\b", fragment, re.I) and re.search(r"\bfrom\s+p?stdin\b", fragment, re.I):
                marker = COPY_END.search(source, i)
                if marker:
                    yield "copy-data", i, marker.end()
                    i = marker.end()
            start, atomic, words, has_var, parens = None, [], [], False, 0
            continue
        if fragment == ";":
            if atomic or parens:
                continue
            if start is not None:
                yield "psql-variable" if has_var else "sql", start, i
            if words[:1] == ["copy"] and any(a == "from" and b == "stdin" for a,b in zip(words, words[1:])):
                marker = COPY_END.search(source, i)
                # The corpus includes intentionally invalid COPY commands followed
                # immediately by more SQL. Only attach data with an observed marker.
                if marker and not re.search(r"(?im)^\s*\\?copy\b", source[i:marker.start()]):
                    yield "copy-data", i, marker.end()
                    i = marker.end()
            start, words, has_var = None, [], False
            continue
        if fragment == "(": parens += 1
        elif fragment == ")": parens = max(0, parens-1)
        if start is None:
            start = at
        if fragment in {"'", '"', "E'", "e'"}:
            q = fragment[-1]
            pattern = (r"\\.|" if len(fragment) > 1 else "") + re.escape(q) + r"(?:" + re.escape(q) + r")?"
            for ending in re.finditer(pattern, source[i:], re.S):
                if ending[0] == q:
                    i += ending.end()
                    break
            else:
                yield "unterminated-quote", start, len(source)
                return
        elif fragment.startswith("$") and fragment.endswith("$") and len(fragment) > 1:
            end = source.find(fragment,i)
            if end < 0:
                yield "unterminated-dollar-quote", start, len(source)
                return
            i = end + len(fragment)
        elif fragment.startswith(":") and fragment not in {":", "::", ":="}:
            has_var = True
        elif re.fullmatch(WORD,fragment):
            word = fragment.lower()
            if word == "atomic" and words[-1:] == ["begin"]:
                atomic.append("atomic")
            elif atomic and word == "case":
                atomic.append("case")
            elif atomic and word == "end":
                atomic.pop()
            words.append(word)
    if start is not None:
        yield ("unterminated-atomic" if atomic else ("psql-variable" if has_var else "sql")), start, len(source)


def vendored_sources():
    """Yield (upstream path, absolute local path, verified SHA256) for all 286 files."""
    files = json.loads(MANIFEST.read_text())["sources"]["postgres"]["files"]
    for entry in files:
        path = ROOT / entry["local_path"]
        assert digest(path) == entry["sha256"], path
        yield entry["path"], path, entry["sha256"]


def collect():
    manifest = json.loads(MANIFEST.read_text())["sources"]["postgres"]
    files, queries, client = {}, {}, []
    for upstream, path, sha in vendored_sources():
        value = path.read_bytes()
        source = value.decode()
        breaks = [m.start() for m in re.finditer("\n", source)]
        files[upstream] = {"sha256":sha,"local_path":str(path.relative_to(ROOT))}
        for kind, begin, end in source_spans(source):
            ref = (upstream, bisect_right(breaks,begin)+1, begin,end)
            if kind != "sql":
                client.append((kind,ref))
            if kind in {"sql", "psql-variable", "psql-interrupted"}:
                queries.setdefault(source[begin:end],[]).append(ref)
    assert len(files) == 286
    return manifest["commit"], files, queries, client


def select_definitions(original_entries, predicate, *, client_templates=None):
    """Match earlier exact source spans against all psql-aware source locations.

    Each selection carries its PostgreSQL source path, one-based server-statement
    ordinal and line, unchanged SQL, character offsets, and optional original ordinal.
    """
    original = {(path,line):(ordinal,sql) for path,ordinal,line,sql in original_entries}
    commit, files, queries, client = collect()
    client_sites = {tuple(ref):kind for kind,ref in client if kind in {"psql-variable","psql-interrupted"}}
    locations = sorted((path,begin,end,line,sql) for sql,origins in queries.items()
                       for path,line,begin,end in origins)
    matches = {sql for sql in queries if predicate(sql)}
    ordinals = Counter()
    selected = []
    for path,begin,end,line,sql in locations:
        kind = client_sites.get((path,line,begin,end))
        if kind:
            if client_templates is not None and sql in matches:
                client_templates.append({"source":path, "line":line, "startChar":begin,"endChar":end,
                                         "kind":kind, "sqlSha256":hashlib.sha256(sql.encode()).hexdigest()})
            continue
        ordinals[path] += 1
        if sql in matches:
            legacy = original.get((path,line))
            if legacy:
                assert legacy[1] == sql
            selected.append(((path,ordinals[path],line,sql),begin,end,legacy[0] if legacy else None))
    assert sum(legacy is not None for _,_,_,legacy in selected) == len(original)
    return commit, files, selected


def observations(pg, library, inputs, tags):
    setup = f"""
        SELECT current_setting('server_version_num'),current_setting('server_version');
        CREATE FUNCTION pg_temp.tag(text) RETURNS int AS '{str(library).replace("'","''")}',
           'sqlean_raw_statement_tag' LANGUAGE C STRICT;
        CREATE FUNCTION pg_temp.state(text) RETURNS text LANGUAGE plpgsql AS $$
        BEGIN RETURN 'T' || pg_temp.tag($1); EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;
    """
    commands = [setup]
    for start in range(0,len(inputs),128):
        rows = [f"({n},'{q.encode().hex()}')" for n,q in enumerate(inputs[start:start+128], start)]
        commands.append("SELECT n,pg_temp.state(convert_from(decode(b,'hex'),'UTF8')) FROM (VALUES " +
                        ",".join(rows) + ") AS src(n,b) ORDER BY n;")
    proc = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="\n".join(commands),
                          text=True,capture_output=True,check=True)
    version,*out = proc.stdout.splitlines()
    assert version.split("|")[0] == "160015", version
    assert len(out) == len(inputs)
    result = {}
    for i,(q,line) in enumerate(zip(inputs,out,strict=True)):
        n,tag = line.split("|")
        assert int(n) == i
        if tag.startswith("T"):
            key = int(tag[1:])
            result[q] = ("accepted",tags[key]) if key > 0 else ("extraction-count",str(-key))
        else:
            result[q] = ("rejected",tag)
    return version,result


def compare_trees(pg,library,pairs):
    commands = [f"CREATE FUNCTION pg_temp.same(text,text) RETURNS bool AS {sql_literal(str(library))}, "
                "'sqlean_raw_statement_equal' LANGUAGE C STRICT;"]
    for start in range(0,len(pairs),128):
        rows = [f"({i},'{q.encode().hex()}','{c.encode().hex()}')" for i,(q,c) in
                enumerate(pairs[start:start+128],start)]
        commands.append("SELECT i,pg_temp.same(convert_from(decode(q,'hex'),'UTF8'),"
                        "convert_from(decode(c,'hex'),'UTF8')) FROM (VALUES " +
                        ",".join(rows) + ") AS src(i,q,c) ORDER BY i;")
    out = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="\n".join(commands),text=True,
                         capture_output=True,check=True).stdout.splitlines()
    results = {}
    for i,((q,_),line) in enumerate(zip(pairs,out,strict=True)):
        n,flag = line.split("|")
        assert int(n) == i and flag in {"t","f"}
        results[q] = flag == "t"
    return results


def parse(binary,sql):
    proc = subprocess.run([binary,"--postgres-typed","--mode","default"],input=sql,
                          text=True,capture_output=True,timeout=180)
    if proc.returncode not in {0,1,3,4}:
        return {"status":"process-error","reason":proc.stderr[-1000:]}
    rep = json.loads(proc.stdout)
    assert proc.returncode == EXIT_CODES[rep["status"]] and not proc.stderr,(sql,rep,proc.stderr)
    if rep["status"] != "typed":
        return {"status":rep["status"],"reason":rep.get("diagnostic",""),
                "failureStage":"raw-action" if rep.get("evidence")=="postgresql-raw-action" else rep.get("failureStage")}
    statements = rep["statements"]
    if len(statements) != 1:
        return {"status":"typed-count","count":len(statements)}
    item = statements[0]
    assert isinstance(item["ast"],dict), (sql, item)
    assert sql.encode()[item["startByte"]:item["endByte"]].decode() == item["source"]
    result = item["static"]
    assert result["status"] in {"valid", "invalid", "unsupported", "inconclusive"}, (sql, result)
    diagnostic = result.get("diagnostic")
    static = {"status": result["status"], "profile": result.get("profile")}
    if diagnostic:
        static["code"] = diagnostic["code"]
    return {"status":"typed","canonical":item["canonical"],"emptyCatalogContract":static}


def focused_controls(binary, pg, library, tags):
    comparable = [
        "SELECT 1 IN (1) BETWEEN 0 AND 1", "SELECT 1 = ANY(ARRAY[1]) = true",
        "SELECT true<>-1 BETWEEN 1 AND 1", "SELECT false>=1 LIKE false", "SELECT 'x' LIKE 'x' = true",
        "SELECT 1 BETWEEN 2 IS DISTINCT FROM 3 < 4 AND 5", "SELECT r.*::text FROM r",
        "SELECT U&\"d!0061t\" UESCAPE '!'",
        "SELECT * FROM t LEFT JOIN u JOIN v ON true ON false",
        "SELECT null::numeric(3,-6)", "SELECT null::integer ARRAY[4]",
        "SELECT null::integer[][2]", "SELECT null::integer ARRAY",
    ]
    rejected = ["SELECT 1=2=3", "SELECT 1 BETWEEN 0 AND 1 IN (1)", "SELECT 'x' LIKE 'x' LIKE 'x'"]
    shadow = ["SELECT pg_typeof('off'::bool)::oid = 'alias_shadow.bool'::regtype",
              "SELECT pg_typeof('1'::int4)::oid = 'alias_shadow.int4'::regtype"]
    pairs = [(q,parse(binary,q)["canonical"]) for q in comparable+shadow]
    equality = compare_trees(pg,library,pairs)
    assert all(equality.values()), [q for q,matched in equality.items() if not matched]
    _,states = observations(pg,library,rejected,tags)
    assert all(states[q] == ("rejected","42601") and parse(binary,q)["status"] == "grammar-rejected"
               for q in rejected), states
    setup = ("CREATE SCHEMA alias_shadow; CREATE TYPE alias_shadow.bool AS ENUM ('off'); "
             "CREATE TYPE alias_shadow.int4 AS ENUM ('1'); SET search_path TO alias_shadow,pg_catalog;")
    commands = [s.strip().rstrip(";")+";" for q,c in pairs if q in shadow for s in (q,c)]
    output = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=setup+"\n"+"\n".join(commands),
                            text=True,capture_output=True,check=True).stdout.splitlines()
    assert output == ["t"]*len(commands), output
    return {"equalNativeTrees":len(pairs),"nativeGrammarRejections":len(rejected),
            "shadowedTypeExecutions":len(commands)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary",type=Path,default=EXE)
    ap.add_argument("--local-bin",type=Path,required=True)
    ap.add_argument("--workers",type=int,default=4)
    ap.add_argument("--report-json",type=Path,required=True)
    ap.add_argument("--require-complete",action="store_true")
    args = ap.parse_args()
    commit,files,queries,client = collect()
    binary,bins = args.binary.resolve(),args.local_bin.resolve()
    fingerprints = lambda: {k:digest(p) for k,p in {"binary":binary,"postgres":bins/"postgres",
                             "driver":Path(__file__),"native_bridge":BRIDGE,"source_manifest":MANIFEST,
                             "tree_classifier":Path(postgresql_raw_tree_differences.__file__)}.items()}
    hashes = fingerprints()
    headers = bins.parents[3] / "include/postgresql/16/server"
    if not (headers/"postgres.h").is_file():
        headers = Path(subprocess.check_output([bins/"pg_config","--includedir-server"],text=True).strip())
    tags = {int(n):tag for tag,n in TAG.findall((headers/"nodes/nodetags.h").read_text())}
    with TemporaryDirectory() as tmp:
        library = compile_oracle(bins, Path(tmp))
        with connection(args) as pg:
            version, native = observations(pg,library,list(queries),tags)
            print(f"{len(files)} files, {len(queries)} distinct SQL slices, {Counter(s for s,_ in native.values())}",flush=True)
            parsed = {}
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                for sql,rep in zip(queries,pool.map(lambda q:parse(binary,q),queries),strict=True):
                    parsed[sql] = rep
                    state,tag = native[sql]
                    if state == "accepted" and rep["status"] != "typed":
                        print(json.dumps({"gap":tag,"sql":sql,"reason":rep.get("reason")},ensure_ascii=False),flush=True)
            rendered = list(dict.fromkeys(p["canonical"] for p in parsed.values() if p["status"] == "typed"))
            _, canonical_states = observations(pg,library,rendered,tags)
            comparable = [(q,p["canonical"]) for q,p in parsed.items() if p["status"] == "typed"
                          and native[q][0] == canonical_states[p["canonical"]][0] == "accepted"]
            controls = focused_controls(binary,pg,library,tags)
            equality = compare_trees(pg,library,comparable)
            differences = classify_pairs(pg,library,[(q,c) for q,c in comparable if not equality[q]])
    counts, gaps, bad_render, rows = Counter(),[],[],[]
    static_counts, unsupported_codes = Counter(), Counter()
    rejected_contracts = {}
    missing_rejections = []
    client_by_span = {ref:kind for kind,ref in client}
    for sql,locations in queries.items():
        state, tag = native[sql]
        rep = parsed[sql]
        status = rep["status"]
        counts[state + "/" + status] += 1
        row = {"sql":sql,"locations":locations,"native":state,"nativeNodeOrState":tag,**rep}
        if state == "accepted" and status == "typed":
            static = rep["emptyCatalogContract"]
            static_counts[static["status"]] += 1
            if static["status"] == "unsupported":
                unsupported_codes[static["code"]] += 1
        flags = sorted({client_by_span[ref] for ref in locations if ref in client_by_span})
        if flags:
            row["clientContext"] = flags
        if sql in equality:
            row["canonicalRawTreeEqual"] = equality[sql]
            if sql in differences:
                row["canonicalTreeEdits"] = differences[sql]
        if state == "rejected" and status == "typed":
            checks = {form: {tier: contract(binary,spelling,tier) for tier in ("contract","checked")}
                      for form,spelling in (("source",sql),("canonical",rep["canonical"]))}
            row["contract"] = checks["source"]["contract"]
            row["staticRejections"] = checks
            rejected_contracts[sql] = all(check["status"] == ("invalid" if tier == "contract" else "rejected")
                                          and check["code"] == "postgresql."+tag
                                          for result in checks.values() for tier,check in result.items())
        elif state == "rejected":
            stage = rep.get("failureStage")
            definitive = status == "grammar-rejected" and (
                stage in {"lexer","context-free"} or
                (stage == "raw-action" and isinstance(rep["reason"],dict) and rep["reason"].get("code") == "postgresql."+tag))
            if not definitive:
                missing_rejections.append(sql)
        if state == "accepted" and status != "typed":
            gaps.append(row)
        if status == "typed" and canonical_states[rep["canonical"]] != (state,tag):
            row["canonicalNative"] = canonical_states[rep["canonical"]]
            bad_render.append(row)
        rows.append(row)
    assert hashes == fingerprints(), "replay inputs changed"
    report = {"focusedControls":controls,"sourceCommit":commit,"nativeVersion":version,"sha256":hashes,"files":files,
              "distinctSql":len(queries),"sqlOccurrences":sum(map(len,queries.values())),
              "nativeAcceptedEmptyCatalogContracts":dict(sorted(static_counts.items())),
              "unsupportedDiagnostics":dict(unsupported_codes.most_common()),
              "outcomes":dict(sorted(counts.items())),"clientOrExtractionCounts":dict(Counter(k for k,_ in client)),
              "clientOrExtractionSpans":client,"acceptedGaps":len(gaps),"canonicalDifferences":len(bad_render),
              "canonicalTreeEdits":summarize(differences),"equalCanonicalRawTrees":sum(equality.values()),"comparedCanonicalRawTrees":len(equality),
              "checkedRawRejectionContracts":len(rejected_contracts),"unclassifiedRawRejections":len(missing_rejections),
              "unmatchedRawRejectionContracts":sum(not ok for ok in rejected_contracts.values()),"rows":rows}
    args.report_json.parent.mkdir(parents=True,exist_ok=True)
    args.report_json.write_text(json.dumps(report,ensure_ascii=False,separators=(",",":"))+"\n")
    print(f"{counts}, {len(gaps)} native-accepted typed gaps, {len(bad_render)} canonical differences")
    print(f"{sum(equality.values())}/{len(equality)} equal native raw trees, "
          f"{sum(rejected_contracts.values())}/{len(rejected_contracts)} matching typed rejection contracts")
    print(f"Native-accepted SQL with an empty catalog: {dict(static_counts)}")
    if args.require_complete:
        assert not gaps and not bad_render and not missing_rejections and all(rejected_contracts.values())


if __name__ == "__main__":
    main()
