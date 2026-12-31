#!/usr/bin/env python3
"""Replay all members and wider controls of the finite SQL invocation certificates."""
import argparse
from sql_family_context import invocation, unbound
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_sql_polymorphic_projection_cli import check_body, family_body
from check_assurance_cli import EXE, EXIT_CODES
from check_polymorphic_source_calls import COMMIT, SOURCES, digest, encoded, population
from check_postgresql_cli import connection, sql_identifier
from check_postgresql_grammar_cli import require

# Bind both spellings before allowing any native call. The ordered observations
# cover the exact calls, including failures outside the certified domains.
REVIEWED = "db2bdc2be57036abcd03ce4f56ee90bedfa07424490102a6a88a47b93710b57a"
OBSERVATIONS = "5dcc8b06f2ddf11843a1654b87f9da67b361d361cca5a70b4963ac426ec03815"
# Keep the archived SQL reports verifiable. Only the canonical hash of
# arrays.sql:554 (unnest2) changed when the printer preserved FROM commas.
UNNEST2_SOURCE = "48517fb0face326d8cb4921caa7df41b10e5b1ac90ec9b1de445c257798a0c6d"
UNNEST2_CROSS = "bd88ae197ecac9d761e3fd6089018f9aa7d22ea97b5cf865b9f239a74a2f3089"
UNNEST2_COMMA = "c66ad1b9a7a9b17ee86de1c3c47211d3eaff9d7d27bb2527ca78860932784c16"
COMMA_REVIEWED = "e5f6ee7f1e0eb749fedd285e3f243c2b2696d2269c853f30c1dabc2a5e7bb011"
COMMA_OBSERVATIONS = "c25e7cf3448373283e445f978897fbeb4fd7142d49a7a913eb4700cb448fe070"
EXPECTED = {"broad": 68, "arithmetic": 22, "member/00000": 601, "widerSuccess/00000": 20,
            "widerRejected/42883": 54, "widerRejected/42P13": 3}
SCOPE = ("All listed input vectors, in declared input order, with fully supplied arguments, packed variadics "
         "and the indicated caller record descriptor. Each family uses one element type. "
         "The simple and compatible families vary independently.")
NUMBERS = ["integer", "bigint", "numeric"]
ELEMENTS = NUMBERS + ["boolean", "text", "json", "date"]
RANGES = {"integer": "int4", "bigint": "int8", "numeric": "num", "date": "date",
          "timestamp": "ts", "timestamptz": "tstz"}
SIMPLE = {2283: "element", 2277: "array", 3831: "range", 4537: "multirange"}
COMMON = {5077: "element", 5079: "element", 5078: "array", 5080: "range", 4538: "multirange"}
FIXED = {16: "boolean", 23: "integer", 25: "text", 1007: "integer[]"}
VALUES = {"boolean": "TRUE", "text": "'abc'", "json": "'42'", "date": "'2020-01-12'",
          "timestamp": "'2020-01-12 01:00:00'", "timestamptz": "'2020-01-12 01:00:00+00'",
          "integer": "3", "bigint": "3000000000", "numeric": "3.125"}
UPPER = {"integer": "7", "bigint": "3000000007", "numeric": "7.625", "date": "'2020-01-17'",
         "timestamp": "'2020-01-17 01:00:00'", "timestamptz": "'2020-01-17 01:00:00+00'"}


def vectors(proc, arithmetic):
    """Generate the product independently using pg_proc argument OIDs."""
    def domain(family):
        shapes = {family[o] for o in proc["args"] if o in family}
        if not shapes:
            return [None]
        if arithmetic:
            return NUMBERS
        return list(RANGES) if {"range", "multirange"} & shapes else ELEMENTS

    def actual(oid, simple, common):
        if oid in FIXED:
            return FIXED[oid]
        family, elem = (SIMPLE, simple) if oid in SIMPLE else (COMMON, common)
        shape = family[oid]
        if shape in ("range", "multirange"):
            return RANGES[elem] + shape
        return elem + ("[]" if shape == "array" else "")

    result = []
    for simple, common in product(domain(SIMPLE), domain(COMMON)):
        args = [actual(o, simple, common) for o in proc["args"]]
        descriptor = None
        if proc["result"] == 2249 and not proc.get("parameterLayout"):
            require(proc["setResult"] and proc["args"] == [2277], proc)
            descriptor = [{"name": "index", "type": "integer", "nullable": True},
                          {"name": "value", "type": simple, "nullable": True}]
        result.append({"types": args, "expectedRecord": descriptor})
    return result


def literal(t):
    if t in VALUES:
        return f"({VALUES[t]})::{t}"
    if t.endswith("[]"):
        v = literal(t[:-2])
        return f"ARRAY[{v},{v}]::{t}"
    elem, = [e for e, name in RANGES.items() if t in (name + "range", name + "multirange")]
    interval = f"{RANGES[elem]}range({literal(elem)},({UPPER[elem]})::{elem})"
    return f"{t}({interval})" if t.endswith("multirange") else interval


def command(proc, vector):
    name = ".".join(sql_identifier(proc[k]) for k in ("schema", "name"))
    args = list(map(literal, vector["types"]))
    if proc["name"] == "unnest2":
        args = [f"ARRAY[{args[0]},{args[0]}]"]
    layout = proc.get("parameterLayout", {})
    if layout.get("variadic"):
        require(layout["modes"][-1] == "v" and vector["types"][-1].endswith("[]"), proc)
        args[-1] = "VARIADIC " + args[-1]
    if proc["kind"] == "p":
        inputs = iter(args)
        all_args = ["NULL" if mode == "o" else next(inputs) for mode in layout.get("modes", ["i"] * len(args))]
        require(next(inputs, None) is None, proc)
        return f"CALL {name}({', '.join(all_args)})"
    suffix = ""
    if record := vector["expectedRecord"]:
        suffix = " AS tab(" + ", ".join(sql_identifier(c["name"]) + " " + c["type"] for c in record) + ")"
    return f"SELECT * FROM {name}({', '.join(args)}){suffix}"


def observe(conn, definition, sql):
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        conn.execute("SET LOCAL TIME ZONE 'UTC'")
        # A native refusal is counted only during invocation. Registration
        # and descriptor decoding errors must propagate to the test driver.
        conn.execute(definition, prepare=False)
        try:
            cursor = conn.execute(sql, prepare=False)
        except psycopg.Error as exc:
            return {"sqlstate": exc.sqlstate, "primary": exc.diag.message_primary}
        result = cursor.pgresult
        fields = [[col.name, conn.execute("SELECT format_type(%s::oid,NULL)", (col.type_code,)).fetchone()[0]]
                  for col in cursor.description or ()]
        data = [[None if (v := result.get_value(i, j)) is None else v.decode()
                 for j in range(result.nfields)] for i in range(result.ntuples)]
        return {"sqlstate": "00000", "fields": fields, "rows": data}


def assurance(binary, text, tier, schema=None):
    args = ["--schema", schema] if schema else []
    proc = subprocess.run([binary, "--assurance", tier, *args], input=text, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    result = json.loads(proc.stdout)
    require(proc.returncode == EXIT_CODES[result["status"]] and not proc.stderr, (text, result, proc.stderr))
    return result


def deferred(binary, forms, family, schema):
    schema.write_text('{"tables":[]}')
    for text in forms:
        for tier in ("contract", "checked"):
            conditional = assurance(binary, text, tier)
            require("familyContext" in conditional, ("missing family partition", text))
            result = invocation(conditional)
            require(result["status"] == "unsupported" and result["stage"] == "sql-body" and
                    result["diagnostic"]["code"] == "routine_polymorphic_invocation" and
                    result["creationAssurance"]["status"] == ("valid" if tier == "contract" else "checked") and
                    result["polymorphicFamily"] == family, ("changed default invocation", text, result))
            explicit = assurance(binary, text, tier, schema)
            if ops := family_body(family):
                explicit = check_body(explicit, tier, ops)
            require(explicit["status"] == "unsupported" and "polymorphicFamily" not in explicit,
                    ("explicit catalog inherited the initial family", text, explicit))


def supplied(binary, forms, vector, schema):
    context = {"tables": [], "routineInvocationTypes": vector["types"]}
    if vector["expectedRecord"]:
        context["plpgsqlExpectedRecord"] = vector["expectedRecord"]
    schema.write_text(json.dumps(context))
    results = []
    for text in forms:
        claim = assurance(binary, text, "contract", schema)
        check = assurance(binary, text, "checked", schema)
        status = claim["status"]
        require("polymorphicFamily" not in claim and "polymorphicFamily" not in check and
                check["status"] == {"valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[status]
                and check.get("diagnostic") == claim.get("diagnostic")
                and check.get("routineOutputColumns") == claim.get("routineOutputColumns"), (text, vector, claim, check))
        if status == "valid":
            require(claim["evidence"] == "declarative-derivation" and check["evidence"] == "checker-acceptance",
                    (text, vector, claim, check))
        results.append({"status": status, "code": claim.get("diagnostic", {}).get("code"),
                        "outputs": claim.get("routineOutputColumns", [])})
    require(results[0] == results[1], ("changed typed invocation", vector, results))
    return results[0]


CONTAINER_SCOPE = ("One SELECT row on entry after legal scalar binding and family coercion. Requires stock overloads, "
                   "normalized linked ranges, empty or one-dimensional arrays with representable bounds and sizes, "
                   "and successful element output and text casts. NULL is distinct from an empty value. "
                   "An omitted text default applies only to an absent argument.")


def container_program(proc, source, outputs, slot):
    """Independent parser for the reviewed SELECT fragment. Preserve case inside quoted names."""
    # Exactly one lexical token at each non-whitespace position. No comments,
    # multi-statement text, operators other than concatenation, or ignored suffix.
    lexeme = re.compile(r"""\s*(\$[1-9][0-9]*|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|"(?:[^"]|"")+"|'(?:[^']|'')*'|::|\|\||[\[\](),.])""")
    tokens, offset = [], 0
    source = source.strip()
    while offset < len(source):
        match = lexeme.match(source, offset)
        if not match or len(tokens) >= 128:
            return None
        tokens.append(match[1])
        offset = match.end()
    i = 0
    elements = {2277: 2283, 5078: 5077}
    arrays = {v: k for k, v in elements.items()}
    ranges = {3831: 2283, 5080: 5077}
    parts = {4537: 2283, 4538: 5077}
    paired = {3831: 4537, 5080: 4538}
    joined = {v: k for k, v in paired.items()}

    def normalize(oid):
        return 5077 if oid == 5079 else oid

    def accept(token):
        nonlocal i
        if i < len(tokens) and tokens[i].lower() == token:
            i += 1
            return True
        return False

    def take(token):
        if not accept(token):
            raise ValueError(token)

    def consume():
        nonlocal i
        token = tokens[i]
        i += 1
        return token

    def identifier(token):
        return token[1:-1].replace('""', '"') if token.startswith('"') else token.lower()

    def ref(node):
        if node[0] != "input":
            raise ValueError(node)
        return node[1]

    def combine(left, right, fn="||"):
        a, x = left
        b, y = right
        if fn in ("||", "array_prepend") and arrays.get(a) == b:
            return b, ["prepend", x, ref(y)]
        if fn in ("||", "array_append") and arrays.get(b) == a:
            return a, ["append", y, ref(x)]
        if fn == "||" and a == b and a in elements and x[0] != "concat" and y[0] != "concat":
            return a, ["concat", x, y]
        if fn == "array_to_string" and a in elements and b == 25:
            return 25, ["array_to_string", ref(x), ref(y)]
        raise ValueError(fn)

    def literal():
        x = consume()
        if not x.startswith("'"):
            raise ValueError(x)
        return 25, ["text", x[1:-1].replace("''", "'")]

    def primary():
        if accept("("):
            first = expression()
            take(")")
            return first
        if accept("array"):
            take("[")
            base, value = expression()
            items = [value]
            while accept(","):
                t, value = expression()
                if t != base:
                    raise ValueError(t)
                items.append(value)
            take("]")
            return arrays[base], ["array", *items]
        if accept("cast"):
            take("(")
            answer = literal()
            take("as")
            take("text")
            take(")")
            return answer
        if tokens[i].startswith("'"):
            answer = literal()
            take("::")
            take("text")
            return answer
        word = consume()
        name = identifier(word)
        if accept("."):
            if name != "pg_catalog":
                raise ValueError(name)
            name = identifier(consume())
            if tokens[i] != "(":
                raise ValueError(name)
        if accept("("):
            first = expression()
            if accept(","):
                second = expression()
                take(")")
                return combine(first, second, name)
            take(")")
            oid, value = first
            pos = ref(value)
            if name in ("lower", "upper"):
                if oid in ranges:
                    return ranges[oid], [name, pos]
                return parts[oid], ["multi" + name.title(), pos]
            if name == "range_merge":
                return joined[oid], [name, pos]
            if name == "multirange":
                return paired[oid], [name, pos]
            raise ValueError(name)
        position = slot(word)
        if position is None:
            raise ValueError(word)
        return normalize(proc["args"][position]), ["input", position + 1]

    def expression():
        oid, node = primary()
        if accept("["):
            n = consume()
            if not n.isdecimal() or int(n) >= 2**31:
                raise ValueError(n)
            take("]")
            oid, node = elements[oid], ["index", ref(node), int(n)]
        if accept("||"):
            return combine((oid, node), primary())
        return oid, node

    try:
        targets = [expression()]
        while accept(","):
            targets.append(expression())
        if i != len(tokens) or [t for t, _ in targets] != list(map(normalize, outputs)):
            return None
        if any(t not in SHAPE_NAMES for t, _ in targets):
            return None
    except (IndexError, KeyError, ValueError):
        return None
    code = [x for _, x in targets]
    if not any(x[0] not in ("input", "text") and
               (x[0] != "array" or any(y[0] != "input" for y in x[1:])) for x in code):
        return None
    return {"tokens": code, "scope": CONTAINER_SCOPE, "discarded": False}


def container_argument(t):
    """Structured independent inputs for the fixed literals. A NULL value is None."""
    if t.endswith("[]"):
        return {"lower": 1, "cells": [symbolic_argument(t[:-2])] * 2}
    if t.endswith("range"):
        elem, = [k for k, name in RANGES.items() if t in (name + "range", name + "multirange")]
        span = (symbolic_argument(elem), UPPER[elem].strip("'"), True, False)
        return {"parts": [span]} if t.endswith("multirange") else {"span": span}
    return symbolic_argument(t)


def container_rows(program, inputs, types=None):
    def span_text(span):
        if span is None:
            return "empty"
        def bound(x):
            return "" if x is None else ('"' + x + '"' if " " in x else x)
        lo, hi, inc, end = span
        return ("[" if inc else "(") + bound(lo) + "," + bound(hi) + ("]" if end else ")")

    def render(x):
        if not isinstance(x, dict):
            return x
        if "cells" in x:
            n, xs = x["lower"], x["cells"]
            dims = f"[{n}:{n+len(xs)-1}]=" if xs and n != 1 else ""
            if not xs:
                return "{}"
            token = "array:" + ",".join(map(str, range(1, len(xs) + 1)))
            return dims + symbolic_rows({"tokens": [token], "discarded": False}, xs)[0][0]
        if "span" in x:
            return span_text(x["span"])
        return "{" + ",".join(map(span_text, x["parts"])) + "}"

    def as_text(index):
        value = inputs[index-1]
        if value is not None and types and types[index-1] == "boolean":
            return {"t": "true", "f": "false"}[value]
        return value

    def cell(token):
        kind, *args = token
        if kind == "prefixText":
            value = as_text(args[1])
            return args[0] + value if value is not None else None
        if kind == "quote":
            start, fallback, sep, index = args
            left = inputs[start-1]
            if left is None:
                left = fallback
            if left is None:
                return None
            value = as_text(index)
            quoted = "NULL" if value is None else (("E" if "\\" in value else "") + "'" +
                      value.replace("\\", "\\\\").replace("'", "''") + "'")
            return left + sep + quoted
        if kind == "text":
            return args[0]
        if kind == "array":
            return {"lower": 1, "cells": list(map(cell, args))}
        if kind == "concat":
            x, y = map(cell, args)
            if x is None or y is None:
                return x or y
            return {"lower": x["lower"] if x["cells"] else y["lower"], "cells": x["cells"] + y["cells"]}
        if kind in ("prepend", "append"):
            a = inputs[args[1]-1] or {"lower": 1, "cells": []}
            xs, x = a["cells"], cell(args[0])
            return {"lower": a["lower"] if xs else 1,
                    "cells": [x] + xs if kind == "prepend" else xs + [x]}
        value = inputs[args[0]-1]
        if value is None or kind == "input":
            return value
        if kind == "array_to_string":
            sep = inputs[args[1]-1]
            return None if sep is None else sep.join(x for x in value["cells"] if x is not None)
        if kind == "index":
            i = args[1] - value["lower"]
            return value["cells"][i] if 0 <= i < len(value["cells"]) else None
        if kind == "multirange":
            return {"parts": [] if value["span"] is None else [value["span"]]}
        if kind == "range_merge":
            parts = value["parts"]
            return {"span": (parts[0][0], parts[-1][1], parts[0][2], parts[-1][3]) if parts else None}
        if kind in ("lower", "upper"):
            x = value["span"]
            return x[int(kind == "upper")] if x else None
        require(kind in ("multiLower", "multiUpper"), token)
        parts = value["parts"]
        return (parts[0][0] if kind == "multiLower" else parts[-1][1]) if parts else None
    return [[render(cell(token)) for token in program["tokens"]]]


def text_program(proc, source, slot, outputs):
    if outputs != [25]:
        return None
    string = r"'((?:[^']|'')*)'"
    cell = r'(\$[1-9][0-9]*|[A-Za-z_]\w*|"[^"]+")'
    def read(x, oids):
        index = slot(x)
        if index is None or proc["args"][index] not in oids:
            raise ValueError(x)
        return index + 1
    def unquote(s):
        return s.replace("''", "'")
    def result(op):
        return {"scope": CONTAINER_SCOPE, "tokens": [op], "discarded": False}
    text = source.strip()
    if text.startswith("(") and text.endswith(")"):
        text = text[1:-1]
    try:
        scalar = [2283, 5077, 5079]
        if m := re.fullmatch(string + r"\s*\|\|\s*(?:" + cell + r"\s*::\s*text|cast\(" + cell + r" as text\))", text, re.I):
            return result(["prefixText", unquote(m[1]), read(m[2] or m[3], scalar)])
        lhs = rf"(?:coalesce\({cell}\s*,\s*{string}\)|{cell})\s*\|\|\s*{string}"
        rhs = r'(?:(?:pg_catalog|"pg_catalog")\.)?(?:quote_nullable|"quote_nullable")\(' + cell + r'\)'
        if m := re.fullmatch(r"(\(?)" + lhs + r"(\)?)\s*\|\|\s*" + rhs, text, re.I):
            if bool(m[1]) != bool(m[6]) or any(z in text for z in re.findall(r'"(?:pg_catalog|quote_nullable)"', text, re.I)
                                                   if z != z.lower()):
                return None
            return result(["quote", read(m[2] or m[4], [25]), unquote(m[3]) if m[3] is not None else None,
                           unquote(m[5]), read(m[7], scalar)])
    except ValueError:
        return None
    return None


GUARDED_VALUE_SCOPE = ("On entry under the outputShape guard, with stock operators, canonical range bounds and successful "
                       "arithmetic, ordering, equality and assignment as applicable. Arrays are empty or one-dimensional "
                       "except for the matrix scan with two dimensions. Rows are unordered, with the declared or supplied result descriptor.")


def guarded_program(proc, source, outputs, slot):
    """Recover guarded scalar operations and exact generator wiring from each pg_proc spelling."""
    if not re.fullmatch(r'[\w$".,()\[\]+ \t\n\r]+', source):
        return None
    if '"' in re.sub(r'"([a-z_][a-z_0-9]*)"', r'\1', source):
        return None
    body = re.sub(r'"([a-z_][a-z_0-9]*)"', r'\1', source).lower()
    body = re.sub(r"\s+", " ", body).strip()
    body = re.sub(r"\((\$\d+)\)(?=\[)", r"\1", body)
    elements = {2277: 2283, 5078: 5077}
    arrays = {2283: 2277, 5077: 5078}
    names = {"lower": {3831: 2283, 5080: 5077, 4537: 2283, 4538: 5077}}
    dims = []
    columns = []
    aliases = []

    def reject(condition):
        if not condition:
            raise ValueError

    def ref(name):
        index = slot(name)
        reject(index is not None)
        return index + 1, proc["args"][index]

    def peel(text):
        if text.startswith("(") and text.endswith(")"):
            text = text[1:-1].strip()
        return text

    def integer(text):
        reject(text.isdecimal() and int(text) < 2**31)
        return int(text)

    def scalar(text):
        text = text.strip()
        if m := re.fullmatch(r"(lower|upper)\((\$\d+|\w+)\)", text):
            i, oid = ref(m[2])
            name = "multi" + m[1].title() if oid in (4537, 4538) else m[1]
            return names["lower"][oid], [name, i]
        if m := re.fullmatch(r"(\$\d+|\w+)\[(\d+)\]", text):
            i, oid = ref(m[1])
            return elements[oid], ["index", i, integer(m[2])]
        i, oid = ref(text)
        reject(oid in (2283, 5077, 5079))
        return (5077 if oid == 5079 else oid), ["input", i]

    def same(*terms):
        reject(len({t for t, _ in terms}) == 1)
        return terms[0][0], [node for _, node in terms]

    def emit(token, expected):
        reject(expected == [5077 if t == 5079 else t for t in outputs])
        return {"tokens": [token], "discarded": False, "scope": GUARDED_VALUE_SCOPE}

    def generator(part):
        if m := re.fullmatch(r"generate_subscripts\((\$\d+), *(\d+)\) (?:as )?(\w+)(?:\((\w+)\))?", part):
            name, dimension, table, col = m.groups()
        else:
            m = re.fullmatch(r"generate_series\(array_lower\((\$\d+), *(\d+)\), *array_upper\((\$\d+), *(\d+)\)\)"
                             r" (?:as )?(\w+)(?:\((\w+)\))?", part)
            reject(m and m.groups()[:2] == m.groups()[2:4])
            name, dimension, table, col = m[1], m[2], m[5], m[6]
        col = col or table
        reject(col not in columns and table not in aliases and slot(table) is None and slot(col) is None)
        reject(integer(dimension) == len(columns) + 1)
        columns.append(col)
        aliases.append(table)
        dims.append(ref(name))

    def subscript(text):
        m = re.fullmatch(r"(\$\d+)((?:\[\w+\]){1,2})", text)
        reject(m and re.findall(r"\[(\w+)\]", m[2]) == columns)
        i, t = ref(m[1])
        reject(dims == [(i, t)] * len(columns))
        return elements[t], i

    try:
        if " from generate_" in body or " from (generate_" in body:
            reject(proc["kind"] == "f")
            expr, source = body.split(" from ", 1)
            for part in re.split(r"(?:, *| cross join )(?=generate_)", peel(source)):
                generator(part)
            if m := re.fullmatch(r"(least|greatest)\(([^,]+), *min\((.+)\)\)", expr):
                t, operand = scalar(m[2])
                element, index = subscript(m[3])
                reject(t == element and len(columns) == 1)
                return emit([m[1] + "Min", operand, index], [t])
            if m := re.fullmatch(r"min\((.+)\)", expr):
                element, index = subscript(m[1])
                reject(len(columns) == 1)
                return emit(["min", index], [element])
            reject(proc.get("setResult"))
            indexed = re.fullmatch(r'(\w+) as index, *(.+) as value', expr)
            element, index = subscript(indexed[2] if indexed else expr)
            if indexed:
                reject(columns == [indexed[1]])
                if proc["result"] == 2249 and not proc.get("parameterLayout"):
                    reject(len(proc["args"]) == 1)
                    outputs = [23, element]
                return emit(["indexed", index], [23, element])
            return emit(["scan" if len(columns) == 1 else "matrix", index], [element])

        expr = peel(body.removesuffix(" limit 1"))
        if proc["kind"] == "p":
            first, number = (a.strip() for a in expr.split(","))
            t, x = scalar(first)
            return emit(["assign", x, integer(number)], [t, t])
        if m := re.fullmatch(r"(least|greatest)\(([^,]+), *(.+)\)", expr):
            t, args = same(scalar(m[2]), scalar(m[3]))
            return emit([m[1], *args], [t])
        if m := re.fullmatch(r"(.+) is (not )?distinct from (.+)", expr):
            _, args = same(scalar(m[1]), scalar(m[3]))
            return emit(["distinct", bool(m[2]), *args], [16])
        if m := re.fullmatch(r"array\[(.+), *(.+)\]", expr):
            x, n = [s.strip() for s in peel(m[1]).split("+")]
            y, k = [s.strip() for s in peel(m[2]).split("+")]
            t, args = same(scalar(x), scalar(y))
            return emit(["offsets", args[0], integer(n), args[1], integer(k)], [arrays[t]])
        if "+" in expr:
            if m := re.fullmatch(r"\((.+\+.+)\) *\+ *(.+)", expr):
                expr = m[1] + "+" + m[2]
            terms = [s.strip() for s in expr.split("+")]
            if len(terms) == 2 and terms[1].isdecimal():
                t, x = scalar(terms[0])
                return emit(["offset", x, integer(terms[1])], [t])
            reject(len(terms) in (2, 3))
            t, args = same(*(scalar(term) for term in terms))
            return emit(["sum", *args], [t])
    except (KeyError, ValueError, IndexError):
        return None
    return None


def guarded_rows(program, inputs, types):
    """Interpret only the concrete vector domain in this gate, independently of observed values."""
    from datetime import date, timedelta
    from decimal import Decimal
    token, = program["tokens"]
    kind, *args = token

    def cell(x):
        return container_rows({"tokens": [x]}, inputs, types)[0][0]

    def plus(x, n):
        if x is None:
            return None
        if re.fullmatch(r"\d{4}-\d{2}-\d{2}", x):
            return str(date.fromisoformat(x) + timedelta(days=n))
        return str(Decimal(x) + n)

    def extremum(greatest, values):
        values = [x for x in values if x is not None]
        if not values:
            return None
        numeric = types[0].removesuffix("[]") in NUMBERS
        return (max if greatest else min)(values, key=Decimal if numeric else str)

    if kind == "sum":
        values = [cell(x) for x in args]
        return [[None if None in values else str(sum(map(Decimal, values)))]]
    if kind == "offset":
        return [[plus(cell(args[0]), args[1])]]
    if kind == "offsets":
        xs = [plus(cell(args[i]), args[i+1]) for i in (0, 2)]
        return symbolic_rows({"tokens": ["array:1,2"], "discarded": False}, xs)
    if kind == "assign":
        return [[cell(args[0]), str(args[1])]]
    if kind in ("least", "greatest"):
        return [[extremum(kind == "greatest", [cell(x) for x in args])]]
    if kind == "distinct":
        return [["t" if (cell(args[1]) != cell(args[2])) != args[0] else "f"]]
    if kind == "matrix":
        return [[x] for row in inputs[args[0]-1] or [] for x in row]
    source = inputs[args[-1]-1] or {"lower": 1, "cells": []}
    values = source["cells"]
    if kind == "indexed":
        return [[str(i), x] for i, x in enumerate(values, source["lower"])]
    if kind == "scan":
        return [[x] for x in values]
    require(kind in ("min", "leastMin", "greatestMin"), token)
    minimum = extremum(False, values)
    return [[minimum if kind == "min" else extremum(kind == "greatestMin", [cell(args[0]), minimum])]]


def symbolic_targets(text):
    """Keep ARRAY elements and quoted commas inside a single target."""
    start = 0
    depth = 0
    quote = None
    for i, ch in enumerate(text):
        if quote:
            if ch == quote:
                quote = None
        elif ch in ("'", '"'):
            quote = ch
        elif ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth < 0:
                return []
        elif ch == "," and not depth:
            yield text[start:i].strip()
            start = i + 1
    yield text[start:].strip()


def symbolic_body(proc, declaration=None):
    """Independently recover the row program from the registered body and argument OIDs."""
    select = re.fullmatch(r"\s*SELECT\s+(.+?)\s*;?\s*", proc["source"], re.I | re.S)
    if not select:
        return None
    defaults = False
    omitted = None
    if declaration is not None:
        # matchedProcRow lacks proargdefaults. Check the reviewed declaration
        # too, including the exact trailing literal default expressions.
        params = re.search(r"\(([^()]*)\)", declaration)
        if not params:
            return None
        if re.search(r"=|\bDEFAULT\b", params[1], re.I):
            element = r"(?:\w+\s+)?anyelement"
            assign = r"\s*(?:=|\bDEFAULT\b)\s*"
            signature = (rf"\s*{element}\s*,\s*{element}{assign}null\s*,\s*"
                         rf"(?:\w+\s+)?bool(?:ean)?{assign}(true|false)\s*")
            literal = re.fullmatch(r"\s*(?:\w+\s+)?anyelement" + assign + r"'((?:[^']|'')*)'\s*::\s*text\s*", params[1], re.I)
            if proc["args"] == [2283] and literal:
                omitted = literal[1].replace("''", "'")
            elif proc["args"] != [2283, 2283, 16] or not re.fullmatch(signature, params[1], re.I):
                return None
            else:
                defaults = True
    layout = proc.get("parameterLayout", {})
    modes = layout.get("modes", ["i"] * len(proc["args"]))
    names = [name for name, mode in zip(proc.get("argumentNames", [""] * len(modes)), modes, strict=True)
             if mode in ("i", "v", "b")]
    result = [oid for oid, mode in zip(layout.get("allTypes", proc["args"]), modes, strict=True)
              if mode in ("o", "t", "b")]
    discarded = proc["kind"] == "p" and not result
    tokens, types = [], []
    def slot(expr):
        if re.fullmatch(r"\$[1-9][0-9]*", expr):
            index = int(expr[1:]) - 1
            if index >= len(proc["args"]):
                return None
        elif re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*|"[^"]+"', expr):
            name = expr[1:-1] if expr.startswith('"') else expr.lower()
            if names.count(name) != 1:
                return None
            index = names.index(name)
        else:
            return None
        return index

    if proc["kind"] == "f" and not defaults:
        formatted = text_program(proc, select[1], slot, result or [proc["result"]])
        if omitted is not None:
            if not formatted or formatted["tokens"][0][0] != "prefixText" or formatted["tokens"][0][2] != 1:
                return None
            return {**formatted, "omittedText": omitted}
        if formatted:
            return formatted
        plan = container_program(proc, select[1], result or [proc["result"]], slot)
        if plan is not None:
            return plan
    if not defaults and omitted is None:
        guarded = guarded_program(proc, select[1], result or [proc["result"]], slot)
        if guarded is not None:
            return guarded

    for expr in symbolic_targets(select[1]):
        if re.fullmatch(r"NULL\s*::\s*(?:int|integer)|CAST\(NULL AS INTEGER\)", expr, re.I):
            tokens.append("null:integer")
            types.append(23)
            continue
        text = re.fullmatch(r"'([^']*)'\s*::\s*text|CAST\('([^']*)' AS TEXT\)", expr, re.I)
        if text:
            tokens.append("text:" + (text[1] if text[1] is not None else text[2]))
            types.append(25)
            continue
        array = re.fullmatch(r"ARRAY\s*\[(.+)\]", expr, re.I | re.S)
        if array:
            refs = [slot(x) for x in symbolic_targets(array[1])]
            if not refs or None in refs:
                return None
            oid = proc["args"][refs[0]]
            family = {2283: 2277, 5077: 5078, 5079: 5078}
            if oid not in family or not all(proc["args"][x] == oid for x in refs):
                return None
            tokens.append("array:" + ",".join(str(i + 1) for i in refs))
            types.append(family[oid])
            continue
        expr = expr[1:-1].strip() if expr.startswith("(") and expr.endswith(")") else expr
        branch = re.fullmatch(r"CASE\s+WHEN\s+(.+?)\s+THEN\s+(.+?)\s+ELSE\s+(.+?)\s+END",
                              expr, re.I | re.S)
        if branch:
            test, yes, no = (slot(x) for x in branch.groups())
            if None in (test, yes, no) or proc["args"][test] != 16 or proc["args"][yes] != proc["args"][no]:
                return None
            tokens.append(f"case:{test + 1},{yes + 1},{no + 1}")
            types.append(proc["args"][yes])
            continue
        index = slot(expr)
        if index is None:
            return None
        tokens.append(f"input:{index + 1}")
        types.append(proc["args"][index])
    if not discarded and types != (result or [proc["result"]]):
        return None
    scope = "One SELECT row on entry after legal binding. Input cells retain their values including NULL."
    if any(token.startswith("array:") for token in tokens):
        scope += " ARRAY requires scalar elements with a stock array type, after family coercion."
    if defaults:
        scope += " On entry omitted arguments have their declared literal defaults. An explicit NULL is a supplied cell."
    return {"tokens": tokens, "discarded": discarded, "scope": scope}


def symbolic_argument(t):
    """PostgreSQL text format of the fixed arguments sent by literal()."""
    if t.endswith("[]"):
        cell = symbolic_argument(t[:-2])
        return "{" + cell + "," + cell + "}"
    if t.endswith("range"):
        elem, = [k for k, name in RANGES.items() if t in (name + "range", name + "multirange")]
        lo, hi = (x.strip("'") for x in (VALUES[elem], UPPER[elem]))
        if elem.startswith("timestamp"):
            lo, hi = f'"{lo}"', f'"{hi}"'
        interval = f"[{lo},{hi})"
        return "{" + interval + "}" if t.endswith("multirange") else interval
    return "t" if t == "boolean" else VALUES[t].strip("'")


def symbolic_rows(program, inputs, types=None):
    if program.get("scope") == GUARDED_VALUE_SCOPE:
        return guarded_rows(program, inputs, types)
    if program["tokens"] and isinstance(program["tokens"][0], list):
        return container_rows(program, inputs, types)

    def element(x):
        # PostgreSQL text array output for the reviewed comma-delimited
        # element types. Distinguish a NULL element from the string "NULL".
        if x is None:
            return "NULL"
        if not x or x.upper() == "NULL" or re.search(r'[,{}"\\\s]', x):
            return '"' + x.replace('\\', '\\\\').replace('"', '\\"') + '"'
        return x

    def cell(token):
        kind, value = token.split(":", 1)
        if kind == "input":
            return inputs[int(value) - 1]
        if kind == "text":
            return value
        if kind == "case":
            test, yes, no = (inputs[int(x) - 1] for x in value.split(","))
            require(test in ("t", "f", None), "invalid PostgreSQL boolean")
            return yes if test == "t" else no
        if kind == "array":
            return "{" + ",".join(element(inputs[int(x) - 1]) for x in value.split(",")) + "}"
        require(token == "null:integer", token)
        return None
    row = [cell(token) for token in program["tokens"]]
    return [] if program["discarded"] else [row]


def parametric_projection(proc):
    """Reconstruct plain slot reads independently from the registered pg_proc text and OIDs."""
    text = proc["source"].strip().rstrip(";").strip()
    match = re.fullmatch(r"select\s+(.+)", text, re.I)
    if not match:
        return None
    layout = proc.get("parameterLayout", {})
    modes = layout.get("modes", ["i"] * len(proc["args"]))
    names = [n for n, m in zip(proc.get("argumentNames", [""] * len(modes)), modes, strict=True)
             if m in ("i", "b", "v")]
    declared = [t for t, m in zip(layout.get("allTypes", proc["args"]), modes, strict=True)
                if m in ("o", "b", "t")] or [proc["result"]]
    positions = []
    for item in match[1].split(","):
        item = item.strip().lower()
        if re.fullmatch(r"\$[1-9]\d*", item):
            positions.append(int(item[1:]))
        elif item and names.count(item) == 1:
            positions.append(names.index(item) + 1)
        else:
            return None
    if [proc["args"][i-1] for i in positions] != declared:
        return None
    return {"parameterPositions": positions,
            "scope": "For every legal substitution of the declared types after argument binding, these input "
                     "positions have exactly the declared output types in order."}


SHAPE_NAMES = {16: "boolean", 23: "integer", 25: "text", 1007: "integer[]",
               2283: "anyelement", 2277: "anyarray", 3831: "anyrange", 4537: "anymultirange",
               5077: "anycompatible", 5079: "anycompatible", 5078: "anycompatiblearray",
               5080: "anycompatiblerange", 4538: "anycompatiblemultirange"}
SHAPE_SCOPE = ("Output types after legal argument binding with scalar elements, linked stock ranges, "
               "stock overloads and compatible collations. This proves no execution or caller admissibility.")


GUARDED_SCOPE = ("After legal binding with scalar elements, linked stock ranges, compatible collations and the "
                 "indicated stock operation. Anonymous records require the displayed caller types in order. No execution claim.")


def guarded_shape(proc, query, expected, names, slot, atom, split):
    """Read the bounded operator and generator forms independently from pg_proc.prosrc."""
    query = re.sub(r"\s+", " ", query).removesuffix(" limit 1")
    targets, source = (query.split(" from ", 1) if " from generate_" in query else (query, ""))
    columns, aliases = [], []
    element = {2277: 2283, 5078: 5077}
    if source:
        for generator in split(source, ","):
            subs = re.fullmatch(r"generate_subscripts\((\$\d+), *(\d+)\) (?:as )?(\w+)(?:\((\w+)\))?", generator)
            series = re.fullmatch(r"generate_series\(array_lower\((\$\d+), *(\d+)\), *"
                                  r"array_upper\((\$\d+), *(\d+)\)\) (?:as )?(\w+)(?:\((\w+)\))?", generator)
            if subs and slot(subs[1]) in element and int(subs[2]) < 2**31:
                alias, name = subs[3], subs[4] or subs[3]
            elif series and all(slot(series[i]) in element and int(series[i+1]) < 2**31 for i in (1, 3)):
                alias, name = series[5], series[6] or series[5]
            else:
                return None
            if name in names or alias in names or name in columns or alias in aliases or len(columns) >= 2:
                return None
            columns.append(name)
            aliases.append(alias)

    def scalar(text):
        if m := re.fullmatch(r"(\$?\w+)((?:\[\w+\]){1,2})", text):
            if all(i in columns for i in re.findall(r"\[(\w+)\]", m[2])):
                return element.get(slot(m[1]))
        oid = atom(text)
        return oid if oid in (2283, 5077, 5079) else None

    procedure = proc.get("kind") == "p"
    record = proc.get("result") == 2249 and proc.get("setResult") and not proc.get("parameterLayout")
    if record:
        if len(proc["args"]) != 1 or proc["args"][0] not in element:
            return None
        expected = [23, element[proc["args"][0]]]
    if procedure and expected == [2278]:
        expected = []
    items = [re.sub(r' as "\w+"$', "", expr) for expr in split(targets, ",")]
    op = "none"
    args = []
    if len(items) == 2:
        first, second = items
        if first in columns:
            actual = [23, scalar(second)]
        elif procedure and second.isdecimal() and int(second) < 2**31:
            op, args = "integerAssignment", [scalar(first)]
            actual = args * 2
        else:
            return None
    elif len(items) == 1:
        expr = items[0]
        if procedure and expr == "null::int":
            actual = []
        elif m := re.fullmatch(r"(least|greatest)\(([^,]+), *min\((.+)\)\)", expr):
            op, args = "orderedMinimum", [atom(m[2]), scalar(m[3])]
            actual = args[:1]
        elif m := re.fullmatch(r"min\((.+)\)", expr):
            op, args = "orderedMinimum", [scalar(m[1])]
            actual = args
        elif m := re.fullmatch(r"(?:least|greatest)\(([^,]+), *(.+)\)", expr):
            op, args = "ordering", [scalar(m[1]), scalar(m[2])]
            actual = args[:1]
        elif m := re.fullmatch(r"(.+) is (?:not )?distinct from (.+)", expr):
            op, args = "equality", [scalar(m[1]), scalar(m[2])]
            actual = [16]
        elif m := re.fullmatch(r"array\[(.+)\]", expr):
            pairs = [list(split(t, "+")) for t in split(m[1], ",")]
            if len(pairs) != 2 or not all(len(p) == 2 and p[1].isdecimal() and int(p[1]) < 2**31 for p in pairs):
                return None
            op, args = "integerOffset", [scalar(p[0]) for p in pairs]
            actual = [{2283: 2277, 5077: 5078, 5079: 5078}.get(args[0])]
        elif "+" in expr:
            terms = list(split(expr, "+"))
            if len(terms) == 2 and terms[1].isdecimal() and int(terms[1]) < 2**31:
                op, args = "integerOffset", [scalar(terms[0])]
            elif len(terms) in (2, 3):
                op, args = "homogeneousAddition", [scalar(x) for x in terms]
            else:
                return None
            actual = args[:1]
        else:
            actual = [scalar(expr)]
    else:
        return None
    if args and (any(t not in (2283, 5077, 5079) for t in args) or len({SHAPE_NAMES[t] for t in args}) != 1):
        return None
    if any(t not in SHAPE_NAMES for t in actual + expected):
        return None
    if [SHAPE_NAMES[t] for t in actual] != [SHAPE_NAMES[t] for t in expected]:
        return None
    return {"resultTypes": [SHAPE_NAMES[t] for t in expected], "scope": GUARDED_SCOPE, "operation": op,
            "generatorColumns": columns, "compatible": args[0] in COMMON if args else None, "callerRecord": bool(record)}


def applicable(proc, vector, shape):
    """Independently classify only the generated element domain, before examining native results."""
    if shape.get("callerRecord"):
        require([c["type"] for c in vector["expectedRecord"]] == concrete_shape(proc, vector, shape),
                "anonymous caller descriptor")
    if shape.get("operation", "none") == "none":
        return True
    axis = COMMON if shape["compatible"] else SIMPLE
    elements = set()
    for oid, ty in zip(proc["args"], vector["types"], strict=True):
        if oid in axis:
            if axis[oid] in ("range", "multirange"):
                ty, = [t for t, prefix in RANGES.items() if ty == prefix + axis[oid]]
            elements.add(ty.removesuffix("[]"))
    elem, = elements
    domain = {"homogeneousAddition": NUMBERS, "integerOffset": NUMBERS + ["date"],
              "integerAssignment": NUMBERS + ["text"], "orderedMinimum": NUMBERS + ["text", "date"],
              "ordering": NUMBERS + ["boolean", "text", "date"], "equality": NUMBERS + ["boolean", "text", "date"]}
    return elem in domain[shape["operation"]]


def output_shape(proc):
    """Cross-check the symbolic rule against registered SQL and pg_proc OIDs.

    This recognizer is only for the hash-bound source population. It uses
    no Lean syntax or family outcomes to choose the qualifying bodies.
    """
    match = re.fullmatch(r"select\s+(.+)", proc["source"].strip().rstrip(";").strip().lower(), re.DOTALL)
    if not match:
        return None
    layout = proc.get("parameterLayout", {})
    modes = layout.get("modes", ["i"] * len(proc["args"]))
    names = [n for n, m in zip(proc.get("argumentNames", [""] * len(modes)), modes, strict=True)
             if m in ("i", "b", "v")]
    expected = [t for t, m in zip(layout.get("allTypes", proc["args"]), modes, strict=True)
                if m in ("o", "b", "t")] or [proc["result"]]

    def slot(text):
        if re.fullmatch(r"\$[1-9]\d*", text) and int(text[1:]) <= len(proc["args"]):
            return proc["args"][int(text[1:])-1]
        if text and names.count(text) == 1:
            return proc["args"][names.index(text)]
        return None

    def atom(text):
        if re.fullmatch(r"'[^']*'::text", text):
            return 25
        if text.isdecimal() and int(text) < 2**31:
            return 23
        if part := re.fullmatch(r"(\$?\w+)\[(\d+)\]", text):
            return {2277: 2283, 5078: 5077}.get(slot(part[1])) if int(part[2]) < 2**31 else None
        if part := re.fullmatch(r"(lower|upper|range_merge|multirange)\((\$?\w+)\)", text):
            arg = slot(part[2])
            if part[1] == "range_merge":
                return {4537: 3831, 4538: 5080}.get(arg)
            if part[1] == "multirange":
                return {3831: 4537, 5080: 4538}.get(arg)
            return {3831: 2283, 4537: 2283, 5080: 5077, 4538: 5077}.get(arg)
        return slot(text)

    def split(text, delimiter):
        # Only the pinned definition texts are passed to this recognizer.
        # Keep commas in ARRAY, function arguments and text constants intact.
        start = depth = 0
        quoted = False
        for i, ch in enumerate(text):
            if ch == "'":
                quoted = not quoted
            elif not quoted:
                if ch in "([":
                    depth += 1
                elif ch in ")]":
                    depth -= 1
                elif not depth and text.startswith(delimiter, i):
                    yield text[start:i].strip()
                    start = i + len(delimiter)
        yield text[start:].strip()

    arrays = {2283: 2277, 5077: 5078, 5079: 5078}

    def component(text):
        if part := re.fullmatch(r"(?:quote_nullable\((\$?\w+)\)|(\$?\w+)::text)", text):
            return 25 if slot(part[1] or part[2]) in arrays else None
        if part := re.fullmatch(r"coalesce\((\$?\w+),\s*'[^']*'\)", text):
            return 25 if slot(part[1]) == 25 else None
        if part := re.fullmatch(r"(array_prepend|array_append|array_to_string)\((\$?\w+),\s*(\$?\w+)\)", text):
            a, b = slot(part[2]), slot(part[3])
            if part[1] == "array_to_string":
                return 25 if a in arrays.values() and b == 25 else None
            elem, arr = (a, b) if part[1] == "array_prepend" else (b, a)
            return arr if elem in arrays and arrays[elem] == arr else None
        return atom(text)

    def expression(text):
        parts = list(split(text, "||"))
        if len(parts) > 1:
            left = expression(" || ".join(parts[:-1]))
            right = expression(parts[-1])
            if (left == 25 and (right == 25 or re.fullmatch(r"'[^']*'", parts[-1]))) or (
                    right == 25 and len(parts) == 2 and re.fullmatch(r"'[^']*'", parts[0])):
                return 25
            if left in arrays.values() and (left == right or arrays.get(right) == left):
                return left
            if left in arrays and arrays[left] == right:
                return right
            return None
        if part := re.fullmatch(r"array\[([^\[\]]+)\]", text):
            items = {atom(x.strip()) for x in part[1].split(",")}
            if items == {2283}:
                return 2277
            if items and items <= {5077, 5079}:
                return 5078
            return None
        if part := re.fullmatch(r"case when (\S+) then (\S+) else (\S+) end", text):
            a, b = atom(part[2]), atom(part[3])
            return a if atom(part[1]) == 16 and a == b else None
        return component(text)

    guarded = guarded_shape(proc, match[1], expected, names, slot, atom, split)
    if guarded and (guarded["operation"] != "none" or guarded["generatorColumns"] or not guarded["resultTypes"]):
        guarded["broadApplies"] = [applicable(proc, v, guarded) for v in vectors(proc, False)]
        return guarded
    expressions = split(match[1], ",")
    actual = [expression(expr.strip()) for expr in expressions]
    if any(t not in SHAPE_NAMES for t in actual + expected):
        return None
    if [SHAPE_NAMES[t] for t in actual] != [SHAPE_NAMES[t] for t in expected]:
        return None
    return {"resultTypes": [SHAPE_NAMES[t] for t in expected], "scope": SHAPE_SCOPE}


def concrete_shape(proc, vector, shape):
    """Substitute the independent simple and compatible axes, including range subtypes."""
    mapping = {SHAPE_NAMES[t]: name for t, name in FIXED.items()}
    for oid, ty in zip(proc["args"], vector["types"], strict=True):
        if oid in FIXED:
            continue
        family = SIMPLE if oid in SIMPLE else COMMON
        elem = ty.removesuffix("[]")
        if family[oid] in ("range", "multirange"):
            elem, = [k for k, v in RANGES.items() if ty == v + family[oid]]
        for arg, kind in family.items():
            if kind in ("range", "multirange"):
                if elem not in RANGES:
                    continue
                resolved = RANGES[elem] + kind
            else:
                resolved = elem + ("[]" if kind == "array" else "")
            require(mapping.setdefault(SHAPE_NAMES[arg], resolved) == resolved, "inconsistent family substitution")
    types = [mapping[t] for t in shape["resultTypes"]]
    pg = {"timestamp": "timestamp without time zone", "timestamptz": "timestamp with time zone"}
    return [pg.get(t.removesuffix("[]"), t.removesuffix("[]")) + ("[]" if t.endswith("[]") else "")
            for t in types]


def first_failure(native):
    """Use PostgreSQL's own diagnosis to cross-check the predicted first failing operation."""
    primary = native["primary"]
    if native["sqlstate"] == "42P13" and primary == "return type mismatch in function declared to return record":
        return "result-assignment"
    require(native["sqlstate"] == "42883", native)
    if re.fullmatch(r"function min\((boolean|json)\) does not exist", primary):
        return "min"
    if primary == "could not identify a comparison function for type json":
        return "ordering"
    if primary == "operator does not exist: json = json":
        return "equality"
    if re.fullmatch(r"operator does not exist: .+ \+ .+", primary):
        return "operator+"
    raise AssertionError(("unreviewed first failure", native))


def projection(row, family, observations):
    """Reconstruct every vector, its disposition and the complete gap list from independent outcomes."""
    proc = row["creationContracts"]["source"]["matchedProcRow"]
    other = row["creationContracts"]["canonical"]["matchedProcRow"]
    require({**proc, "source": other["source"]} == other, "changed pg_proc projection")
    broad = vectors(proc, False)
    members = vectors(proc, family["domain"] == "arithmetic")
    require(encoded(family["broadVectors"]) == encoded(broad), ("incomplete broad vectors", row["line"]))
    require(encoded(family["vectors"]) == encoded(members) and family["count"] == len(members), ("incomplete vectors", row["line"]))
    declaration = definition(row)
    program = symbolic_body(proc, declaration)
    require(encoded(program) == encoded(symbolic_body(other, declaration)) == encoded(family["symbolicBody"]),
            ("changed symbolic row program", row["source"], row["line"]))
    parametric = parametric_projection(proc)
    require(encoded(parametric) == encoded(family["parametricProjection"]), "incorrect projection proof")
    shape = output_shape(proc)
    require(encoded(shape) == encoded(family["outputShape"]), ("incorrect output derivation", row["line"], shape))
    gaps, calls, refusals, accepted = [], [], [], []
    for vector, (typed, native) in zip(broad, observations, strict=True):
        sql = command(proc, vector)
        require(typed["status"] in ("valid", "invalid", "unsupported") and
                (typed["code"] is None if typed["status"] == "valid" else bool(typed["code"])), typed)
        state = native["sqlstate"]
        guarded_value = program and program["scope"] == GUARDED_VALUE_SCOPE
        if guarded_value:
            require(shape and "broadApplies" in shape, ("missing operator guard", sql))
        if program and (not guarded_value or applicable(proc, vector, shape)):
            argument = container_argument if guarded_value or program["scope"] == CONTAINER_SCOPE else symbolic_argument
            cells = [argument(t) for t in vector["types"]]
            if proc["name"] == "unnest2":
                require(program["tokens"] == [["matrix", 1]], "matrix specialization lost")
                cells = [[cells[0]["cells"], cells[0]["cells"]]]
            require(state == "00000" and native["rows"] == symbolic_rows(program, cells, vector["types"]),
                    ("symbolic value mismatch", sql, program, native))
        if shape:
            require(applicable(proc, vector, shape) == (typed["status"] == "valid"),
                    ("operator premise disagrees with invocation", sql, shape))
        if typed["status"] == "valid":
            require(state == "00000", (sql, typed, native))
            accepted.append(vector)
            if shape:
                predicted = concrete_shape(proc, vector, shape)
                require(predicted == [field[1] for field in native["fields"]], ("result types", proc, vector, predicted))
            if typed["outputs"]:
                alias = {"int32": "integer", "bool": "boolean", "timestamp": "timestamp without time zone",
                         "timestamp[]": "timestamp without time zone[]"}
                fields = [[c["name"], alias.get(c["type"], c["type"])] for c in typed["outputs"]]
                require(native["fields"] == fields, (sql, typed, native))
            if parametric:
                spellings = {"timestamp": "timestamp without time zone", "timestamptz": "timestamp with time zone"}
                projected = [spellings.get(t, t) for t in
                             (vector["types"][i-1] for i in parametric["parameterPositions"])]
                require(projected == [field[1] for field in native["fields"]], ("projection types", proc, vector))
            kind = "member" if vector in members else "widerSuccess"
        else:
            require(vector not in members and not parametric and (not shape or not applicable(proc, vector, shape)) and typed["status"] == "invalid"
                    and typed["code"] == "postgresql." + state and typed["outputs"] == [],
                    ("invalid family membership or refusal", sql, typed, native))
            gaps.append({"call": vector, "code": typed["code"], "status": typed["status"]})
            refusals.append({"call": vector, "sqlstate": state, "cause": first_failure(native)})
            kind = "widerRejected"
        calls.append({**vector, "kind": kind, "typed": typed, "sql": sql, "native": native})
    decisions = {"count": len(broad), "accepted": accepted, "validCount": len(broad) - len(refusals), "refutations": refusals}
    require(encoded(family["broadDecisions"]) == encoded(decisions), ("changed broad decision proof", decisions))
    require(family["scope"] == SCOPE and encoded(gaps) == encoded(family["broaderGaps"])
            and family["domain"] == ("arithmetic" if gaps else "broad"),
            ("incorrect domain or lost broader outcomes", gaps, family))
    return {**{k: row[k] for k in ("source", "line", "sqlSha256", "canonicalSha256")}, "formalOids": proc["args"],
            "domain": family["domain"], "count": len(members), "calls": calls,
            "parametricProjection": parametric, "outputShape": shape, "broadDecisions": decisions}


def occurrence(conn, binary, row, forms, family, schema, pool):
    proc = row["creationContracts"]["source"]["matchedProcRow"]
    broad = vectors(proc, False)
    observations = []
    # The native connection is sequential. Each CLI worker owns its schema
    # file, and the result iterator preserves the product order.
    checks = [pool.submit(supplied, binary, forms, v, schema.with_name(f"input-{i}.json"))
              for i, v in enumerate(broad)]
    for vector, future in zip(broad, checks, strict=True):
        typed = future.result()
        sql = command(proc, vector)
        native, printed = [observe(conn, text, sql) for text in forms]
        require(native == printed, (row["line"], sql, native, printed))
        observations.append((typed, native))
    return projection(row, family, observations)


def counts(records):
    totals = Counter(r["domain"] for r in records)
    for record in records:
        for c in record["calls"]:
            totals[c["kind"] + "/" + c["native"]["sqlstate"]] += 1
    return totals


def canonical_pin(reference, *, baseline=False):
    """Replay a declaration from the archived source inventory against a live parser."""
    original = reference["canonicalSha256"]
    if reference["sqlSha256"] == UNNEST2_SOURCE:
        require(original == UNNEST2_CROSS, "changed archived unnest2 spelling")
        if not baseline:
            return UNNEST2_COMMA
    return original


def reviewed(sql, *, current=False):
    selected = population(sql, "sql")
    cohort = digest(encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in selected]))
    require(cohort == COMMA_REVIEWED or (not current and cohort == REVIEWED),
            ("changed SQL family source or rendering", cohort))
    require([r for r in sql["definitions"] if "initialPolymorphicFamily" in r] == selected,
            "unexpected or missing certificate outside the deferred cohort")
    return selected, COMMA_OBSERVATIONS if cohort == COMMA_REVIEWED else OBSERVATIONS


def definition(row):
    path = (SOURCES / row["source"]).resolve()
    require(path.is_relative_to(SOURCES.resolve()), "unexpected SQL source path")
    source = path.read_text()
    start, end = row["startChar"], row["endChar"]
    require(0 <= start < end <= len(source) and row["line"] == source.count("\n", 0, start) + 1
            and digest(source[start:end].encode()) == row["sqlSha256"], "changed SQL source span")
    return source[start:end]


def validate(sql, report, sql_sha256=None):
    """Verify the original SQL body file and every saved observation without a database or CLI."""
    try:
        # Use the exact serialization written by check_sql_source_bodies.py.
        body_hash = digest((json.dumps(sql, indent=2) + "\n").encode())
        native = sql["definitionReplay"]
        require((sql_sha256 is None or sql_sha256 == body_hash) and report["sqlBodiesSha256"] == body_hash,
                "changed SQL body report")
        require(report["parserSha256"] == sql["binarySha256"]
                and report["postgresSha256"] == native["postgresSha256"]
                and report["postgresCommit"] == sql["postgresCommit"] == COMMIT
                and report["serverVersion"] == 160015 and native["serverVersion"] == "160015"
                and all(re.fullmatch("[0-9a-f]{64}", report[k]) for k in ("parserSha256", "postgresSha256")),
                "mixed family receipt provenance")
        records = report["occurrences"]
        programs = []
        selected, expected = reviewed(sql)
        for row, record in zip(selected, records, strict=True):
            definition(row)
            require(row["body"] == "typed" and row["definitionBody"] == "polymorphic-raw-body"
                    and unbound(row)["contract"] == "unsupported" and row["contractProfile"] == "sqlean-pg16-routine-body-v0.1"
                    and row["nativeCreateSqlstate"] == row["nativeCanonicalCreateSqlstate"] == "00000",
                    "changed deferred body or native creation")
            family = row["initialPolymorphicFamily"]["source"]
            for form in ("source", "canonical"):
                creation = row["initialCreationContract"][form]
                registration = row["creationContracts"][form]
                require(creation["stage"] == "sql-creation" and creation["status"] == registration["status"] == "valid"
                        and registration["matchedProcRow"]["name"] == row["name"]
                        and encoded(row["initialPolymorphicFamily"][form]) == encoded(family),
                        "changed creation or family across spellings")
            if family["symbolicBody"]:
                programs.append(record)
            pairs = ((call["typed"], call["native"]) for call in record["calls"])
            require(encoded(record) == encoded(projection(row, family, pairs)),
                    ("changed occurrence, invocation or class", row["source"], row["line"]))
        totals = counts(records)
        require(encoded(totals) == encoded(report["counts"]) == encoded(EXPECTED), "changed SQL family totals")
        receipt = digest(encoded(records))
        require(receipt == report["observationsSha256"] == expected, ("changed SQL family observations", receipt))
        causes = Counter(f["cause"] for r in records for f in r["broadDecisions"]["refutations"])
        return {"occurrences": len(records), "vectors": sum(len(r["calls"]) for r in records),
                "symbolicBodies": len(programs), "symbolicBodyCalls": sum(r["broadDecisions"]["validCount"] for r in programs),
                "parametricProjections": sum(r["parametricProjection"] is not None for r in records),
                "outputShapes": sum(r["outputShape"] is not None for r in records),
                "outputShapeCalls": sum(r["broadDecisions"]["validCount"] for r in records if r["outputShape"] is not None),
                "validDecisions": sum(r["broadDecisions"]["validCount"] for r in records),
                "firstFailures": dict(causes),
                "members": totals["member/00000"], "counts": dict(totals), "observationsSha256": receipt,
                "sqlBodiesSha256": body_hash}
    except (AttributeError, IndexError, KeyError, OSError, StopIteration, TypeError, ValueError) as exc:
        raise AssertionError("malformed SQL family report") from exc


def value_controls():
    """Distinct input values make both slot order and branch choice observable."""
    array = ("x anycompatible, y anycompatible", "anycompatiblearray",
             "SELECT ARRAY[y,x,y]", ["integer", "bigint"], "array:2,1,2")
    yield (*array, "NULL::integer, 7::bigint", [None, "7"], "bigint[]")
    yield (*array, "3::integer, NULL::bigint", ["3", None], "bigint[]")
    yield (*array, "NULL::integer, NULL::bigint", [None, None], "bigint[]")
    branch = ("bool, anyelement, anyelement", "anyelement",
              "SELECT CASE WHEN $1 THEN $2 ELSE $3 END", ["boolean", "text", "text"], "case:1,2,3")
    yield (*branch, "TRUE, NULL::text, 'else'::text", ["t", None, "else"], "text")
    yield (*branch, "FALSE, 'yes'::text, 'else'::text", ["f", "yes", "else"], "text")
    yield (*branch, "NULL::bool, 'yes'::text, 'else'::text", [None, "yes", "else"], "text")

    for default, actual, cells in [
            ("true", "3", ["3", None, "t"]),
            ("true", "3, 4", ["3", "4", "t"]),
            ("true", "3, 4, NULL", ["3", "4", None]),
            ("true", "3, flag => false", ["3", None, "f"]),
            ("false", "3, 4", ["3", "4", "f"])]:
        yield (f"a anyelement, b anyelement = null, flag bool = {default}", "anyelement",
               "SELECT CASE WHEN $3 THEN $1 ELSE $2 END", ["integer", "integer", "boolean"],
               "case:3,1,2", actual, cells, "integer")


def check_values(conn, binary, schema):
    controls = list(value_controls())
    for inputs, result, body, types, token, actual, cells, output in controls:
        source = f"CREATE FUNCTION sqlean_probe({inputs}) RETURNS {result} LANGUAGE SQL AS '{body}';"
        item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=source.encode(),
                                                   timeout=30))["statements"]
        forms = (source, item["canonical"])
        expected = {"sqlstate": "00000", "fields": [["sqlean_probe", output]],
                    "rows": symbolic_rows({"tokens": [token], "discarded": False}, cells)}
        for form in forms:
            implicit = invocation(assurance(binary, form, "contract"))
            family = implicit["polymorphicFamily"]
            program = family["symbolicBody"]
            require(implicit["status"] == "unsupported" and family["parametricProjection"] is None
                    and family["outputShape"] and program and program["tokens"] == [token]
                    and not program["discarded"], ("unexpected symbolic program", form, implicit))
            native = observe(conn, form, f"SELECT * FROM sqlean_probe({actual})")
            require(native == expected, ("symbolic value control", form, actual, native, expected))
        typed = supplied(binary, forms, {"types": types, "expectedRecord": None}, schema)
        require(typed["status"] == "valid", ("value-control binding", source, types, typed))
    return len(controls)


def container_controls():
    """Distinguish NULL, empty values, bound order, escaping, argument order and lower bounds."""
    for index, actual, result in (
            (0, "'[0:1]={3,5}'::integer[]", "3"),
            (1, "'[0:1]={3,5}'::integer[]", "5"),
            (1, "'[2:3]={3,5}'::integer[]", None),
            (2, "ARRAY[1,NULL]", None), (2, "ARRAY[3]", None),
            (1, "NULL::integer[]", None), (1, "ARRAY[]::integer[]", None)):
        yield "anyarray", "anyelement", f"SELECT $1[{index}]", actual, ["index", 1, index], result
    for value, result in (("empty", "{NULL,NULL}"), ("(,4]", "{NULL,5}"), ("[3,)", "{3,NULL}"), ("(2,5]", "{3,6}")):
        yield ("anyrange", "anyarray", "SELECT ARRAY[lower($1), upper($1)]", f"'{value}'::int4range",
               ["array", ["lower", 1], ["upper", 1]], result)
    for actual, result in (("NULL::int4range", None), ("'empty'::int4range", "{}"),
                           ("'(,3]'::int4range", "{(,4)}")):
        yield "anyrange", "anymultirange", "SELECT multirange($1)", actual, ["multirange", 1], result
    for actual, result in (("NULL::int4multirange", None), ("'{}'::int4multirange", "empty"),
                           ("'{[1,4),[10,13)}'::int4multirange", "[1,13)")):
        yield "anymultirange", "anyrange", "SELECT range_merge($1)", actual, ["range_merge", 1], result
    yield ("anymultirange", "anyarray", "SELECT ARRAY[upper($1),lower($1)]", "'{[1,4),[10,13)}'::int4multirange",
           ["array", ["multiUpper", 1], ["multiLower", 1]], "{13,1}")
    for actual, result in (("NULL::integer[], NULL::int", "{NULL}"),
                           ("'[0:1]={7,9}'::integer[], 5", "[0:2]={7,9,5}")):
        yield "anyarray, anyelement", "anyarray", "SELECT $1 || $2", actual, ["append", ["input", 2], 1], result
    yield ("anyarray, anyelement", "anyarray", "SELECT array_prepend($2, $1)", "'[0:1]={7,9}'::integer[], 5",
           ["prepend", ["input", 2], 1], "[0:2]={5,7,9}")
    yield ("anyarray, anyarray", "anyarray", "SELECT $1 || $2", "'[0:1]={4,3}'::integer[], ARRAY[2,1]",
           ["concat", ["input", 1], ["input", 2]], "[0:3]={4,3,2,1}")
    yield ("anyarray, text", "text", "SELECT array_to_string($1,$2)", "ARRAY[1,NULL,3], '-'", ["array_to_string", 1, 2], "1-3")
    for actual, expected in (("NULL::text, NULL::integer", "*NULL"), ("'p'::text, TRUE", "p*'true'"),
                             ("'p'::text, 'ab''cd'::text", "p*'ab''cd'"), (r"'p'::text, 'a\b'::text", r"p*E'a\\b'")):
        yield ("text, anyelement", "text", "SELECT COALESCE($1, '') || '*' || quote_nullable($2)", actual,
               ["quote", 1, "", "*", 2], expected)
    for actual, expected in (("", "Hello, World"), ("NULL::text", None), ("FALSE", "Hello, false")):
        yield ("anyelement = 'World'::text", "text", "SELECT 'Hello, ' || $1::text", actual,
               ["prefixText", "Hello, ", 1], expected)


def check_container_values(conn, binary):
    controls = list(container_controls())
    for inputs, result, body, actual, token, expected in controls:
        source = f"CREATE FUNCTION sqlean_probe({inputs}) RETURNS {result} LANGUAGE SQL AS $$ {body} $$;"
        item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=source.encode(),
                                                   timeout=30))["statements"]
        for form in (source, item["canonical"]):
            implicit = invocation(assurance(binary, form, "contract"))
            family = implicit["polymorphicFamily"]
            program = family["symbolicBody"]
            require(implicit["status"] == "unsupported" and family["outputShape"] and program
                    and program["scope"] == CONTAINER_SCOPE and program["tokens"] == [token]
                    and not program["discarded"], ("unexpected container program", form, implicit))
            if not actual:
                require(program.get("omittedText") == "World", ("changed text default", form, program))
            native = observe(conn, form, f"SELECT * FROM sqlean_probe({actual})")
            require(native["sqlstate"] == "00000" and native["rows"] == [[expected]],
                    ("container control", form, actual, native, expected))
    return len(controls)


def guarded_controls():
    """Use asymmetric arguments where the finite family uses the same scalar twice."""
    lower, upper = ["lower", 1], ["upper", 1]
    for actual, result in (("'[4,11)'::int4range", "15"), ("'(,11)'::int4range", None),
                           ("'empty'::int4range", None), ("NULL::int4range", None)):
        yield ("anyrange", "anyelement", "lower($1)+upper($1)", actual, ["sum", lower, upper], [[result]])
    yield ("anyarray, anyrange", "anyelement", "$1[1]+lower($2)", "'[0:1]={3,7}'::integer[], '[2,11)'::int4range",
           ["sum", ["index", 1, 1], ["lower", 2]], [["9"]])
    yield ("anyelement", "anyarray", "ARRAY[$1+1,$1+2]", "NULL::integer",
           ["offsets", ["input", 1], 1, ["input", 1], 2], [["{NULL,NULL}"]])
    yield ("anyelement", "anyelement", "$1 + 2", "DATE '2020-02-28'", ["offset", ["input", 1], 2], [["2020-03-01"]])
    for expr, actual, token, expected in (
            ("greatest($1,$2)", "5, 9", ["greatest"], "9"),
            ("least($1,$2)", "NULL::int, 9", ["least"], "9"),
            ("$1 is distinct from $2", "NULL::int, NULL::int", ["distinct", False], "f"),
            ("$1 is not distinct from $2", "2, NULL::int", ["distinct", True], "f")):
        boolean = token[0] == "distinct"
        yield ("anyelement, anyelement", "boolean" if boolean else "anyelement", expr, actual,
               [*token, ["input", 1], ["input", 2]], [[expected]])
    for actual, result in (("ARRAY[5,NULL,2]", "2"), ("ARRAY[]::integer[]", None), ("NULL::integer[]", None)):
        yield ("anyarray", "anyelement", "min($1[i]) FROM generate_subscripts($1,1) g(i)",
               actual, ["min", 1], [[result]])
    yield ("anyarray", "SETOF anyelement", "$1[i] FROM generate_subscripts($1,1) g(i)",
           "'[-1:1]={4,NULL,8}'::integer[]", ["scan", 1], [["4"], [None], ["8"]])
    yield ("anyarray", "SETOF anyelement",
           "$1[i][j] FROM generate_subscripts($1,1) a(i), generate_subscripts($1,2) b(j)",
           "ARRAY[[5,2],[1,5]]", ["matrix", 1], [["5"], ["2"], ["1"], ["5"]])


def check_guarded_values(conn, binary):
    controls = list(guarded_controls())
    for inputs, result, expr, actual, token, expected in controls:
        source = f"CREATE FUNCTION sqlean_probe({inputs}) RETURNS {result} LANGUAGE SQL AS $$ SELECT {expr} $$;"
        item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=source.encode(),
                                                   timeout=30))["statements"]
        for form in (source, item["canonical"]):
            implicit = invocation(assurance(binary, form, "contract"))
            family = implicit["polymorphicFamily"]
            program = family["symbolicBody"]
            require(implicit["status"] == "unsupported" and family["outputShape"] and program
                    and program["scope"] == GUARDED_VALUE_SCOPE and program["tokens"] == [token]
                    and not program["discarded"], ("unexpected guarded program", form, implicit))
            native = observe(conn, form, f"SELECT * FROM sqlean_probe({actual})")
            require(native["sqlstate"] == "00000" and sorted(native["rows"], key=encoded) == sorted(expected, key=encoded),
                    ("guarded control", form, actual, native, expected))
    return len(controls)


def check_coalesce_bindings(conn, binary, form, contract):
    """The seven equal-type calls are decidable without a direct projection proof."""
    calls = [dict(types=[t, t], expectedRecord=None) for t in ELEMENTS]
    analysis = dict(broadVectors=calls, broadDecisions=dict(
        count=len(calls), validCount=len(calls), accepted=calls, refutations=[]))
    item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=form.encode(),
                                               timeout=30))["statements"]
    for reply, status, evidence in (
            (item["static"]["bodyAssurance"], "valid", "declarative-derivation"),
            (contract, "valid", "declarative-derivation"),
            (assurance(binary, form, "checked"), "checked", "checker-acceptance")):
        family = reply["polymorphicFamily"]
        require(reply["stage"] == "sql-body" and reply["status"] == status and reply["evidence"] == evidence
                and reply["controlBody"] == dict(rule="stock-bindings", analysis=analysis)
                and reply["priorDiagnostic"]["code"] == "routine_polymorphic_invocation"
                and "familyContext" not in reply and family["domain"] == "broad" and family["scope"] == SCOPE
                and all(family[k] == v for k, v in analysis.items())
                and all(family[k] is None for k in ("parametricProjection", "outputShape", "symbolicBody")),
                ("unexpected COALESCE bindings", form, reply))
    for t in ELEMENTS:
        native = observe(conn, form, f"SELECT * FROM sqlean_probe(NULL::{t}, {literal(t)})")
        expected = "t" if t == "boolean" else VALUES[t].strip("'")
        require(native == dict(sqlstate="00000", fields=[["sqlean_probe", t]], rows=[[expected]]),
                ("COALESCE binding", form, t, native))


def check_controls(conn, binary, schema):
    """Exercise substitutions outside the product and ensure unproved cases stay open."""
    def success(type_name, value):
        return "valid", None, {"sqlstate": "00000", "fields": [["sqlean_probe", type_name]], "rows": [[value]]}

    def rejected(state):
        return "invalid", "postgresql." + state, {"sqlstate": state}

    # Keep these authored controls separate from the 90-source report.
    # In particular, TIME + TIME is ambiguous rather than a missing signature.
    controls = [
        ("x anyelement", "anyelement", "SELECT x", ["uuid"], "NULL::uuid", success("uuid", None)),
        ("x anyelement", "anyelement", "SELECT x", ["uuid"],
         "'12345678-1234-1234-1234-123456789abc'::uuid", success("uuid", "12345678-1234-1234-1234-123456789abc")),
        ("a anycompatible, b anycompatible", "anycompatible", "SELECT a", ["integer", "bigint"],
         "9::integer, 10000000000::bigint", success("bigint", "9")),
        ("a anyelement, b anyelement", "anyelement", "SELECT a", ["integer", "bigint"],
         "9::integer, 10000000000::bigint", rejected("42883")),
        ("anyelement, anyelement", "anyelement", "SELECT coalesce($1,$2)", ["jsonb", "jsonb"],
         "NULL::jsonb, '42'::jsonb", success("jsonb", "42")),
        ("anyelement, anyarray", "anyelement",
         "SELECT greatest($1,min($2[i])) FROM generate_subscripts($2,1) g(i)", ["text", "text[]"],
         "'b'::text, ARRAY['a','z']::text[]", success("text", "b")),
        ("anyelement, anyarray", "anyelement",
         "SELECT greatest($1,min($2[i])) FROM generate_subscripts($2,1) g(i)", ["date", "date[]"],
         "DATE '2020-01-01', ARRAY[DATE '2021-01-01']", success("date", "2021-01-01")),
        ("anyarray", "anyelement", "SELECT min($1[i]) FROM generate_subscripts($1,1) g(i)", ["uuid[]"],
         "ARRAY['12345678-1234-1234-1234-123456789abc'::uuid]", rejected("42883")),
        ("anyelement", "anyelement", "SELECT $1 + $1", ["interval"], "INTERVAL '2 days'", success("interval", "4 days")),
        ("anyelement", "anyelement", "SELECT $1 + $1", ["time"], "TIME '01:00'", rejected("42725")),
        ("anyelement", "anyarray", "SELECT $1", ["boolean"], "TRUE", rejected("42P13")),
    ]
    for inputs, result, body, types, actual, (status, code, expected) in controls:
        source = f"CREATE FUNCTION sqlean_probe({inputs}) RETURNS {result} LANGUAGE SQL AS '{body}';"
        item, = json.loads(subprocess.check_output([binary, "--postgres-typed"], input=source.encode(),
                                                   timeout=30))["statements"]
        forms = (source, item["canonical"])
        for form in forms:
            implicit = invocation(assurance(binary, form, "contract"))
            if body == "SELECT coalesce($1,$2)":
                check_coalesce_bindings(conn, binary, form, implicit)
                continue
            rule = implicit.get("polymorphicFamily", {}).get("parametricProjection")
            shape = implicit.get("polymorphicFamily", {}).get("outputShape")
            program = implicit.get("polymorphicFamily", {}).get("symbolicBody")
            token = {"SELECT x": "input:1", "SELECT a": "input:1", "SELECT $1 + $1": ["sum", ["input", 1], ["input", 1]],
                     "SELECT min($1[i]) FROM generate_subscripts($1,1) g(i)": ["min", 1],
                     "SELECT greatest($1,min($2[i])) FROM generate_subscripts($2,1) g(i)":
                     ["greatestMin", ["input", 1], 2]}.get(body)
            require((program is not None) == (token is not None), ("unexpected symbolic body", form, implicit))
            if program:
                require(program["tokens"] == [token] and not program["discarded"], program)
                if isinstance(token, list):
                    require(program["scope"] == GUARDED_VALUE_SCOPE, ("missing operation guard", form))
            operator = {"SELECT $1 + $1": "homogeneousAddition",
                        "SELECT min($1[i]) FROM generate_subscripts($1,1) g(i)": "orderedMinimum",
                        "SELECT greatest($1,min($2[i])) FROM generate_subscripts($2,1) g(i)": "orderedMinimum"}.get(body)
            if operator:
                require(shape and shape["operation"] == operator and shape["compatible"] is False, (form, shape))
            require((shape is not None) == (operator is not None or body in ("SELECT x", "SELECT a")),
                    ("output shape requires an exact bound type", form, implicit))
            require(implicit["status"] == "unsupported" and (rule is not None) == (body in ("SELECT x", "SELECT a")),
                    ("slot theorem requires an exact direct projection", form, implicit))
        typed = supplied(binary, forms, {"types": types, "expectedRecord": None}, schema)
        require((typed["status"], typed["code"]) == (status, code), (source, types, typed))
        native, printed = [observe(conn, form, f"SELECT * FROM sqlean_probe({actual})") for form in forms]
        require(native == printed and all(native[k] == v for k, v in expected.items()),
                ("control observations", source, types, expected, native, printed))
    return len(controls) + check_values(conn, binary, schema) + check_container_values(conn, binary) + check_guarded_values(conn, binary)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--reports", type=Path, default=Path(".lake"))
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    path = args.reports / "sql-source-bodies.json"
    inputs = (args.binary, args.local_bin / "postgres", path)
    hashes = [digest(p.read_bytes()) for p in inputs]
    source = json.loads(path.read_text())
    require(source["binarySha256"] == hashes[0] and source["definitionReplay"]["postgresSha256"] == hashes[1]
            and source["postgresCommit"] == COMMIT, "mixed SQL family replay inputs")
    selected, _ = reviewed(source, current=True)
    records = []
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        controls = check_controls(conn, args.binary, Path(tmp) / "boundary.json")
        with ThreadPoolExecutor(max_workers=3) as pool:
            for row in selected:
                sql = definition(row)
                parsed = subprocess.run([args.binary, "--postgres-typed"], input=sql, text=True,
                                        capture_output=True, timeout=30, check=True)
                item, = json.loads(parsed.stdout)["statements"]
                rendered = item["canonical"]
                require(digest(rendered.encode()) == row["canonicalSha256"], "changed rendering")
                family = invocation(item["static"]["bodyAssurance"])["polymorphicFamily"]
                require(row["initialPolymorphicFamily"] == {"source": family, "canonical": family}, row["line"])
                schema = Path(tmp) / "schema.json"
                deferred(args.binary, (sql, rendered), family, schema)
                records.append(occurrence(conn, args.binary, row, (sql, rendered), family, schema, pool))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "SQL family replay inputs changed")
    totals, receipt = counts(records), digest(encoded(records))
    report = {"parserSha256": hashes[0], "postgresSha256": hashes[1], "sqlBodiesSha256": hashes[2],
              "postgresCommit": COMMIT, "serverVersion": 160015, "counts": totals,
              "observationsSha256": receipt, "occurrences": records}
    validate(source, report, hashes[2])
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {controls} separate SQL binding, projection and first-failure controls")
    print(f"PostgreSQL 16.15 paired SQL families {dict(totals)}, SHA256 {receipt}")


if __name__ == "__main__":
    main()
