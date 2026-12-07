"""Classify differences from PostgreSQL 16's native raw node serializer."""
from collections import Counter
from dataclasses import dataclass
import re
import subprocess

from check_postgresql_cli import sql_literal

# outToken backslash-escapes whitespace and node delimiters. A quoted node
# string is a single pg_strtok token and can itself include escaped whitespace.
TOKENS = re.compile(r'[(){}]|(?:\\[\s\S]|[^\\\s(){}])+')
LOCATION = {"location","stmt_location","stmt_len"}


@dataclass
class Node:
    tag: str
    positional: list
    fields: dict


def read_tree(text):
    tokens = iter(TOKENS.findall(text))

    def read(tok):
        if tok not in {"(", "{"}:
            assert tok not in {")","}"},tok
            return tok
        if tok == "(":
            items = []
            for tok in tokens:
                if tok == ")":
                    return items
                items.append(read(tok))
            raise ValueError("unterminated native list")
        tag = next(tokens)
        fields, prefix = {}, []
        for token in tokens:
            if token == "}":
                return Node(tag,prefix,fields)
            if token.startswith(":"):
                key = token[1:]
                value = read(next(tokens))
                if key not in LOCATION:
                    fields[key] = value
            else:
                # A_EXPR and A_CONST in particular emit positional discriminants.
                prefix.append(read(token))
        raise ValueError("unterminated native node")

    result = read(next(tokens))
    assert next(tokens,None) is None
    return result


def cross_members(node):
    if (isinstance(node,Node) and node.tag == "JOINEXPR" and node.fields.get("jointype") == "0"
            and node.fields.get("quals") == "<>" and node.fields.get("usingClause") == "<>"
            and node.fields.get("alias") == "<>" and node.fields.get("isNatural") == "false"):
        return cross_members(node.fields["larg"]) + cross_members(node.fields["rarg"])
    return [node]


def field_differences(lhs,rhs):
    """Return observable edit categories and the precise changed backend fields.

    Native equal() determines equivalence. Categories describe only tree edits
    and may coexist in a statement; they do not assert execution equivalence.
    """
    categories, fields = set(),set()

    def note(category,field):
        categories.add(category)
        fields.add(field)

    def visit(left,right,path,field):
        if left == right:
            return
        if isinstance(left,Node) and isinstance(right,Node):
            if left.tag != right.tag:
                changed = f"{field}: {left.tag} -> {right.tag}"
                if left.tag == "A_EXPR" and right.tag == "BOOLEXPR" and right.fields.get("boolop") == "not":
                    note("negated predicate representation",changed)
                else:
                    note("expression or statement constructor",changed)
                return
            if left.positional != right.positional:
                note("node variant or value",left.tag + ".discriminant")
            for name in left.fields.keys() | right.fields.keys():
                current = left.tag + "." + name
                a,b = left.fields.get(name),right.fields.get(name)
                if a == b:
                    continue
                if current == "SORTBY.sortby_dir" and (a,b) == ("0","1"):
                    note("explicit ascending order",current)
                elif name in {"fromClause","relations"} and isinstance(a,list) and isinstance(b,list):
                    l = [member for f in a for member in cross_members(f)]
                    r = [member for f in b for member in cross_members(f)]
                    if len(a) != len(b) and len(l) == len(r):
                        note("comma list and CROSS JOIN representation",current)
                        visit(l,r,path,current)
                    else:
                        visit(a,b,path,current)
                elif current == "TYPENAME.names" and isinstance(a,list) and isinstance(b,list) and a and b and a[-1] == b[-1] and len(a) != len(b):
                    note("type name qualification",current)
                elif current == "DEFELEM.arg" and left.fields.get("defname") == "as" and path[-1] in {"CREATEFUNCTIONSTMT","DOSTMT"}:
                    note("embedded routine body text",current)
                elif current == "DEFELEM.arg" and path[-1] == "EXPLAINSTMT":
                    note("EXPLAIN option argument",current + "." + str(left.fields.get("defname")))
                elif current == "DEFELEM.defaction":
                    note("option edit action",current)
                elif current == "FUNCTIONPARAMETER.mode":
                    note("routine parameter mode",current)
                elif current == "ROWEXPR.row_format":
                    note("explicit ROW constructor",current)
                else:
                    visit(a,b,path+(left.tag,),current)
            return
        if isinstance(left,list) and isinstance(right,list):
            if left and right and all(isinstance(n,Node) and n.tag == "DEFELEM" for n in left+right):
                original = {n.fields["defname"]:n for n in left}
                emitted = {n.fields["defname"]:n for n in right}
                if len(original) == len(left) and len(emitted) == len(right):
                    if set(original) != set(emitted):
                        note("declaration option presence",field)
                    elif list(original) != list(emitted):
                        note("declaration option order",field)
                    for name in original.keys() & emitted.keys():
                        visit(original[name],emitted[name],path,field)
                    return
            if len(left) != len(right):
                note("list length",field)
            else:
                for a,b in zip(left,right,strict=True):
                    visit(a,b,path,field)
            return
        note("field value",field)

    visit(lhs,rhs,(lhs.tag,),lhs.tag)
    if not categories:
        note("serialized native fields equal despite equal() difference","equal()")
    return sorted(categories),sorted(fields)


def classify_pairs(pg,library,pairs):
    sql = ("CREATE FUNCTION pg_temp.node(text) RETURNS text AS " + sql_literal(str(library)) +
           ", 'sqlean_raw_statement_tree' LANGUAGE C STRICT;")
    classes = {}
    for start in range(0,len(pairs),128):
        batch = pairs[start:start+128]
        values = [f"({i},'{q.encode().hex()}','{c.encode().hex()}')" for i,(q,c) in enumerate(batch)]
        query = (sql + "\nSELECT i,encode(convert_to(pg_temp.node(convert_from(decode(q,'hex'),'UTF8')),'UTF8'),'hex'),"
                 "encode(convert_to(pg_temp.node(convert_from(decode(c,'hex'),'UTF8')),'UTF8'),'hex') "
                 "FROM (VALUES " + ",".join(values) + ") AS inputs(i,q,c) ORDER BY i;")
        out = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=query,text=True,
                             capture_output=True,check=True).stdout.splitlines()
        for i,((source,_),line) in enumerate(zip(batch,out,strict=True)):
            n,left,right = line.split("|")
            assert i == int(n)
            a,b = (read_tree(bytes.fromhex(v).decode()) for v in (left,right))
            categories,fields = field_differences(a,b)
            classes[source] = {"categories":categories,"fields":fields}
    return classes


def summarize(classes):
    return {key:dict(Counter(v for group in classes.values() for v in group[key]).most_common())
            for key in ("categories","fields")}
