#!/usr/bin/env python3
"""PostgreSQL 16.15 range and multirange input through Parse and Describe."""
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_initial_extension_opclass_cli import arguments
from literal_input_pairs import replay

PRIOR = "92f36fa02b991f092fbcf2c6f5fb1bf575e1cab3d378ea68ff0c33aa9c900da9"
KINDS = {"int4": (3904, 4451), "int8": (3926, 4536), "num": (3906, 4532),
         "date": (3912, 4535), "ts": (3908, 4533), "tstz": (3910, 4534)}


def endpoints(kind):
    if kind in ("int4", "int8"):
        limit = 2 ** (31 if kind == "int4" else 63)
        return ["", " ", '""', "0", "-2", "+32", "0b100", "0o40", "0x_20", "1_000", "x",
                "2147483648x", '"1"2', r"1\2", "1__0", "1_",
                *(str(limit + d) for d in (-2, -1, 0)), *(str(-limit + d) for d in (-1, 0, 1))]
    if kind == "num":
        return ["", " ", "0", "-0", "0.00001", "-0.000001", "1.200", "1.201", "12E-1", "1e131071",
                "1e131072", "1e-16384", "NaN", "-Infinity", "Infinity", ".03", "4.", "-3.E+4", "x"]
    common = ["", "infinity", "-infinity", '""']
    if kind == "date":
        return common + ["1999-12-31", "2000-02-29", "1900-02-29", "2024-02-30", "2024-02-29",
                         "2024-03-01", "5874897-12-31", "5874898-01-01", "0000-12-31"]
    values = ["2024-02-29 12:13:14", "2024-02-29T23:59:59.999999", "2024-03-01 00:00:00.000001",
              "2024-02-29 24:00:00", "2024-02-29 23:59:60", "2024-02-29 23:60:00",
              "2024-02-29 23:59:59.9999999", "2023-02-29 00:00:00", "294276-12-31 24:00:00"]
    if kind == "tstz":
        return common + [v + "Z" for v in values] + [
            "2024-03-01T00:00:00+05:45", "2024-02-29 20:00:00 -04", "2024-02-29 23:59:59+00"]
    return common + values + ["2024-02-29", "2024-03-01", "2024-02-29 00:00"]


def ranges(kind):
    yield from ("", "   ", "empty", " EMPTY ", "eMpTy", "empty!", "[)", "[]", "0", "(,,)",
                "[,) ", "[,]", " [,),", "[,))", "[,]x", "[,\"", "(\n,", "[1,2,3]", " x,1)")
    bounds = endpoints(kind)
    for i, (lo, hi) in enumerate(product(bounds, repeat=2)):
        left, right = ("[)", "[]", "(]", "()")[i % 4]
        yield f"{left}{lo},{hi}{right}"
    for value in bounds:
        for l, r in product("[(", ")]"):
            yield f"{l}{value},{value}{r}"
    if kind in ("int4", "int8"):
        limit = 2 ** (31 if kind == "int4" else 63)
        for lo in (-limit, limit-1, limit):
            for hi in ("", limit-1, -limit):
                for l, r in product("[(", ")]"):
                    yield f"{l}{lo},{hi}{r}"
        yield from [r'["1""2",3]', r'[1\,2,3]', r'[1,2\ ]', r'[1,"2\ "]',
                    r'["1,2",3]', r'["1]2",3]', r'[\1,3)', r'[1,"2]', r'["1"0, 2_0]']


def multis(kind):
    yield from ("", "{}", " {  } ", "{,}", "{empty,}", "{empty,,empty}", "{empty}",
                "{ ,empty}", "{EMPTY, empty, EmPtY}", "{[,)}", "{[,) , }", "{[,) [,) }", "{}x")
    for n, span in enumerate(dict.fromkeys(ranges(kind))):
        yield "{" + ("empty, " if n % 2 else "") + span + (", (,)}" if n % 3 else "}")
    if kind in ("int4", "int8"):
        for span in ("[3,1]", "[1,9]", "[0,9223372036854775807]", "[x,4]"):
            for rest in ("", "}", ",}", "garbage", ",[1,0]}", ", [2,3]}x"):
                yield "{[0,2), " + span + rest


def cases():
    for kind, (one, many) in KINDS.items():
        for suffix, oid, values in (("range", one, ranges), ("multirange", many, multis)):
            name = kind + suffix
            for i, raw in enumerate(dict.fromkeys(values(kind))):
                literal = "'" + raw.replace("'", "''") + "'"
                prefix = "pg_catalog." if i % 2 else ""
                yield name, oid, f"SELECT {literal}::{prefix}{name} AS v"
    for name, limit in (("int4range", 2**31), ("int8range", 2**63)):
        for op, span in product(("@>", "&&", "=", "<@"),
                                (f"[-{limit},{limit-1}]", "[2,1)", "[1,2)", "empty", "[x,2)", "bad")):
            yield "bool", 16, f"SELECT {name}(1,5) {op} '{span}' AS v"


# Ordered casts and operator calls on the preceding executable. Only
# these indices had a decision. BEFORE also guards their full evidence.
SOURCES = "5c5c474239d8d9b4c9b8102667aaad94a1473bd6aec74fdfcd86c31a7b9db0b1"
NATIVE = "a883f60a39d31ea15bfa96732282a8f84145735d09c4ff8d8f09699dc92d7230"
BEFORE = "29ab64ee6eedee8496db38bebd5465ab13d86258bbf15988e615a8fff5a5c84c"
DECIDED = {
    0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 15, 16, 18, 19, 22, 23, 24, 85, 88, 89, 90, 107, 110, 111, 112,
    129, 132, 133, 134, 503, 504, 511, 512, 513, 514, 515, 516, 517, 518, 519, 599, 600, 604, 606, 607,
    612, 613, 614, 620, 621, 629, 632, 633, 634, 695, 698, 700, 717, 720, 721, 722, 739, 744, 1113, 1114,
    1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1215, 1232, 1233, 1234, 1235, 1236, 1237, 1240,
    1242, 1243, 1244, 1246, 1247, 1248, 1250, 1251, 1254, 1255, 1256, 1317, 1320, 1321, 1322, 1339, 1342,
    1343, 1344, 1361, 1364, 1365, 1366, 1735, 1736, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751,
    1831, 1832, 1836, 1838, 1839, 1844, 1845, 1846, 1852, 1853, 1861, 1864, 1865, 1866, 1927, 1930, 1932,
    1949, 1952, 1953, 1954, 1971, 1976, 2345, 2346, 2353, 2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361,
    2447, 2464, 2465, 2466, 2467, 2468, 2469, 2472, 2474, 2475, 2476, 2478, 2479, 2480, 2482, 2483, 2485,
    2486, 2521, 2523, 2524, 2540, 2542, 2543, 2844, 2845, 2849, 2850, 2851, 2852, 2853, 2854, 2901, 2902,
    2906, 2908, 2909, 2914, 2915, 2916, 2922, 2923, 2931, 2933, 2934, 2969, 2971, 2972, 2988, 2990, 2991,
    3292, 3293, 3297, 3298, 3299, 3300, 3301, 3302, 3348, 3349, 3350, 3351, 3352, 3353, 3356, 3360, 3362,
    3363, 3364, 3366, 3575, 3576, 3580, 3582, 3589, 3812, 3813, 3814, 3815, 3816, 3817, 3820, 3824, 3826,
    3827, 3828, 3830, 4135, 4136, 4140, 4142, 4149, 4468, 4469, 4470, 4471, 4472, 4473, 4476, 4480, 4482,
    4483, 4484, 4486, 4725, 4784, 4785, 4786, 4791, 4792, 4796, 4798, 4805, 5120, 5125, 5126, 5127, 5129,
    5131, 5132, 5133, 5135, 5137, 5138, 5139, 5141, 5143, 5144, 5145, 5147, 5149, 5150, 5151, 5153, 5155,
    5156, 5157, 5159, 5161, 5162, 5163, 5165, 5167, 5168, 5169, 5171,
}


def earlier(i, query, report):
    if i in DECIDED:
        return report
    if i in (5136, 5140, 5160, 5164):
        code = "unknown_string_context"
        message = "Contextual type resolution of an uncast string literal is outside this profile"
    else:
        code = "literal_input"
        message = ("This spelling requires additional PostgreSQL type input rules" if "::" in query
                   else "The selected contextual type requires additional input rules")
    return dict(assurance="declarative", evidence="none", profile="sqlean-basic-select-v0.37",
                status="unsupported", diagnostic=dict(code=code, message=message))


def run(args, path):
    return replay(args, path, driver=__file__, prior=PRIOR, items=list(cases()),
                  expected=(SOURCES, NATIVE, BEFORE), earlier=earlier,
                  transitions={"unchanged": 298, "unsupported/valid": 1544, "unsupported/invalid": 3330},
                  group=lambda name, sql: sql.split(") ")[1].split()[0] if name == "bool" else "cast")


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        report = run(opts, Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "range and multirange queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
