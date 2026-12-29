#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 operator and aggregate declarations on a stock cluster.

All SQL spellings and expected outcomes are pinned before the first command.
The local cluster is isolated, and each change rolls back. Multi-command
fixture definitions are checked independently of any preceding role setup.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
import check_family_transitions_cli as families
from check_initial_callable_cli import stock as callable_inventory
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_initial_operators_cli import inventory as integer_inventory
import check_operator_transitions_cli as operators
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

FAMILY = "sqlean-pg16-initial-operator-ddl-v0.1"
CALLABLE = "sqlean-pg16-aggregate-operator-creation-v0.1"
OBJECT = "sqlean-pg16-initial-objects-v0.1"
SPEC = ROOT / "SQLean/InitialCatalog"
COMPACT_PRIOR = "88ff250cbbbc08ac8603870ed2b896a7f274948e8308b591881a759aa50bd824"
COMPACT_TREES = "d892a102e488051f7ef9f44656dddd3bdc5b2d84d549480a47b9aa3041005b2f"
CLASS_CASES = {11, 17, 22, 23, 25, 26, 27, 28, 30, 32, 34, 36, 59, 60, 61, 62, 63, 85}
OBJECT_CASES = {12, 13, 39, 40, 41, 43, 44, 47, 48, 49, 50, 73, 74, 75, 77, 78, 79, 80, 86, 87, 88}

CASES = [
    ('CREATE OPERATOR app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,COMMUTATOR=OPERATOR(app.~#~),NEGATOR=OPERATOR(app.!#));', '3F000'),
    ('CREATE OPERATOR %~% (RIGHTARG=int,FUNCTION=int4um)', '00000'),
    ('CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,COMMUTATOR=OPERATOR(app.~#~),HASHES,MERGES)', '3F000'),
    ('CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,NEGATOR=OPERATOR(app.!#))', '3F000'),
    ('CREATE OPERATOR app.!# (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne,NEGATOR=OPERATOR(app.~#~))', '3F000'),
    ('CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,RESTRICT=eqsel,JOIN=eqjoinsel)', '00000'),
    ('CREATE OPERATOR ~#~ (RIGHTARG=int,FUNCTION=int4um,MERGES)', '42P13'),
    ('CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,NEGATOR=OPERATOR(app.~#~))', '3F000'),
    ('CREATE AGGREGATE cmp(int) (sfunc=sum, stype=int)', '42883'),
    ('CREATE OPERATOR pg_catalog.## (RIGHTARG=int8, FUNCTION=factorial)', '00000'),
    ('CREATE OPERATOR ### (LEFTARG=int4, RIGHTARG=int4, PROCEDURE=int4eq, NEGATOR = <>)', '00000'),
    ('CREATE OPERATOR CLASS c FOR TYPE SETOF integer USING btree AS STORAGE integer', '00000'),
    ('DROP OPERATOR IF EXISTS +(float8, float8)', '2BP01'),
    ('DROP AGGREGATE IF EXISTS absent(*),count(*)', '2BP01'),
    ('DROP OPERATOR FAMILY IF EXISTS integer_ops USING btree', '2BP01'),
    ('DROP OPERATOR CLASS pg_catalog.int4_ops USING btree', '2BP01'),
    ('CREATE OPERATOR FAMILY pg_temp.f USING hash', '00000'),
    ('CREATE OPERATOR CLASS c FOR TYPE int USING btree AS FUNCTION 1 btint4cmp(int,int)', '00000'),
    ('CREATE OPERATOR CLASS c FOR TYPE int USING btree FAMILY integer_ops AS STORAGE int', '00000'),
    ('ALTER OPERATOR FAMILY integer_ops USING btree ADD OPERATOR 3 = (int,int)', '42710'),
    ('CREATE OPERATOR CLASS c FOR TYPE int USING btree AS OPERATOR 1 != (int,int)', '00000'),
    ('ALTER OPERATOR FAMILY integer_ops USING hash ADD OPERATOR 1 != (int,int)', '42710'),
    ('CREATE OPERATOR CLASS incomplete FOR TYPE int USING hash AS OPERATOR 1 =', '00000'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE SETOF integer USING btree AS STORAGE int', '00000'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE SETOF int ARRAY[7] USING hash AS STORAGE int[]', '00000'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 btint4cmp', '00000'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 btint4cmp, OPERATOR 1 public.<^', '42883'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 public.<^,OPERATOR 2 public.<^', '42883'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 btint4cmp,FUNCTION 1 btint4cmp', '42P17'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 + (NONE, int)', '42P17'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 + (int, NONE)', '42601'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS STORAGE int, STORAGE int', '42P17'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING gist AS STORAGE text', '00000'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 hashint4', '42P17'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 4 (int,text) btequalimage(oid)', '42P17'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 +', '42P17'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING gist AS OPERATOR 1 < FOR ORDER BY integer_ops', '00000'),
    ('CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 < FOR ORDER BY absent', '42704'),
    ('ALTER OPERATOR FAMILY integer_ops USING btree DROP OPERATOR 1 (int,int)', '2BP01'),
    ('DROP OPERATOR a.b.~ (NONE,integer)', '0A000'),
    ('DROP OPERATOR a.b.c.~ (NONE,integer)', '42601'),
    ('ALTER OPERATOR a.b.~ (NONE,integer) SET (JOIN = NONE)', '0A000'),
    ('DROP OPERATOR IF EXISTS app.=== (integer,integer), app.%~% (NONE,integer)', '00000'),
    ('DROP OPERATOR app.!== (integer,integer), app.%++% (integer,integer) RESTRICT', '42883'),
    ('DROP OPERATOR app.!== (SETOF int,int), app.%++% (int,SETOF int)', '42883'),
    ('CREATE OPERATOR app.=== (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,COMMUTATOR=OPERATOR(app.===),NEGATOR=OPERATOR(app.!==))', '3F000'),
    ('CREATE OPERATOR app.!== (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne,COMMUTATOR=OPERATOR(app.!==),NEGATOR=OPERATOR(app.===))', '3F000'),
    ('DROP OPERATOR + (int,int), - (int,int)', '2BP01'),
    ('DROP AGGREGATE app.total(ORDER BY IN item int)', '3F000'),
    ('DROP AGGREGATE app.vari(VARIADIC direct int[] ORDER BY VARIADIC vals int[])', '3F000'),
    ('DROP OPERATOR ~ (NONE, SETOF int), ~ (SETOF int ARRAY[1], int)', '42883'),
    ('CREATE OPERATOR %#+ (RIGHTARG=integer,FUNCTION=pg_catalog.int4um)', '00000'),
    ('CREATE OPERATOR pg_catalog.%## (RIGHTARG=int, FUNCTION=int4um)', '00000'),
    ('CREATE OPERATOR %## (LEFTARG=int,RIGHTARG=int,FUNCTION=int4lt,NEGATOR = >=)', '00000'),
    ('CREATE OPERATOR %## (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne,RESTRICT=eqsel,JOIN=eqjoinsel)', '00000'),
    ('CREATE OPERATOR %## (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne,NEGATOR=OPERATOR(unknown_schema.===))', '3F000'),
    ('CREATE OPERATOR %## (RIGHTARG=int,FUNCTION=int4um,HASHES)', '42P13'),
    ('CREATE AGGREGATE my_sum(int,int) (stype=int, sfunc=pg_catalog.sum)', '42883'),
    ('CREATE OPERATOR FAMILY pg_temp.transient USING btree', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING btree AS OPERATOR 1 <, FUNCTION 1 btint4cmp', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING btree AS OPERATOR 1 <, OPERATOR 2 <', '23505'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING btree AS OPERATOR 2 <, OPERATOR 2 =', '42P17'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING btree AS FUNCTION 4 btequalimage(oid)', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING btree AS OPERATOR 1 < FOR ORDER BY integer_ops', '42P17'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING hash AS OPERATOR 1 =, FUNCTION 1 hashint4(int)', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING gist AS OPERATOR 2 + FOR ORDER BY integer_ops', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE SETOF integer ARRAY[3] USING btree AS STORAGE integer[]', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING btree AS OPERATOR 1 public.===, FUNCTION 1 hashint4', '42883'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING hash FAMILY pg_catalog.integer_ops AS STORAGE int', '00000'),
    ('DROP OPERATOR CLASS IF EXISTS int4_ops USING hash CASCADE', '2BP01'),
    ('DROP OPERATOR FAMILY pg_catalog.integer_ops USING hash', '2BP01'),
    ('ALTER OPERATOR FAMILY pg_catalog.integer_ops USING btree DROP OPERATOR 5 (int,int)', '2BP01'),
    ('ALTER OPERATOR FAMILY integer_ops USING btree ADD OPERATOR 4 < (int,int)', '42710'),
    ('DROP OPERATOR +(float8,float8), public.###(int,int)', '42883'),
    ('DROP OPERATOR IF EXISTS +(float8,float8), public.###(int,int)', '2BP01'),
    ('DROP OPERATOR ~(NONE,int), ~(int[],int)', '42883'),
    ('DROP OPERATOR IF EXISTS +(int[],int), absent.%##(NONE,int)', '00000'),
    ('DROP AGGREGATE count(*), absent_name(int)', '42883'),
    ('DROP AGGREGATE IF EXISTS pg_catalog.count(*), public.absent_name(int)', '2BP01'),
    ('DROP AGGREGATE noschema.notcreated(ORDER BY IN v int)', '3F000'),
    ('DROP OPERATOR otherdb.noschema.~ (NONE,int4)', '0A000'),
]
GUARDS = [
    'CREATE AGGREGATE cmp(*) (sfunc=sum, stype=int)',
    'CREATE OPERATOR pg_catalog.+ (RIGHTARG=int8, FUNCTION=factorial)',
    'CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, PROCEDURE=int8eq, NEGATOR = <>)',
]
ADDITIONAL = [
    ('CREATE OPERATOR CLASS c FOR TYPE int USING btree AS FUNCTION 1 btint8cmp(bigint,bigint)', '00000'),
    ('CREATE OPERATOR FAMILY pg_temp.f USING brin', '00000'),
    ('ALTER OPERATOR FAMILY integer_ops USING hash DROP FUNCTION 1 (int)', '2BP01'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE date USING gist AS OPERATOR 1 <', '00000'),
    ('CREATE OPERATOR CLASS keyset FOR TYPE int USING gin AS STORAGE text', '00000'),
    ('DROP OPERATOR IF EXISTS - (float8,float8), public.%##(NONE,int)', '2BP01'),
    ('DROP OPERATOR pg_catalog.+(float4,float4)', '2BP01'),
    ('DROP AGGREGATE count(anyelement), absent_name(int)', '42883'),
]
ADDITIONAL_REVIEWED = "603fa9b7229b5ae8a97f002140a579325e780326495711ce4047d536cd548765"
ADDITIONAL_NATIVE = "70631bbe8ba64218d98c901c226a0ec850102da37b45ee36e2dd4acb5528759e"
REVIEWED = "8352eeb8b223450af43c289a065060bc93972a7acb0388d26383ca43a08b9900"
NATIVE = "18743e869aaef671f5c501cf4633baf70d75f25ceafff1c9c4741cda811b63a6"


def stock(conn):
    types = conn.execute("""
        SELECT oid::int,typname,typtype,typarray::int,
               typsubscript='array_subscript_handler'::regproc AND typelem<>0,typlen,typbyval,typalign
        FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typisdefined
          AND typname IN ('bool','int4','text','oid','_int4') ORDER BY oid
    """).fetchall()
    functions = conn.execute("""
        SELECT oid::int,proname,proargtypes::oid[],prorettype::int,provolatile,
               prokind,proretset,provariadic::int,pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
          AND proname IN ('btint4cmp','btequalimage','hashint4') ORDER BY oid
    """).fetchall()
    operators = conn.execute("""
        SELECT oid::int,oprname::text,oprleft::int,oprright::int,oprresult::int
        FROM pg_operator WHERE oprnamespace='pg_catalog'::regnamespace
          AND oprleft IN (0,23) AND oprright=23 ORDER BY oid
    """).fetchall()
    # Extend the verified integer projection with the actual additional keys.
    types.extend(conn.execute("""
        SELECT oid::int,typname,typtype,typarray::int,
               typsubscript='array_subscript_handler'::regproc AND typelem<>0,typlen,typbyval,typalign
        FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typisdefined
          AND typname IN ('date','int8') ORDER BY oid
    """).fetchall())
    functions.extend(conn.execute("""
        SELECT oid::int,proname,proargtypes::oid[],prorettype::int,provolatile,
               prokind,proretset,provariadic::int,pronargdefaults
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname='btint8cmp'
    """).fetchall())
    operators.extend(conn.execute("""
        SELECT oid::int,oprname::text,oprleft::int,oprright::int,oprresult::int
        FROM pg_operator WHERE oprnamespace='pg_catalog'::regnamespace AND oprleft=1082
          AND oprright=1082 AND oprname='<'
    """).fetchall())
    types.sort()
    functions.sort()
    operators.sort()
    require(len(types) == 7 and len(functions) == 4 and all(
        r[-4:] == ('f', False, 0, 0) for r in functions), "changed operator type or support function")
    j = json.dumps

    def array(entries):
        return "[\n    " + ",\n    ".join(entries) + "]"

    ty = array(f'⟨{oid},"pg_catalog","{n}","{k}",true,true,true,true,{("some "+str(a)) if a else "none"},'
               f'{j(arr)},{size},{j(value)},"{align}"⟩' for oid, n, k, a, arr, size, value, align in types)
    fn = array(f'⟨{oid},"pg_catalog","{n}",{j(args)},{result},"f",false,"{volatile}",true,true,true⟩'
               for oid, n, args, result, volatile, *_ in functions)
    op = array(f'⟨{oid},"pg_catalog",{j(n)},{l},{r},{result}⟩' for oid, n, l, r, result in operators)
    return f"""private def stockTypes : List ConversionContract.TypeEntry := {ty}

private def stockFunctions : List ConversionContract.Proc := {fn}

private def stockOperators : List Operator := {op}
"""


def verify_snapshot(conn):
    require(conn.execute("""
        SELECT (SELECT count(*) FROM pg_am WHERE (oid,amname) IN ((2742,'gin'),(3580,'brin')))=2
          AND (SELECT array_agg(oid ORDER BY oid) FROM pg_proc WHERE proname='count') = '{2147,2803}'::oid[]
          AND EXISTS (SELECT FROM pg_proc WHERE oid=2147 AND proargtypes='2276'::oidvector)
          AND 'pg_catalog.+(float4,float4)'::regoperator::oid=586
          AND 'pg_catalog.-(float8,float8)'::regoperator::oid=592
          AND EXISTS (SELECT FROM pg_amproc WHERE oid=10137 AND amprocfamily=1977
                      AND amproclefttype=23 AND amprocrighttype=23 AND amprocnum=1 AND amproc=450)
    """).fetchone() == (True,), "operator pins and access method OIDs")
    require(conn.info.server_version == 160015 and conn.autocommit and conn.execute("""
        SELECT
          NOT EXISTS(TABLE pg_event_trigger)
          AND NOT EXISTS(SELECT FROM pg_extension WHERE extname <> 'plpgsql')
          AND NOT EXISTS(SELECT FROM pg_operator WHERE oid>=16384)
          AND NOT EXISTS(SELECT FROM pg_opclass WHERE oid>=16384)
          AND NOT EXISTS(SELECT FROM pg_opfamily WHERE oid>=16384)
          AND current_schemas(true) = '{pg_catalog,public}'::name[]
          AND current_user='sqlean_test'
          AND (SELECT bool_and(pronargs=1 AND provariadic=0 AND pronargdefaults=0)
               FROM pg_proc WHERE proname='sum')
          AND 'pg_catalog.count()'::regprocedure::oid=2803
          AND 'pg_catalog.+(float8,float8)'::regoperator::oid=591
          AND (SELECT bool_and(oid<12000) FROM pg_operator WHERE oprright IN (20,21,23))
    """).fetchone() == (True,), "expected an unmodified bootstrap catalog")
    require(conn.execute("""
        SELECT amname, a.oid, f.oid, c.oid, array_agg(m.amopopr ORDER BY m.amopstrategy),
               bool_and(m.oid<12000 AND m.amoppurpose='s')
          FROM pg_opfamily f JOIN pg_opclass c ON c.opcfamily=f.oid
          JOIN pg_amop m ON m.amopfamily=f.oid JOIN pg_am a ON a.oid=f.opfmethod
         WHERE opfname='integer_ops' AND opcname='int4_ops' AND m.amoplefttype=23 AND m.amoprighttype=23
           AND f.opfnamespace='pg_catalog'::regnamespace AND c.opcnamespace=f.opfnamespace
           AND opcintype=23 AND opcdefault AND opckeytype=0
         GROUP BY amname, a.oid, f.oid, c.oid ORDER BY amname
    """).fetchall() == [("btree", 403, 1976, 1978, [97, 523, 96, 525, 521], True),
                         ("hash", 405, 1977, 10020, [96], True)], "projected integer class slots")
    require(conn.execute("""
        SELECT oprright, array_agg(oprname::text ORDER BY oprname COLLATE "C")
          FROM pg_operator WHERE oprleft=0 AND oprright IN (20,23) GROUP BY oprright ORDER BY oprright
    """).fetchall() == [(20, ["+","-","@","~"]), (23, ["+","-","@","~"])], "unary signatures")
    require(conn.execute("""
        SELECT oid, oprnegate FROM pg_operator WHERE oid IN (96,97,518,521,523,525) ORDER BY oid
    """).fetchall() == [(96,518),(97,525),(518,96),(521,523),(523,521),(525,97)], "stock negator links")


def added(conn):
    """Project all newly allocated class/family rows, including internal dependencies."""
    space = "CASE WHEN f.opfnamespace=pg_my_temp_schema() THEN 'pg_temp' ELSE f.opfnamespace::regnamespace::text END"
    family = f"jsonb_build_object('schema',{space},'name',f.opfname,'method',a.amname)"
    cls = "jsonb_build_object('schema',c.opcnamespace::regnamespace::text,'name',c.opcname,'method',a.amname)"
    families = [row for row, in conn.execute(f"""
        SELECT jsonb_build_object('key',{family},'owner',pg_get_userbyid(f.opfowner))
          FROM pg_opfamily f JOIN pg_am a ON a.oid=f.opfmethod WHERE f.oid>=16384 ORDER BY f.oid
    """)]
    classes = [row for row, in conn.execute(f"""
        SELECT jsonb_build_object('key',{cls},'family',{family},'owner',pg_get_userbyid(c.opcowner),
            'input',c.opcintype::int,'storage',c.opckeytype::int,'isDefault',c.opcdefault)
          FROM pg_opclass c JOIN pg_opfamily f ON f.oid=c.opcfamily JOIN pg_am a ON a.oid=c.opcmethod
         WHERE c.oid>=16384 ORDER BY c.oid
    """)]
    members = []
    for fn in (False, True):
        prefix = "amproc" if fn else "amop"
        number = "amprocnum" if fn else "amopstrategy"
        oid = "amproc" if fn else "amopopr"
        order = "NULL" if fn else """(SELECT jsonb_build_object('schema',sf.opfnamespace::regnamespace::text,
                  'name',sf.opfname,'method','btree') FROM pg_opfamily sf WHERE sf.oid=e.amopsortfamily)"""
        members.extend(row for row, in conn.execute(f"""
            SELECT jsonb_build_object('family',{family},'slot',jsonb_build_object('isFunction',{str(fn).lower()},
                       'number',e.{number},'left',e.{prefix}lefttype::int,'right',e.{prefix}righttype::int),
                   'object',e.{oid}::oid::int,'sortFamily',{order},
                   'boundClass',CASE WHEN c.oid IS NOT NULL THEN {cls} END,
                   'hardFamily',coalesce(d.refclassid='pg_opfamily'::regclass,false),
                   'protectedMember',EXISTS(SELECT FROM pg_depend x WHERE x.classid='pg_{prefix}'::regclass
                                                    AND x.objid=e.oid AND x.deptype='e'),
                   'dependents',EXISTS(SELECT FROM pg_depend x WHERE x.refclassid='pg_{prefix}'::regclass
                                                    AND x.refobjid=e.oid AND x.deptype='n'))
              FROM pg_{prefix} e JOIN pg_opfamily f ON f.oid=e.{prefix}family JOIN pg_am a ON a.oid=f.opfmethod
              LEFT JOIN pg_depend d ON d.classid='pg_{prefix}'::regclass AND d.objid=e.oid AND d.deptype='i'
                   AND d.refclassid IN ('pg_opclass'::regclass,'pg_opfamily'::regclass)
              LEFT JOIN pg_opclass c ON c.oid=d.refobjid AND d.refclassid='pg_opclass'::regclass
             WHERE e.oid>=16384 ORDER BY e.oid
        """))
    return {"families": families, "classes": classes, "members": members}


def new_operator(conn):
    """The first allocation is represented by slot 16384. Existing links keep their OIDs."""
    row, = conn.execute("""
        SELECT jsonb_build_object('oid',16384,'schema',o.oprnamespace::regnamespace::text,'name',o.oprname,
                  'left',oprleft::int,'right',oprright::int,'result',oprresult::int,
                  'implementation',oprcode::oid::int,'restriction',oprrest::oid::int,'joinEstimator',oprjoin::oid::int,
                  'commutator',oprcom::int,'negator',oprnegate::int,'canHash',oprcanhash,'canMerge',oprcanmerge,
                  'owned',oprowner=current_user::regrole,'protectedObject',o.oid<12000,
                  'dependents',EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='pg_operator'::regclass
                                      AND d.refobjid=o.oid))
        FROM pg_operator o WHERE o.oid>=16384
    """).fetchall()
    if row[0]["negator"]:
        require(conn.execute("SELECT oprnegate BETWEEN 1 AND 11999 FROM pg_operator WHERE oid=%s",
                             (row[0]["negator"],)).fetchone() == (True,), "overwritten negator backlink")
    return row[0]


def observe(conn, sql):
    import psycopg
    require(sql.startswith(("CREATE OPERATOR ", "CREATE AGGREGATE ", "ALTER OPERATOR ",
                            "DROP OPERATOR ", "DROP AGGREGATE ")) and ";" not in sql.strip().removesuffix(";"),
            "unreviewed operator command")
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(sql, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        if sql.startswith("DROP "):
            verify_snapshot(conn)
            return "00000", None, {"skipped": True}
        if sql.startswith(("CREATE OPERATOR CLASS ", "CREATE OPERATOR FAMILY ")):
            return "00000", None, added(conn)
        require(sql.startswith("CREATE OPERATOR "), "unexpected success")
        return "00000", None, new_operator(conn)


def replay(bins, pairs):
    cut = len(CASES)
    require(digest(encoded(pairs[:cut])) == REVIEWED and digest(encoded(pairs[cut:])) == ADDITIONAL_REVIEWED,
            "unreviewed operator command, rendering or outcome")
    records = []
    with local_cluster(bins) as conn:
        verify_snapshot(conn)
        integer_inventory(conn)
        for name, tag, render in [("OperatorDDL", "operator", stock), ("Callable", "stock", callable_inventory)]:
            text = (SPEC / (name + ".lean")).read_text()
            inventory = text.split(f"-- BEGIN {tag} inventory\n")[1].split(f"-- END {tag} inventory")[0]
            require(render(conn) == inventory, "changed " + name + " catalog entries")
        for query, canonical, code in pairs:
            first, second = (observe(conn, text) for text in (query, canonical))
            require(first == second and first[0] == code, (query, first, second, code))
            records.append(first)
        verify_snapshot(conn)
    require(digest(encoded(records[:cut])) == NATIVE and digest(encoded(records[cut:])) == ADDITIONAL_NATIVE,
            "changed operator effects, links or first error")
    return records


def check(result, observation, text, executable=False):
    code, _, effect = observation
    valid = code == "00000"
    status = ("checked" if executable else "valid") if valid else ("rejected" if executable else "invalid")
    require(result["status"] == status and result["assurance"] == ("executable" if executable else "declarative"),
            (text, result.get("status"), result.get("diagnostic")))
    if text.startswith(("CREATE OPERATOR CLASS ", "CREATE OPERATOR FAMILY ",
                        "ALTER OPERATOR FAMILY ", "DROP OPERATOR FAMILY ", "DROP OPERATOR CLASS ")):
        profile = FAMILY
    elif text.startswith(("CREATE AGGREGATE ", "CREATE OPERATOR ")):
        profile = FAMILY if "outputInitialOperator" in result else CALLABLE
    else:
        profile = OBJECT
    require(result["profile"] == profile, (text, profile, result["profile"]))
    if not valid:
        require(result["diagnostic"]["code"] == "postgresql." + code and
                not any(k in result for k in ["addedOperatorFamilyRows", "outputInitialOperator",
                                              "outputCallableDefinitionState", "outputInitialObject"]),
                (text, code, result))
        return
    require(result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation")
            and result.get("catalogUnchanged", False) == effect.get("skipped", False), text)
    if profile == CALLABLE:
        op, = result["outputCallableDefinitionState"]["objects"]["operators"]
        require(op == effect and result["aggregateSupportOids"] == [], (text, op, effect))
    elif profile == OBJECT:
        require(result["outputInitialObject"]["skipped"] and effect == {"skipped": True}, text)
    else:
        field = "addedOperatorFamilyRows" if "families" in effect else "outputInitialOperator"
        require(result.get(field) == effect, (text, result.get(field), effect))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(query, typed(args.binary, query)[1], code) for query, code in CASES + ADDITIONAL]
    records = replay(args.local_bin, pairs)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        # The prepared fixture contains public.<^, absent from the stock cluster.
        classes = families.conditional_cases(args, empty, pairs, CLASS_CASES, COMPACT_TREES,
                                             {26: "00000", 27: "23505"})
        prior = []
        from check_callable_actions_cli import inspect
        from check_initial_standalone_operators_cli import DEFINITIONS, confirm
        for i, ((query, canonical, _), record) in enumerate(zip(pairs, records, strict=True)):
            for form in (query, canonical):
                result, stable = typed(args.binary, form)
                require(stable == canonical, ("rendering", form))
                check(result, record, form)
                for tier in ("contract", "checked"):
                    check(assurance(args.binary, form, tier), record, form, tier == "checked")
                compact = typed(args.binary, form, empty)[0]
                if i in DEFINITIONS or len(CASES) <= i < len(CASES) + 4:
                    original = confirm(compact, result)
                elif i in CLASS_CASES or i in OBJECT_CASES:
                    if i in CLASS_CASES:
                        native = classes[i]
                        families.inspect(compact, native)
                        original = families.previous(compact)
                    else:
                        # All these commands fail before a fresh schema can change.
                        blank = dict(operators=[], procedures=[], aggregates=[])
                        native = dict(state=record[0], before=blank, after=blank)
                        operators.inspect(compact, native)
                        original = operators.previous(compact)
                    state = native["state"]
                    require(compact["externalConditions"] and compact["status"] ==
                            ("valid" if state == "00000" else "invalid") and
                            compact.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + state,
                            ("conditional operator DDL", form, state))
                elif i in {0, 2, 3, 4, 7, 8, 9, 10, 45, 46, 52, 53, 55, 57}:
                    from check_standalone_definitions_cli import inspect as standalone, previous
                    state, _, op = record
                    standalone(compact, dict(state=state, effect=dict(operator=op) if op else None))
                    original = previous(compact)
                else:
                    original = compact
                prior.append(original)
                compact = original
                if i in {1, 5, 6, 51, 54, 56}:
                    state, _, effect = record
                    plan = inspect(i, compact, None if state == "00000" else state)
                    if effect is not None:
                        require(plan["effect"]["operators"] == [effect], ("conditional operator", form))
                elif "STORAGE int, STORAGE int" in query:
                    require(compact["status"] == "invalid" and compact["diagnostic"]["code"] == "opfamily.repeated_storage"
                            and compact.get("refutation") == "operator-family-members", ("repeated storage", form))
                else:
                    require(compact["status"] == "unsupported",
                            ("fresh catalog assumptions used with explicit schema", form))
        require(prior[::2] == prior[1::2] and digest(encoded(prior[::2])) == COMPACT_PRIOR,
                "historical operator DDL prerequisites changed")
        from check_initial_privilege_controls_cli import check_promoted
        for query in GUARDS:
            check_promoted(args.binary, query)
    counts = dict(Counter(code for code, _, _ in records))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": digest(encoded(pairs)), "nativeSha256": digest(encoded(records)),
                  "originalCount": len(CASES), "originalSha256": REVIEWED, "originalNativeSha256": NATIVE,
                  "additionalSha256": ADDITIONAL_REVIEWED, "additionalNativeSha256": ADDITIONAL_NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} paired PG16.15 operator commands and {len(GUARDS)} controls {counts}")


if __name__ == "__main__":
    main()
