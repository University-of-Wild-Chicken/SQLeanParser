"""Regression controls for psql-aware slicing and raw tree classification."""
import unittest

from check_vendored_postgresql_cli import source_spans
from postgresql_raw_tree_differences import field_differences, read_tree


class SourceSpans(unittest.TestCase):
    def extracted(self, source):
        return [(kind,source[start:end]) for kind,start,end in source_spans(source)]

    def test_compound_sql_and_nested_quotes(self):
        source = ("/* outer /* inner */ comment */ CREATE RULE x AS ON INSERT TO t DO "
                  "(INSERT INTO u VALUES (';'); SELECT $body$;$body$;);\n"
                  "CREATE FUNCTION f() RETURNS int LANGUAGE SQL BEGIN ATOMIC "
                  "SELECT CASE WHEN true THEN 1 END; END;")
        rows = self.extracted(source)
        self.assertEqual([k for k,_ in rows],["sql","sql"])
        self.assertTrue(rows[0][1].endswith("$body$;);"))
        self.assertTrue(rows[1][1].endswith("END; END;"))

    def test_copy_payload_may_look_like_ddl(self):
        rows = self.extracted("COPY t FROM STDIN;\nCREATE TABLE fake(i int);\n\\.\nSELECT 2;")
        self.assertEqual([k for k,_ in rows],["sql","copy-data","sql"])
        self.assertEqual(rows[-1][1],"SELECT 2;")

    def test_psql_send_and_client_variables(self):
        rows = self.extracted("SELECT a[:b] FROM t \\gdesc\nSELECT 1\\;SELECT 2;")
        self.assertEqual([k for k,_ in rows],["psql-variable","psql-command","sql","psql-command","sql"])
        self.assertEqual(rows[0][1],"SELECT a[:b] FROM t ")


class RawFields(unittest.TestCase):
    def test_ignore_source_positions_and_preserve_escaped_literals(self):
        a = read_tree(r'{A_CONST :val "a\ b\(x\)" :location 1}')
        b = read_tree(r'{A_CONST :val "a\ b\(x\)" :location 42}')
        self.assertEqual(a,b)
        self.assertEqual(a.fields["val"], r'"a\ b\(x\)"')

    def test_sort_and_alias_edits_can_coexist(self):
        a = read_tree('{SORTBY :sortby_dir 0 :node {TYPENAME :names ("int4")}}')
        b = read_tree('{SORTBY :sortby_dir 1 :node {TYPENAME :names ("pg_catalog" "int4")}}')
        kinds,fields = field_differences(a,b)
        self.assertEqual(kinds,["explicit ascending order","type name qualification"])
        self.assertEqual(fields,["SORTBY.sortby_dir","TYPENAME.names"])

    def test_pair_options_by_name_and_keep_argument_edits(self):
        a = read_tree('{EXPLAINSTMT :options ({DEFELEM :defname costs :arg no} {DEFELEM :defname analyze :arg on})}')
        b = read_tree('{EXPLAINSTMT :options ({DEFELEM :defname analyze :arg on} {DEFELEM :defname costs :arg off})}')
        kinds,fields = field_differences(a,b)
        self.assertEqual(kinds,["EXPLAIN option argument","declaration option order"])
        self.assertEqual(fields,["DEFELEM.arg.costs","EXPLAINSTMT.options"])

    def test_only_direct_explain_options_receive_the_option_class(self):
        a = read_tree('{EXPLAINSTMT :query {CREATESTMT :options ({DEFELEM :defname storage :arg x})}}')
        b = read_tree('{EXPLAINSTMT :query {CREATESTMT :options ({DEFELEM :defname storage :arg y})}}')
        self.assertEqual(field_differences(a,b),(["field value"],["DEFELEM.arg"]))


if __name__ == "__main__":
    unittest.main()
