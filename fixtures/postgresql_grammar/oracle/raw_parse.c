/* Expose the installed server's grammar and C reduction actions for differential tests. */
#include "postgres.h"
#include "fmgr.h"
#include "parser/parser.h"
#include "utils/builtins.h"

PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(sqlean_raw_parse);

Datum
sqlean_raw_parse(PG_FUNCTION_ARGS)
{
	char *query = text_to_cstring(PG_GETARG_TEXT_PP(0));

	(void) raw_parser(query, RAW_PARSE_DEFAULT);
	PG_RETURN_VOID();
}

/* Count the statements emitted by the native reduction actions, including the
 * removal of empty statements. Nested SQL in a routine is one outer statement. */
PG_FUNCTION_INFO_V1(sqlean_raw_statement_count);

Datum
sqlean_raw_statement_count(PG_FUNCTION_ARGS)
{
	char *query = text_to_cstring(PG_GETARG_TEXT_PP(0));

	PG_RETURN_INT32(list_length(raw_parser(query, RAW_PARSE_DEFAULT)));
}

/* A slice must reduce to exactly one RawStmt before its node tag can enter the
 * single-statement comparison. Negative counts preserve extraction anomalies. */
PG_FUNCTION_INFO_V1(sqlean_raw_statement_tag);

Datum
sqlean_raw_statement_tag(PG_FUNCTION_ARGS)
{
	char *query = text_to_cstring(PG_GETARG_TEXT_PP(0));
	List *trees = raw_parser(query, RAW_PARSE_DEFAULT);

	if (list_length(trees) != 1)
		PG_RETURN_INT32(-list_length(trees));
	PG_RETURN_INT32(nodeTag(linitial_node(RawStmt, trees)->stmt));
}

/* RawStmt spans refer to the spelling of each input. Compare the statement
 * nodes themselves after both single-statement reductions succeeded. */
PG_FUNCTION_INFO_V1(sqlean_raw_statement_equal);

Datum
sqlean_raw_statement_equal(PG_FUNCTION_ARGS)
{
	List *left = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(0)), RAW_PARSE_DEFAULT);
	List *right = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(1)), RAW_PARSE_DEFAULT);

	if (list_length(left) != 1 || list_length(right) != 1)
		elog(ERROR, "expected one source and one rendered statement");
	PG_RETURN_BOOL(equal(linitial_node(RawStmt, left)->stmt, linitial_node(RawStmt, right)->stmt));
}

PG_FUNCTION_INFO_V1(sqlean_raw_statement_tree);

Datum
sqlean_raw_statement_tree(PG_FUNCTION_ARGS)
{
	List *trees = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(0)), RAW_PARSE_DEFAULT);

	if (list_length(trees) != 1)
		elog(ERROR, "expected one statement for structural comparison");
	PG_RETURN_TEXT_P(cstring_to_text(nodeToString(linitial_node(RawStmt, trees)->stmt)));
}
