/* Test bridge to PostgreSQL's non-default raw-parser entry points. */
#include "postgres.h"
#include "fmgr.h"
#include "nodes/parsenodes.h"
#include "parser/parser.h"
#include "utils/builtins.h"

PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(sqlean_raw_mode_info);
PG_FUNCTION_INFO_V1(sqlean_raw_mode_equal);

static RawParseMode
fragment_mode(int value)
{
	switch (value)
	{
		case 1: return RAW_PARSE_TYPE_NAME;
		case 2: return RAW_PARSE_PLPGSQL_EXPR;
		case 3: return RAW_PARSE_PLPGSQL_ASSIGN1;
		case 4: return RAW_PARSE_PLPGSQL_ASSIGN2;
		case 5: return RAW_PARSE_PLPGSQL_ASSIGN3;
		default: elog(ERROR, "unexpected raw parser mode %d", value);
	}
	pg_unreachable();
}

Datum
sqlean_raw_mode_info(PG_FUNCTION_ARGS)
{
	RawParseMode mode = fragment_mode(PG_GETARG_INT32(1));
	List *nodes = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(0)), mode);
	Node *node;

	if (list_length(nodes) != 1)
		elog(ERROR, "expected one mode result");
	node = linitial(nodes);
	if (IsA(node, TypeName))
		PG_RETURN_TEXT_P(cstring_to_text("TypeName"));
	if (!IsA(node, RawStmt))
		elog(ERROR, "expected a wrapped statement");
	node = castNode(RawStmt, node)->stmt;
	if (IsA(node, SelectStmt))
		PG_RETURN_TEXT_P(cstring_to_text("SelectStmt"));
	if (IsA(node, PLAssignStmt))
		PG_RETURN_TEXT_P(cstring_to_text(psprintf("PLAssignStmt/%d", castNode(PLAssignStmt, node)->nnames)));
	elog(ERROR, "unexpected fragment node %d", (int) nodeTag(node));
}

Datum
sqlean_raw_mode_equal(PG_FUNCTION_ARGS)
{
	RawParseMode mode = fragment_mode(PG_GETARG_INT32(2));
	List *lhs = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(0)), mode);
	List *rhs = raw_parser(text_to_cstring(PG_GETARG_TEXT_PP(1)), mode);

	PG_RETURN_BOOL(equal(lhs, rhs));
}
