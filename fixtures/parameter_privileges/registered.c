/* Fixture for a disposable PostgreSQL backend. Registration of a custom
 * setting is independent of the dotted spelling allowed for a placeholder.
 * These names deliberately exercise the generated grant/revoke targets.
 */
#include "postgres.h"
#include "fmgr.h"
#include "utils/guc.h"

PG_MODULE_MAGIC;

static bool witness;
static bool abort_setting;
static bool between_setting;
static bool other_setting;

void
_PG_init(void)
{
    DefineCustomBoolVariable("witness_1", "Fixture switch.", NULL,
                             &witness, false, PGC_USERSET, 0, NULL, NULL, NULL);
    DefineCustomBoolVariable("abort", "Fixture switch.", NULL,
                             &abort_setting, false, PGC_USERSET, 0, NULL, NULL, NULL);
    DefineCustomBoolVariable("between", "Fixture switch.", NULL,
                             &between_setting, false, PGC_USERSET, 0, NULL, NULL, NULL);
    /* The upstream GRANT fails in a fresh database but this binding allows it. */
    DefineCustomBoolVariable("no_such_guc", "Fixture switch.", NULL,
                             &other_setting, false, PGC_USERSET, 0, NULL, NULL, NULL);
}
