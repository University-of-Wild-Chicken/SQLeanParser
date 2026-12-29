import SQLean.AdvancedParser
import SQLean.InitialCatalog.UtilityState
import SQLean.ExtensionContract.PackageActions
import SQLean.RoleContract.Transitions

namespace SQLean.Tests.UtilityState

private def empty := "{\"tables\":[]}"
private def rich := "{\"tables\":[],\"rawModeVariables\":[\"v\"]}"

private def result (sql : String) (schema := empty) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  match stmt with
  | .extensionDDL cmd =>
    let some c := ExtensionContract.PackageActions.check? schema cmd | return "outside"
    return if c.plan.issue.isNone && c.plan.before == c.plan.after then "unchanged" else "changed"
  | .roleDDL cmd =>
    if let some c := InitialCatalog.UtilityState.check? schema "role.catalog" stmt then return c.code
    let some c := RoleContract.Transitions.check? schema cmd | return "outside"
    return if c.issue.isNone then "changed" else "error"
  | _ =>
    let some c := InitialCatalog.UtilityState.check? schema "create_text_search.catalog" stmt | return "outside"
    return c.code

#guard result "CREATE TEXT SEARCH DICTIONARY d (template=simple, stopwords=unknown_list)" == "F0000"
#guard result "CREATE TEXT SEARCH DICTIONARY d (template=simple, stopwords=french)" == "outside"
#guard result "CREATE TEXT SEARCH DICTIONARY d (template=simple, stopwords=unknown_list, accept='bad')" == "outside"
#guard result "CREATE TEXT SEARCH DICTIONARY d (template=simple, stopwords=unknown_list)" rich == "outside"
#guard result "CREATE ROLE other VALID UNTIL 'LOCALTIME'" == "22007"
#guard result "CREATE USER sqlean_test VALID UNTIL 'localtime'" == "outside"
#guard result "CREATE USER other VALID UNTIL 'infinity'" == "outside"
#guard result "CREATE USER other VALID UNTIL 'localtime'" rich == "outside"
#guard result "ALTER ROLE CURRENT_USER SET auto_explain.note = 'x=y'" == "changed"
#guard result "ALTER ROLE CURRENT_USER SET auto_explain.note = 'x=y'" rich == "outside"
#guard result "ALTER ROLE CURRENT_USER SET other_module.note = 'x=y'" == "outside"
#guard result "ALTER EXTENSION plpgsql UPDATE" == "unchanged"
#guard result "ALTER EXTENSION plpgsql UPDATE TO '1.0'" == "unchanged"
#guard result "ALTER EXTENSION plpgsql UPDATE TO '2.0'" == "outside"
#guard result "ALTER EXTENSION plpgsql UPDATE" rich == "outside"

private def options (sql : String) (schema := empty) : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  match InitialCatalog.UtilityState.searchOptions? schema "create_text_search.catalog" stmt with
  | some (.accept row _) => return (row.initOptions.lookup "accept").getD "missing"
  | some (.reject code _) => return code
  | none => return "outside"

#guard options "CREATE TEXT SEARCH DICTIONARY d (template=simple, accept=01)" == "1"
#guard options "CREATE TEXT SEARCH DICTIONARY d (template=simple, accept=00)" == "0"
#guard options "CREATE TEXT SEARCH DICTIONARY d (template=simple, bogus=1)" == "22023"
#guard options "CREATE TEXT SEARCH CONFIGURATION c (copy=french, parser=pg_catalog.\"default\")" == "42601"
#guard options "CREATE TEXT SEARCH DICTIONARY d (template=simple, accept=1)" rich == "outside"

end SQLean.Tests.UtilityState
