import SQLean.AdvancedParser
import SQLean.InitialCatalog.LocaleAnalysis

namespace SQLean.Tests.LocaleAnalysis
open Advanced InitialCatalog.LocaleAnalysis

private def lookup (reason sql : String) : Option Result := do
  check? reason (← (Advanced.parse sql).toOption)

private def database := lookup "database.inventory"
private def collation := lookup "create_collation.catalog"
private def guc := lookup "guc_catalog"

private def clone (n source encoding : String) (template allow : Bool) :=
  some (Result.database n "sqlean_test" source ⟨encoding,"pg_default","c","C","C",none,none,none,none⟩
    template allow (-1))

#guard database "CREATE DATABASE a CONNECTION LIMIT 2147483648" == some (.failure "database-option" "42601")
#guard database "CREATE DATABASE a CONNECTION LIMIT 1.25" == some (.failure "database-option" "42601")
#guard database "CREATE DATABASE a CONNECTION LIMIT -2" == some (.failure "database-option" "22023")
#guard database "CREATE DATABASE a ALLOW_CONNECTIONS '0'" == some (.failure "database-option" "42601")
#guard database "CREATE DATABASE a ALLOW_CONNECTIONS 0" == clone "a" "template1" "UTF8" false false
#guard database "CREATE DATABASE b IS_TEMPLATE 1" == clone "b" "template1" "UTF8" true true
#guard database "CREATE DATABASE b IS_TEMPLATE 2" == some (.failure "database-option" "42601")
#guard database "CREATE DATABASE c TEMPLATE template0 ENCODING 'LATIN1' LC_COLLATE 'C' LC_CTYPE 'C'" ==
  clone "c" "template0" "LATIN1" false true
#guard database "CREATE DATABASE d LC_CTYPE 'C' ENCODING 'LATIN2' TEMPLATE template0" ==
  clone "d" "template0" "LATIN2" false true
#guard (database "CREATE DATABASE postgres IS_TEMPLATE 1").isNone
#guard (database "CREATE DATABASE d LC_CTYPE 'C' ENCODING 'LATIN1' TEMPLATE template1").isNone
#guard (database "CREATE DATABASE d LC_CTYPE 'en_US.UTF-8' ENCODING 'LATIN1' TEMPLATE template0").isNone
#guard (database "CREATE DATABASE d LC_CTYPE 'C' LC_CTYPE 'C' ENCODING 'LATIN1' TEMPLATE template0").isNone
#guard (database "ALTER DATABASE d ALLOW_CONNECTIONS 1").isNone

private def installed (sql : String) : Option CollationDefinitionContract.Locale := do
  let .collation row ← collation sql | none
  return row.locale

#guard installed "CREATE COLLATION IF NOT EXISTS public.\"en_US\" FROM \"C\"" ==
  some ⟨"c",true,none,some "C",some "C",none,none,none⟩
#guard installed "CREATE COLLATION a FROM pg_catalog.\"POSIX\"" ==
  some ⟨"c",true,none,some "POSIX",some "POSIX",none,none,none⟩
#guard installed "CREATE COLLATION probe (provider=icu,locale='C')" ==
  some ⟨"i",true,none,none,none,some "C",none,some "153.121"⟩
#guard installed "CREATE COLLATION a (locale='und-u-ks-level3',provider=icu,deterministic=false)" ==
  some ⟨"i",false,none,none,none,some "und-u-ks-level3",none,some "153.121"⟩
#guard collation "CREATE COLLATION absent.c (provider=icu,locale='unused')" ==
  some (.failure "collation" "3F000")
#guard collation "CREATE COLLATION copied (FROM=public.absent)" == some (.failure "collation" "42704")
#guard collation "CREATE COLLATION d (FROM=information_schema.demo)" == some (.failure "collation" "42704")
#guard (collation "CREATE COLLATION a (provider=icu,locale='unseen')").isNone
#guard (collation "CREATE COLLATION pg_catalog.c FROM \"C\"").isNone
#guard (collation "CREATE COLLATION pg_temp.c FROM \"C\"").isNone
#guard (collation "CREATE COLLATION a FROM \"en-x-icu\"").isNone

#guard guc "SET work_mem TO '0xFF'" == some (.setting "work_mem" "4MB" "255kB" false)
#guard guc "SET work_mem TO '0x40'" == some (.setting "work_mem" "4MB" "64kB" false)
#guard guc "SET SESSION work_mem TO '0X400'" == some (.setting "work_mem" "4MB" "1MB" false)
#guard guc "SET work_mem TO '0x3f'" == some (.failure "session-input" "22023")
#guard guc "SHOW plpgsql.extra_errors" == some (.setting "plpgsql.extra_errors" "none" "none" true)
#guard (guc "SET LOCAL work_mem TO '0xFF'").isNone
#guard (guc "SET work_mem TO '0xFFMB'").isNone
#guard (guc "SET work_mem TO '0x'").isNone
#guard (guc "SET work_mem TO '0x80000000'").isNone
#guard (guc "SET maintenance_work_mem TO '0xFF'").isNone
#guard (lookup "database.inventory" "SHOW plpgsql.extra_errors").isNone

end SQLean.Tests.LocaleAnalysis
