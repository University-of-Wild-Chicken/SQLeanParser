import SQLean.InitialCatalog.InstalledDomain
import SQLean.AdvancedParser

namespace SQLean.Tests.InstalledDomain
open InitialCatalog.InstalledDomain

private def result? (sql : String) : Option WrittenDomainContract.Entry := do
  let .ok stmt := Advanced.parse sql | none
  return (← check? stmt).row

private def outside (sql : String) : Bool :=
  match Advanced.parse sql with
  | .ok stmt => (check? stmt).isNone
  | _ => false

#guard (result? "CREATE DOMAIN sql_identifier AS name").any fun d =>
  d.id == ⟨"public","sql_identifier"⟩ && d.base == ⟨"pg_catalog","name"⟩ &&
  d.modifier == -1 && d.collation == some ⟨"pg_catalog","C"⟩
#guard (result? "CREATE DOMAIN public.alias AS pg_catalog.name").any fun d =>
  d.id.name == "alias" && d.base.name == "name"
#guard (result? "CREATE DOMAIN time_stamp AS timestamp(2) with time zone DEFAULT CURRENT_TIMESTAMP(2)").any fun d =>
  d.defaultValue == some "CURRENT_TIMESTAMP(2)" && d.modifier == 2 && d.collation.isNone
#guard (result? "CREATE DOMAIN public.updated_at AS timestamp(6) with time zone DEFAULT CURRENT_TIMESTAMP(0)").any fun d =>
  d.defaultValue == some "CURRENT_TIMESTAMP(0)" && d.modifier == 6
#guard (result? "CREATE DOMAIN created_at AS timestamp with time zone DEFAULT CURRENT_TIMESTAMP").any fun d =>
  d.defaultValue == some "CURRENT_TIMESTAMP" && d.modifier == -1

private def sample := "CREATE DOMAIN yes_or_no AS varchar(3) COLLATE \"C\" CONSTRAINT yes_or_no_check CHECK (VALUE IN ('YES','NO'))"
#guard (result? sample).any fun d =>
  d.modifier == 7 && d.collation == some ⟨"pg_catalog","C"⟩ && d.expressionChecks ==
  [⟨"yes_or_no_check","((VALUE)::text = ANY ((ARRAY['YES'::character varying, 'NO'::character varying])::text[]))",true,true⟩]
#guard (result? "CREATE DOMAIN public.tag AS varchar COLLATE \"C\" CONSTRAINT verified CHECK (VALUE IN ('O''Reilly','雪'))").any fun d =>
  d.expressionChecks.any (·.expression.contains "'O''Reilly'::character varying")
#guard outside (sample.replace "YES','NO" "YES")
#guard outside (sample.replace "'NO'" "2")
#guard outside (sample.replace "VALUE" "other")
#guard outside (sample.replace "varchar(3)" "text")
#guard outside (sample.replace "varchar(3)" "varchar(0)")
#guard outside (sample.replace "\"C\"" "\"Absent\"")
#guard outside "CREATE DOMAIN public.alias AS public.name"
#guard outside "CREATE DOMAIN pg_catalog.alias AS name"
#guard outside "CREATE DOMAIN vals AS name[]"
#guard outside "CREATE DOMAIN ts AS timestamp without time zone DEFAULT current_timestamp(2)"
#guard outside "CREATE DOMAIN ts AS timestamp with time zone DEFAULT localtimestamp(2)"

end SQLean.Tests.InstalledDomain
