import SQLean.HandlerContract.Prerequisites
import SQLean.AdvancedParser

namespace SQLean.Tests.HandlerPrerequisites
open Advanced HandlerContract Prerequisites

private def state : State :=
  { actor := "actor", superuser := true, database := "db", searchPath := ["public","pg_catalog"]
    creationSchema := "public", createSchemas := ["public"], closedFunctions := ["f"]
    functions := [], languages := [], methods := [], conversions := [], catalogSchemas := ["public","pg_catalog"] }

private def test (text : String) (s : State := state) : String := Id.run do
  let .ok (.handlerDDL cmd) := Advanced.parse text | return "parse"
  match check (some s) cmd 1024 with
  | .ok _ => return "registered"
  | .error (.invalid d) | .error (.unsupported d) => return d.code
  | _ => return "fuel"

private def blocked (text : String) : Bool := Id.run do
  let .ok (.handlerDDL cmd) := Advanced.parse text | return false
  return (exclude? cmd).isSome

#guard legal state
#guard test "CREATE LANGUAGE lang HANDLER f" == "postgresql.42883"
#guard test "CREATE LANGUAGE lang HANDLER missing.f" == "postgresql.3F000"
#guard test "CREATE LANGUAGE lang HANDLER other.missing.f" == "postgresql.0A000"
#guard test "CREATE LANGUAGE lang HANDLER missing.f" {state with catalogSchemas := []} == "handler.scope"
#guard test "CREATE LANGUAGE lang HANDLER missing.f" {state with superuser := false} == "postgresql.42501"
#guard test "CREATE ACCESS METHOD am TYPE INDEX HANDLER f" == "postgresql.42883"
#guard test "CREATE CONVERSION c FOR 'missing' TO 'UTF8' FROM missing.f" == "postgresql.42704"
#guard test "CREATE CONVERSION missing.c FOR 'missing' TO 'UTF8' FROM f" == "postgresql.3F000"
#guard blocked "CREATE CONVERSION c FOR 'missing' TO 'UTF8' FROM f"
#guard blocked "CREATE CONVERSION c FOR 'UTF8' TO 'missing' FROM f"
#guard !blocked "CREATE CONVERSION c FOR 'LATIN1' TO 'UTF8' FROM f"
#guard !blocked "CREATE LANGUAGE lang HANDLER f"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"handlerState\":{}}"

end SQLean.Tests.HandlerPrerequisites
