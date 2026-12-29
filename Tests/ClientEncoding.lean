import SQLean.ClientEncoding
import SQLean.RoleContract.Checker
import SQLean.RoleContract.SessionActions
import SQLean.SessionGucContract.Stock

namespace SQLean.Tests.ClientEncoding
open Advanced RoleContract SQLean.ClientEncoding

private def display (raw : String) := (SQLean.ClientEncoding.check raw).toOption
private def issue (raw : String) := literalError? (.configuration (.special .implicit (.names (some raw))))

#guard PostgresEncoding.names.length == 42
#guard PostgresEncoding.names.zipIdx.all fun ((name,aliases),i) =>
  let expected := if i == 7 then none else some name
  display name == expected && aliases.all (fun k => display k == expected)
#guard issue "MULE_INTERNAL" == some "0A000"
#guard issue "MULE" == some "22023"
#guard issue "" == some "22023"
#guard display "LaTiN_1" == some "LATIN1"
#guard display "SJIS" == some "SJIS"
#guard display "SQL-ASCII" == some "SQL_ASCII"
#guard display "latin-11" == none

private def padded (n : Nat) := "utf8" ++ String.ofList (List.replicate n '-')
#guard display (padded 59 ++ "x") == some "UTF8"
#guard display (padded 58 ++ "x") == none
#guard PostgresEncoding.clipName (padded 58 ++ "éx") == padded 58

private def written (edit : PersistentEdit) : Option (List (Name × String)) := do
  let s : Settings := {databases := [], rows := []}
  let cert ← (settingsEdit s "alice" none false edit).toOption
  return cert.val.config "alice" none

#guard written (.set "CLIENT_ENCODING" "iso-8859-1") == some [("client_encoding","iso-8859-1")]
#guard written (.configuration (.special .implicit (.names (some (padded 59 ++ "x"))))) ==
  some [("client_encoding",padded 59 ++ "x")]
#guard written (.set "client_encoding" "MULE_INTERNAL") == none
#guard written (.fromCurrent "client_encoding") == none
#guard (SessionGucContract.Stock.decide? "client_encoding" (.values [.text "windows-932"])) ==
  some (.display "SJIS")

end SQLean.Tests.ClientEncoding
