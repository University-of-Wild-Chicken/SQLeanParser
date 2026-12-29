import SQLean.CollationPrerequisiteJson
import SQLean.LibraryLoadContract.Checker
import SQLean.CollationVersionContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced

example (c : LibraryLoadContract.Certificate s name) : c.after = LibraryLoadContract.result c.before c.library.identity := c.transition
example (c : CollationVersionContract.Certificate s name) : c.after = CollationVersionContract.updated c.before c.found := c.transition

example (r : CollationDefinitionContract.Prerequisites.Report source cmd)
    (cert : CollationDefinitionContract.Certificate inventory cmd) :
    CollationDefinitionContract.Prerequisites.Required cert.before cmd := r.required cert
example (r : CollationDefinitionContract.Prerequisites.Report source cmd) (bad : r.failed = true)
    (cert : CollationDefinitionContract.Certificate inventory cmd) : False := r.excludes bad cert
example (r : CollationVersionContract.Prerequisites.Report source ref)
    (cert : CollationVersionContract.Certificate inventory ref) :
    CollationVersionContract.Prerequisites.Required cert.before ref cert.after := r.required cert
example : CollationDefinitionContract.Prerequisites.conflict
    ⟨["target"],true,.options [⟨"unknown_option",none⟩]⟩ = true := by decide
example : CollationDefinitionContract.Prerequisites.conflict
    ⟨["target"],true,.options [⟨"locale",none⟩,⟨"locale",none⟩]⟩ = true := by decide
example : CollationDefinitionContract.Prerequisites.conflict
    ⟨["target"],false,.copy ["target"]⟩ = false := by decide

def providerCommandTests : IO Nat := do
  let mut libs : LibraryLoadContract.State := ⟨true,[⟨"lib",["lib","$libdir/lib.so"],true⟩],[],[]⟩
  for sql in ["LOAD 'lib'","LOAD '$libdir/lib.so'"] do
    let st ← expectOk sql (Advanced.parse sql)
    let .loadLibrary f := st | throw (IO.userError sql)
    SQLean.Tests.assert ((← expectOk sql (Advanced.parse (renderPostgres st))) == st) sql
    let c ← expectOk sql ((LibraryLoadContract.check (some libs) f 10).mapError reprStr)
    libs := c.after
    SQLean.Tests.assert (libs.loaded == ["lib"]) sql
  let cv : CollationVersionContract.State := ⟨"db","UTF8",false,["owner"],["first","second"],["first","second"],["first","second"],
    [⟨20100,"second","chosen","owner",some "UTF8","i",some "older",some "newer",true⟩,
     ⟨20101,"first","chosen","owner",none,"i",some "1",some "2",true⟩]⟩
  let sql := "ALTER COLLATION chosen REFRESH VERSION"
  let st ← expectOk sql (Advanced.parse sql)
  let .refreshCollation ref := st | throw (IO.userError sql)
  SQLean.Tests.assert ((← expectOk sql (Advanced.parse (renderPostgres st))) == st) sql
  let c ← expectOk sql ((CollationVersionContract.check (some cv) ref 10).mapError reprStr)
  SQLean.Tests.assert (c.found.oid == 20101 && c.after.collations.map (·.stored) == [some "older",some "2"]) sql
  return 3

end SQLean.Tests
