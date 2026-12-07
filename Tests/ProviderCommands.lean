import SQLean.LibraryLoadContract.Checker
import SQLean.CollationVersionContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced

example (c : LibraryLoadContract.Certificate s name) : c.after = LibraryLoadContract.result c.before c.library.identity := c.transition
example (c : CollationVersionContract.Certificate s name) : c.after = CollationVersionContract.updated c.before c.found := c.transition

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
