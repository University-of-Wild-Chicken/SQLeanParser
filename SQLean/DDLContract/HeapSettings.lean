import SQLean.SyntaxBase

namespace SQLean.DDLContract.TableStorage

def heapSettings (entries : List (Name × Option Name)) : Option (List String) := do
  guard (entries.map Prod.fst).Nodup
  let mut opts := []
  for (k,v) in entries do
    let value ← v
    match k with
    | "oids" => guard (value == "false")
    | "fillfactor" => let n ← value.toNat?; guard (10 ≤ n && n ≤ 100)
    | "autovacuum_enabled" | "user_catalog_table" => guard (["true","false","on","off"].contains value)
    | _ => none
    unless k == "oids" do opts := opts ++ [k ++ "=" ++ value]
  return opts

end SQLean.DDLContract.TableStorage
