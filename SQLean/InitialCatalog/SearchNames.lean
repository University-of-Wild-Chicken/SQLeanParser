/-! PostgreSQL 16.15 qualified names for regconfigin and regdictionaryin.
The string is already decoded by the SQL lexer. A quote starts a quoted
component only at its beginning. Dots inside it are ordinary characters. -/
namespace SQLean.InitialCatalog.SearchNames

private def space (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c.toNat == 12

private inductive Phase where
  | start | bare | quoted | closed

/-- SplitIdentifierString accepts punctuation in bare names and folds
ASCII case in UTF8. Only doubled quotes escape a quote. A malformed path
is rejected before the count of name components is checked. -/
private def scan (done : List String) (rev : List Char) : Phase → List Char → Option (List String)
  | .start,[] | .quoted,[] => none
  | .bare,[] | .closed,[] => some (String.ofList rev.reverse :: done).reverse
  | .quoted,'"' :: '"' :: cs => scan done ('"' :: rev) .quoted cs
  | .quoted,'"' :: cs => scan done rev .closed cs
  | .quoted,c :: cs => scan done (c :: rev) .quoted cs
  | .start,'"' :: cs => scan done rev .quoted cs
  | .start,'.' :: _ => none
  | .start,c :: cs =>
    if space c then scan done rev .start cs else scan done (c.toLower :: rev) .bare cs
  | .bare,'.' :: cs | .closed,'.' :: cs => scan (String.ofList rev.reverse :: done) [] .start cs
  | .bare,c :: cs =>
    if space c then scan done rev .closed cs else scan done (c.toLower :: rev) .bare cs
  | .closed,c :: cs => if space c then scan done rev .closed cs else none

/-- A missing explicit schema produces an absent object just like an
empty schema. A database qualifier must be the current database. Stock
names, including the schema and database, are shorter than the 63-byte
identifier limit. Clipping longer identifiers cannot match these names. -/
def path (s : String) : Except String (String × String) :=
  match scan [] [] .start s.toList with
  | none => .error "42602"
  | some [n] => .ok ("pg_catalog",n)
  | some [ns,n] => .ok (ns,n)
  | some [db,ns,n] => if db == "postgres" then .ok (ns,n) else .error "0A000"
  | _ => .error "42601"

def lookup (stock : List String) (s : String) : Except String Unit := do
  let (ns,n) ← path s
  unless ns == "pg_catalog" && stock.contains n do throw "42704"

theorem lookup_found (resolved : path s = .ok (ns,n)) :
    lookup names s = .ok () ↔ ns = "pg_catalog" ∧ n ∈ names := by
  simp [lookup,resolved,bind,Except.bind]
  split <;> simp_all <;> rfl

end SQLean.InitialCatalog.SearchNames
