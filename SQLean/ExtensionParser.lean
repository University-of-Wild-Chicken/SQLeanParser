import SQLean.RelationTargetParser

namespace SQLean.Advanced.ExtensionParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def version (eof : Nat) : Parser String := do
  let p::rest ← get | errorAt eof "expected an extension version"
  if kind p "SCONST" then
    let some value := p.value? | errorAt eof "missing version string"
    set rest
    return value
  name true eof

private def create (eof : Nat) (guarded : Bool) : Parser ExtensionEdit := do
  let _ ← takeKind "WITH"
  let mut opts := #[]
  for _ in [:(← get).length] do
    if (← get).isEmpty then break
    if ← takeKind "SCHEMA" then opts := opts.push (.schema (← name false eof))
    else if ← takeKind "VERSION_P" then opts := opts.push (.version (← version eof))
    else if ← takeKind "CASCADE" then opts := opts.push .cascade
    else errorAt eof "unsupported extension creation option"
  return .create guarded opts.toList

private def alter (eof : Nat) : Parser ExtensionEdit := do
  if ← takeKind "UPDATE" then
    let mut vs := #[]
    for _ in [:(← get).length] do
      unless ← takeKind "TO" do break
      vs := vs.push (← version eof)
    return .update vs.toList
  let add ← takeKind "ADD_P"
  unless add do expectKind "DROP" eof
  let k : CommentKind ← if ← takeKind "FOREIGN" then do expectKind "TABLE" eof; pure .foreignTable
    else if ← takeKind "MATERIALIZED" then do expectKind "VIEW" eof; pure .materializedView
    else do
      let p::rest ← get | errorAt eof "expected an extension member kind"
      let some (_,tag) := [("SCHEMA",CommentKind.schema),("TABLE",.table),("INDEX",.index),("VIEW",.view),
          ("SEQUENCE",.sequence),("DATABASE",.database),("TABLESPACE",.tablespace),("ROLE",.role)].find? (fun x => kind p x.1) |
        errorAt eof "unsupported extension member kind"
      set rest
      pure tag
  return .member add k (← qualified eof)

private def program (eof : Nat) : Parser ExtensionDDL := do
  let newExt ← takeKind "CREATE"
  unless newExt do expectKind "ALTER" eof
  expectKind "EXTENSION" eof
  let guarded ← if newExt then takeKind "IF_P" else pure false
  if guarded then expectKind "NOT" eof; expectKind "EXISTS" eof
  let n ← name false eof
  let edit ← if newExt then create eof guarded else alter eof
  unless (← get).isEmpty do errorAt eof "unexpected extension clause"
  return ⟨n,edit⟩

def parse (source : String) : Except ParseError ExtensionDDL :=
  parseWith source fun pieces eof => (program eof).run' pieces
end SQLean.Advanced.ExtensionParser
