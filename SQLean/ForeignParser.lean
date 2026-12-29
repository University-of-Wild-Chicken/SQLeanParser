import SQLean.RelationTargetParser
import SQLean.CreateSchemaParser
namespace SQLean.Advanced.ForeignParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def literal (eof : Nat) : Parser String := do
  let x :: xs := ← get | errorAt eof "expected an option string"
  if kind x "SCONST" then
    if let some value := x.value? then set xs; return value
  errorAt eof "expected a decoded option string"

private def options (eof : Nat) (alter : Bool) : Parser (List ForeignOption) := do
  unless ← takeKind "OPTIONS" do return []
  expectKind "'('" eof
  let item : Parser ForeignOption := do
    if alter then
      if ← takeKind "DROP" then return .drop (← name true eof)
      if ← takeKind "SET" then return .set (← name true eof) (← literal eof)
      if ← takeKind "ADD_P" then return .explicitAdd (← name true eof) (← literal eof)
    return .add (← name true eof) (← literal eof)
  let mut xs := #[← item]
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    xs := xs.push (← item)
  expectKind "')'" eof
  return xs.toList

private def functions (eof : Nat) : Parser (List ForeignFunction) := do
  let mut xs := #[]
  for _ in [:(← get).length] do
    let no ← takeKind "NO"
    let validator ← takeKind "VALIDATOR"
    unless validator do
      unless ← takeKind "HANDLER" do break
    let fn ← if no then pure none else do
      let mut ns := #[← name false eof]
      for _ in [:(← get).length] do
        unless ← takeKind "'.'" do break
        ns := ns.push (← name true eof)
      pure (some ns.toList)
    xs := xs.push (ForeignFunction.mk validator fn)
  return xs.toList

private def conditional (eof : Nat) (create : Bool) : Parser Bool := do
  unless ← takeKind "IF_P" do return false
  if create then expectKind "NOT" eof
  expectKind "EXISTS" eof
  return true

private def version (eof : Nat) : Parser (Option (Option String)) := do
  unless ← takeKind "VERSION_P" do return none
  if ← takeKind "NULL_P" then return some none
  return some (some (← literal eof))

def parse (sql : String) : Except ParseError ForeignDDL :=
  parseWith sql fun pieces eof => (do
    let create ← takeKind "CREATE"
    let drop ← if create then pure false else takeKind "DROP"
    if !create && !drop then expectKind "ALTER" eof
    if drop && !(← get).head?.any (kind · "USER") then errorAt eof "expected DROP USER MAPPING"
    let cmd ← if ← takeKind "FOREIGN" then do
      expectKind "DATA_P" eof
      expectKind "WRAPPER" eof
      pure (ForeignDDL.wrapper create (← name false eof) (← functions eof) (← options eof (!create)))
    else if ← takeKind "SERVER" then do
      let skip ← if create then conditional eof true else pure false
      let n ← name false eof
      if create then do
        let typ ← if ← takeKind "TYPE_P" then pure (some (← literal eof)) else pure none
        let v ← version eof
        expectKind "FOREIGN" eof
        expectKind "DATA_P" eof
        expectKind "WRAPPER" eof
        pure (.serverCreate n skip typ v.join (← name false eof) (← options eof false))
      else pure (.serverAlter n (← version eof) (← options eof true))
    else do
      expectKind "USER" eof
      expectKind "MAPPING" eof
      let skip ← if create || drop then conditional eof create else pure false
      expectKind "FOR" eof
      let user ← if ← takeKind "USER" then pure SchemaRole.currentUser else do
        let x :: xs := ← get | errorAt eof "expected a mapping role"
        set xs
        liftM (CreateSchemaParser.role x)
      expectKind "SERVER" eof
      let server ← name false eof
      if create then pure (.mappingCreate user server skip (← options eof false))
      else if drop then pure (.mappingDrop user server skip)
      else pure (.mappingAlter user server (← options eof true))
    unless (← get).isEmpty do errorAt eof "trailing foreign catalog clause"
    return cmd
  ).run' pieces

end SQLean.Advanced.ForeignParser
