import SQLean.ObjectPrivilegeParser
namespace SQLean.Advanced.RelationSettingsParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

private def rowSecurity (force on : Bool) (eof : Nat) : Parser RelationSetting := do
  expectKind "ROW" eof
  expectKind "LEVEL" eof
  expectKind "SECURITY" eof
  return .rowSecurity force on

private def unsigned (eof : Nat) : Parser Nat := do
  let x::xs ← get | errorAt eof "expected integer"
  let some n := tokenInteger? x.token | errorAt eof "expected integer"
  set xs
  return n

private def setting (eof : Nat) : Parser RelationSetting := do
  if ← takeKind "NO" then expectKind "FORCE" eof; return ← rowSecurity true false eof
  if ← takeKind "FORCE" then return ← rowSecurity true true eof
  if (← get).head?.any (fun p => kind p "ENABLE_P" || kind p "DISABLE_P") then
    let enabling ← takeKind "ENABLE_P"
    unless enabling do expectKind "DISABLE_P" eof
    if (← get).head?.any (kind · "ROW") then return ← rowSecurity false enabling eof
    let mode ← if !enabling then pure EventEnable.disabled else if ← takeKind "ALWAYS" then pure .always
      else if ← takeKind "REPLICA" then pure .replica else pure .origin
    if ← takeKind "RULE" then return .rule (← name false eof) mode
    expectKind "TRIGGER" eof
    let sel ← if ← takeKind "ALL" then pure TriggerSelection.all else if ← takeKind "USER" then pure .user
      else TriggerSelection.named <$> name false eof
    return .trigger sel mode
  if ← takeKind "REPLICA" then
    expectKind "IDENTITY_P" eof
    if ← takeKind "DEFAULT" then return .replicaIdentity .standard
    if ← takeKind "NOTHING" then return .replicaIdentity .nothing
    if ← takeKind "FULL" then return .replicaIdentity .full
    expectKind "USING" eof
    expectKind "INDEX" eof
    return .replicaIdentity (.index (← name false eof))
  if ← takeKind "SET" then
    if ← takeKind "LOGGED" then return .logged true
    if ← takeKind "UNLOGGED" then return .logged false
    expectKind "WITHOUT" eof
    expectKind "OIDS" eof
    return .withoutOids
  expectKind "ALTER" eof
  let _ ← takeKind "COLUMN"
  let c ← if (← get).head?.any (kind · "ICONST") then StatisticColumn.numbered <$> unsigned eof
    else StatisticColumn.named <$> name false eof
  expectKind "SET" eof
  if ← takeKind "STATISTICS" then
    let neg ← takeKind "'-'"
    if !neg then let _ ← takeKind "'+'"
    let n ← unsigned eof
    return .statistics c (if neg then -(n : Int) else n)
  let .named n := c | errorAt eof "expected column name"
  let storage ← takeKind "STORAGE"
  unless storage do expectKind "COMPRESSION" eof
  let v ← if ← takeKind "DEFAULT" then pure none else some <$> name false eof
  return if storage then .storage n v else .compression n v

/-- The same action grammar is used in lists containing non-setting edits. -/
def parseSetting (s : String) : Except ParseError RelationSetting :=
  parseWith s fun ps eof => do
    let (cmd, rest) ← (setting eof).run ps
    unless rest.isEmpty do throw ⟨eof, "unexpected input after relation setting"⟩
    return cmd

def parse (s : String) : Except ParseError AlterRelationSettings :=
  parseWith s fun ps eof => do
    let parser : Parser AlterRelationSettings := do
      expectKind "ALTER" eof
      let k ← if ← takeKind "TABLE" then pure RelationCommandKind.table else if ← takeKind "INDEX" then pure .index
        else if ← takeKind "SEQUENCE" then pure .sequence else if ← takeKind "VIEW" then pure .view
        else if ← takeKind "MATERIALIZED" then do expectKind "VIEW" eof; pure .materializedView
        else do expectKind "FOREIGN" eof; expectKind "TABLE" eof; pure .foreignTable
      let guardMissing ← takeKind "IF_P"
      if guardMissing then expectKind "EXISTS" eof
      let r ← target eof
      let settings ← separated (setting eof)
      unless (← get).isEmpty do errorAt eof "unexpected ALTER relation input"
      return ⟨k,guardMissing,r,settings⟩
    parser.run' ps
end SQLean.Advanced.RelationSettingsParser
