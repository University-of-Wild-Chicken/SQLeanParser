import SQLean.RelationTargetParser

namespace SQLean.Advanced.MaintenanceParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

private def listOf (element : Parser α) : Parser (List α) := do
  let mut result := #[← element]
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    result := result.push (← element)
  return result.toList

private def optValue (eof : Nat) : Parser MaintenanceValue := do
  let some first := (← get).head? | errorAt eof "expected maintenance option"
  if kind first "','" || kind first "')'" then return .omitted
  let plus ← takeKind "'+'"
  let minus ← takeKind "'-'"
  let p :: xs := ← get | errorAt eof "expected maintenance option value"
  if kind p "ICONST" || kind p "FCONST" then
    set xs
    if kind p "ICONST" then
      if let some i := (p.value?.getD p.token.lexeme).toInt? then return .integer (if minus then -i else i)
    return .numeric ((if minus then "-" else if plus then "+" else "") ++ p.token.lexeme)
  if plus || minus then errorAt eof "expected numeric maintenance option"
  if kind p "SCONST" then
    let some s := p.value? | errorAt eof "undecoded option string"
    set xs
    return .text s
  return .text (← name true eof)

private def options (eof : Nat) : Parser (List MaintenanceOption) := do
  let option : Parser MaintenanceOption := do
    -- utility_option_name accepts FORMAT_LA when the next token is JSON.
    let optionName ← if ← takeKind "FORMAT_LA" then pure "format" else name true eof
    return ⟨optionName, ← optValue eof⟩
  let opts ← listOf option
  expectKind "')'" eof
  return opts

private def target (eof : Nat) : Parser MaintenanceTarget := do
  let ref ← qualified eof
  unless ← takeKind "'('" do return ⟨ref, []⟩
  let cols ← listOf (name false eof)
  expectKind "')'" eof
  return ⟨ref,cols⟩

def parse (sql : String) : Except ParseError Maintenance :=
  parseWith sql fun pieces eof => (do
    let vacuum ← takeKind "VACUUM"
    unless vacuum do
      unless ← takeKind "ANALYSE" do expectKind "ANALYZE" eof
    let mut opts := #[]
    if ← takeKind "'('" then
      opts := (← options eof).toArray
    else
      for (token,n) in [("FULL","full"),("FREEZE","freeze"),("VERBOSE","verbose"),("ANALYZE","analyze"),("ANALYSE","analyze")] do
        if ← takeKind token then opts := opts.push ⟨n,.omitted⟩
    let ts ← if (← get).isEmpty then pure [] else listOf (target eof)
    unless (← get).isEmpty do errorAt eof "unexpected maintenance clause"
    return Maintenance.mk vacuum opts.toList ts
  ).run' pieces

def parseIndex (sql : String) : Except ParseError IndexMaintenance :=
  parseWith sql fun pieces eof => (do
    let cluster ← takeKind "CLUSTER"
    unless cluster do expectKind "REINDEX" eof
    let mut opts ← if ← takeKind "'('" then options eof else pure []
    let result ← if cluster then do
      if ← takeKind "VERBOSE" then opts := [⟨"verbose",.omitted⟩]
      if (← get).isEmpty then pure (IndexMaintenance.cluster opts none) else do
        let r ← qualified eof
        if ← takeKind "ON" then pure (.cluster opts (some (← qualified eof,some r.name))) else do
          let idx ← if ← takeKind "USING" then pure (some (← name false eof)) else pure none
          pure (.cluster opts (some (r,idx)))
    else do
      let p :: xs := ← get | errorAt eof "expected a REINDEX target kind"
      set xs
      if ← takeKind "CONCURRENTLY" then opts := opts ++ [MaintenanceOption.mk "concurrently" .omitted]
      let t ← if kind p "INDEX" then pure (RebuildTarget.index (← qualified eof))
        else if kind p "TABLE" then pure (.table (← qualified eof))
        else if kind p "SCHEMA" then pure (.schema (← name false eof))
        else if kind p "DATABASE" || kind p "SYSTEM_P" then do
          let db ← if (← get).isEmpty then pure none else pure (some (← name false eof))
          pure (.database (kind p "SYSTEM_P") db)
        else errorAt eof "unrecognized REINDEX target"
      pure (.reindex opts t)
    unless (← get).isEmpty do errorAt eof "unexpected index maintenance clause"
    return result
  ).run' pieces

end SQLean.Advanced.MaintenanceParser
