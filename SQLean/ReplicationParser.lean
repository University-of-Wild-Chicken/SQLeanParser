import SQLean.ObjectPrivilegeParser

namespace SQLean.Advanced.ReplicationParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser ObjectPrivilegeParser

private def literal (eof : Nat) : Parser String := do
  let p::xs ← get | errorAt eof "expected a string"
  unless kind p "SCONST" do errorAt eof "expected a string"
  let some v := p.value? | errorAt eof "expected a decoded string"
  set xs
  return v

private def options (eof : Nat) : Parser (List ReplicationOption) := do
  expectKind "'('" eof
  let item : Parser ReplicationOption := do
    let n ← name true eof
    unless ← takeKind "'='" do return ⟨n,none,false⟩
    let p::_ ← get | errorAt eof "expected an option value"
    if kind p "SCONST" then return ⟨n,some (← literal eof),false⟩
    if kind p "ICONST" then
      let _ ← takeKind "ICONST"
      return ⟨n,some (p.token.lexeme.toNat?.map toString |>.getD p.token.lexeme),true⟩
    return ⟨n,some (← name true eof),false⟩
  let opts ← separated item
  expectKind "')'" eof
  return opts

private def withOptions (eof : Nat) : Parser (List ReplicationOption) := do
  if ← takeKind "WITH" then options eof else return []

private abbrev ExprParser := String → Except ParseError Expr

private def predicate (readExpr : ExprParser) (eof : Nat) : Parser Expr := do
  expectKind "'('" eof
  let mut depth := 0
  let mut body := ""
  for _ in [:(← get).length] do
    let p::tail ← get | errorAt eof "missing closing parenthesis in row filter"
    set tail
    if kind p "')'" then
      if depth == 0 then
        match readExpr body with
        | .ok e => return e
        | .error why => errorAt eof why.message
      depth := depth - 1
    if kind p "'('" then depth := depth + 1
    body := body ++ p.trivia ++ p.token.lexeme
  errorAt eof "missing closing parenthesis in row filter"

private def member (readExpr : ExprParser) (eof : Nat) (previousSchema : Option Bool) :
    Parser (PublicationObject × Bool) := do
  if ← takeKind "TABLES" then
    expectKind "IN_P" eof
    expectKind "SCHEMA" eof
    let ns ← if ← takeKind "CURRENT_SCHEMA" then pure none else some <$> name false eof
    return (.schema ns, true)
  let explicit ← takeKind "TABLE"
  if !explicit && (← takeKind "CURRENT_SCHEMA") then
    if previousSchema == some true then return (.schema none, true)
    return (.invalidContinuation none [] none, false)
  let t ← target eof
  let cols ← if ← takeKind "'('" then do
      let names ← separated (name false eof)
      expectKind "')'" eof
      pure names
    else pure []
  let w ← if ← takeKind "WHERE" then some <$> predicate readExpr eof else pure none
  if explicit || previousSchema == some false then return (.table t cols w, false)
  if previousSchema == some true && t.inheritance == .descendants && t.schema.isNone &&
      t.database.isNone && cols.isEmpty && w.isNone then return (.schema (some t.name), true)
  return (.invalidContinuation (some t) cols w, previousSchema.getD false)

private def members (readExpr : ExprParser) (eof : Nat) : Parser (List PublicationObject) := do
  let (first, sc) ← member readExpr eof none
  let mut out := #[first]
  let mut schemas := sc
  for _ in [:(← get).length] do
    unless ← takeKind "','" do break
    let (m,context) ← member readExpr eof (some schemas)
    out := out.push m
    schemas := context
  return out.toList

private def edit (eof : Nat) : Parser ReplicationMembershipEdit := do
  if ← takeKind "ADD_P" then return .add
  if ← takeKind "SET" then return .set
  expectKind "DROP" eof
  return .drop

private def command (readExpr : ExprParser) (eof : Nat) : Parser ReplicationDDL := do
  let create ← takeKind "CREATE"
  let dropping ← if create then pure false else takeKind "DROP"
  unless create || dropping do expectKind "ALTER" eof
  if ← takeKind "PUBLICATION" then
    let n ← name false eof
    if create then
      let hasFor ← takeKind "FOR"
      let allTables ← if hasFor then takeKind "ALL" else pure false
      if allTables then expectKind "TABLES" eof
      let objs ← if hasFor && !allTables then members readExpr eof else pure []
      return .publicationCreate n allTables objs (← withOptions eof)
    let action ← edit eof
    if action == .set && (← get).head?.any (kind · "'('") then return .publicationOptions n (← options eof)
    return .publicationMembers n action (← members readExpr eof)
  expectKind "SUBSCRIPTION" eof
  let skip ← if dropping then takeKind "IF_P" else pure false
  if skip then expectKind "EXISTS" eof
  let n ← name false eof
  if dropping then
    let cascade ← takeKind "CASCADE"
    unless cascade do let _ ← takeKind "RESTRICT"; pure ()
    return .subscriptionDrop n skip cascade
  if create then
    expectKind "CONNECTION" eof
    let c ← literal eof
    expectKind "PUBLICATION" eof
    let pubs ← separated (name false eof)
    return .subscriptionCreate n c pubs (← withOptions eof)
  if ← takeKind "SKIP" then return .subscriptionSkip n (← options eof)
  if ← takeKind "CONNECTION" then return .subscriptionConnection n (← literal eof)
  if ← takeKind "ENABLE_P" then return .subscriptionEnabled n true
  if ← takeKind "DISABLE_P" then return .subscriptionEnabled n false
  if ← takeKind "REFRESH" then
    expectKind "PUBLICATION" eof
    return .subscriptionRefresh n (← withOptions eof)
  let action ← edit eof
  if action == .set && (← get).head?.any (kind · "'('") then return .subscriptionOptions n (← options eof)
  expectKind "PUBLICATION" eof
  let pubs ← separated (name false eof)
  return .subscriptionMembers n action pubs (← withOptions eof)

def parse (s : String) (readExpr : ExprParser) : Except ParseError ReplicationDDL :=
  parseWith s fun pieces eof => (do
    let cmd ← command readExpr eof
    unless (← get).isEmpty do errorAt eof "unexpected replication clause"
    return cmd).run' pieces

end SQLean.Advanced.ReplicationParser
