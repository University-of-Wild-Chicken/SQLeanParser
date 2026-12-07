import SQLean.DatabaseSyntax
import SQLean.RoleSettingParser

namespace SQLean.Advanced.DatabaseParser
open PostgresGrammar PostgresGrammar.TypedTokens
private abbrev Parser := StateT (List SourcePiece) (Except LexError)
private def err (eof : Nat) (msg : String) : Parser α := do
  throw ⟨((← get).head?.map (·.token.startOffset)).getD eof,msg⟩
private def pop (eof : Nat) : Parser SourcePiece := do
  let p::ps := ← get | err eof "missing database clause"
  set ps
  return p
private def eat (sym : String) : Parser Bool := do
  if let p::ps := ← get then
    if kind p sym then set ps; return true
  return false
private def expect (eof : Nat) (sym : String) : Parser Unit := do unless ← eat sym do err eof s!"expected {sym}"
private def dbName (eof : Nat) : Parser Name := do liftM (colId (← pop eof))
private def dbOption (eof : Nat) : Parser DatabaseOption := do
  let p ← pop eof
  let opt ← if kind p "CONNECTION" then do expect eof "LIMIT"; pure "connection_limit"
    else if kind p "IDENT" || ["ENCODING","LOCATION","OWNER","TABLESPACE","TEMPLATE"].any (kind p) then liftM (colId p)
    else err eof "Expected a PostgreSQL database option name"
  let _ ← eat "'='"
  let neg ← eat "'-'"
  let pos ← if neg then pure false else eat "'+'"
  let value ← pop eof
  if kind value "DEFAULT" && !neg && !pos then
    return match opt with
      | "connection_limit" => .connectionLimit (-1)
      | "allow_connections" => .allowConnections true | "is_template" => .isTemplate false
      | _ => .argument opt .defaultValue
  if kind value "ICONST" || kind value "FCONST" then
    let literal := value.value?.getD value.token.lexeme
    if opt == "connection_limit" then
      if let some n := literal.toNat? then return .connectionLimit (if neg then -(n:Int) else n)
    return .argument opt (.numeric ((if neg then "-" else "") ++ literal))
  if neg || pos then err eof "Expected a numeric option value"
  let arg ← if kind value "SCONST" || kind value "IDENT" then
      match value.value? with | some v => pure v | none => err eof "Expected decoded database option"
    else if let some k := Generated.keyword value.token.lexeme.toLower then
      if k.symbol == value.token.kind && (k.category != "RESERVED_KEYWORD" || ["true","false","on"].contains k.spelling)
        then pure k.spelling else err eof "Expected a nonreserved word or literal"
    else err eof "Expected a database option value"
  if opt == "owner" then return .owner (.named arg)
  if opt == "template" then return .template arg
  if opt == "allow_connections" || opt == "is_template" then
    if ["true","false","on","off"].contains arg.toLower then
      let b := ["true","on"].contains arg.toLower
      return if opt == "allow_connections" then .allowConnections b else .isTemplate b
  return .argument opt (.text arg)

def parse (source head : String) (remaining : List SourcePiece) : Except ParseError DatabaseDDL := do
  let eof := source.utf8ByteSize
  let pieces := if remaining.getLast?.any (kind · "';'") then remaining.dropLast else remaining
  let p : Parser DatabaseDDL := do
    let mut conditional := false
    if head == "drop" then
      if ← eat "IF_P" then expect eof "EXISTS"; conditional := true
    let nameTok ← pop eof
    let name ← liftM (colId nameTok)
    let tail ← get
    let starts := fun token => tail.head?.any (kind · token)
    let edit : DatabaseEdit ← if head == "drop" then do
        let withWord ← eat "WITH"
        if withWord || (← get).head?.any (kind · "'('") then
          expect eof "'('"
          expect eof "FORCE"
          for _ in [:(← get).length] do
            unless ← eat "','" do break
            expect eof "FORCE"
          expect eof "')'"
          pure (.drop conditional true)
        else pure (.drop conditional false)
      else if head == "alter" && starts "RENAME" then do expect eof "RENAME"; expect eof "TO"; pure (.rename (← dbName eof))
      else if head == "alter" && starts "OWNER" && tail[1]?.any (kind · "TO") then do expect eof "OWNER"; expect eof "TO"; pure (.owner (← liftM (CreateSchemaParser.role (← pop eof))))
      else if head == "alter" && starts "SET" && tail[1]?.any (kind · "TABLESPACE") then do
        expect eof "SET"; expect eof "TABLESPACE"; pure (.move (← dbName eof))
      else if head == "alter" && starts "REFRESH" then do
        expect eof "REFRESH"; expect eof "COLLATION"; expect eof "VERSION_P"; pure .refreshVersion
      else if head == "alter" && (starts "SET" || starts "RESET") then do
        let edit ← liftM (RoleSettingParser.parseEdit (← get) eof)
        set ([] : List SourcePiece)
        pure (.settings edit)
      else do
        let _ ← eat "WITH"
        let mut opts := #[]
        for _ in [:(← get).length] do
          if (← get).isEmpty then break
          opts := opts.push (← dbOption eof)
        if head == "create" then pure (.create opts.toList)
        else match opts.toList with
          | [.argument "tablespace" (.text n)] => pure (.move n)
          | os => pure (.alter os)
    unless (← get).isEmpty do err eof "unexpected trailing database DDL input"
    return ⟨name,edit⟩
  (p.run' pieces).mapError (sourceError source)

end SQLean.Advanced.DatabaseParser
