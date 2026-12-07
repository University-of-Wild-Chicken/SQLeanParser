import SQLean.RoleSyntax
import SQLean.RoleSettingParser
import SQLean.CreateSchemaParser

namespace SQLean.Advanced.RoleParser
open PostgresGrammar PostgresGrammar.TypedTokens

def alias? (p : SourcePiece) : Option RoleAlias :=
  if kind p "ROLE" then some .role else if kind p "USER" then some .user else if kind p "GROUP_P" then some .group else none

private abbrev OptionParser := StateT (List SourcePiece) (Except LexError)
private def optionError (eof : Nat) (msg : String) : OptionParser α := do
  throw ⟨((← get).head?.map (·.token.startOffset)).getD eof,msg⟩
private def take (eof : Nat) : OptionParser SourcePiece := do
  let p :: tail ← get | optionError eof "missing role option operand"
  set tail
  pure p
private def eat (key : String) : OptionParser Bool := do
  if let p :: tail ← get then
    if kind p key then set tail; return true
  return false
private def stringValue (eof : Nat) : OptionParser String := do
  let p ← take eof
  if kind p "SCONST" then
    if let some v := p.value? then return v
  optionError p.token.startOffset "expected a PostgreSQL string literal"
private def number (eof : Nat) : OptionParser Nat := do
  let p ← take eof
  if kind p "ICONST" then
    if let some n := PostgresGrammar.tokenInteger? p.token then return n
  optionError p.token.startOffset "expected an integer role option"

private def readAttribute (eof : Nat) : OptionParser RoleAttribute := do
  if ← eat "PASSWORD" then
    if ← eat "NULL_P" then return .password .plain none
    return .password .plain (some (← stringValue eof))
  let enc ← eat "ENCRYPTED"
  if enc || (← eat "UNENCRYPTED") then
    unless ← eat "PASSWORD" do optionError eof "expected PASSWORD"
    return .password (if enc then .encrypted else .unencrypted) (some (← stringValue eof))
  if ← eat "CONNECTION" then
    unless ← eat "LIMIT" do optionError eof "expected LIMIT"
    let minus ← eat "'-'"
    unless minus do let _ ← eat "'+'"
    let n ← number eof
    return .connectionLimit (if minus then -(n : Int) else n)
  if ← eat "VALID" then
    unless ← eat "UNTIL" do optionError eof "expected UNTIL"
    return .validUntil (← stringValue eof)
  if ← eat "SYSID" then return .sysid (← number eof)
  let mode ← if ← eat "ADMIN" then pure (some RoleMemberOption.admin) else
    if ← eat "ROLE" then pure (some .role) else if ← eat "USER" then pure (some .user) else
    if ← eat "IN_P" then do
      if ← eat "GROUP_P" then pure (some .inGroup) else if ← eat "ROLE" then pure (some .inRole) else optionError eof "expected ROLE or GROUP"
    else pure none
  if let some m := mode then
    let mut roles := [← CreateSchemaParser.writtenRole (← take eof)]
    for _ in List.range (← get).length do
      unless ← eat "','" do break
      roles := (← CreateSchemaParser.writtenRole (← take eof)) :: roles
    return .members m roles.reverse
  let p ← take eof
  if kind p "INHERIT" then return .flag .inheritRole true
  unless kind p "IDENT" do optionError p.token.startOffset "expected a role attribute"
  let raw ← colId p
  let (yes,n) := if raw.startsWith "no" then (false,(raw.drop 2).toString) else (true,raw)
  if let some f := RoleFlag.all.find? (fun f => f.label.toLower == n) then
    if f != .inheritRole || !yes then return .flag f yes
  return .unknown raw

private def declaration (eof : Nat) (create : Bool) (target : SchemaRole) (ps : List SourcePiece) : Except LexError RoleEdit := do
  let attrs ← (do
    let _ ← eat "WITH"
    let _ ← eat "WITH_LA"
    let mut attrs := []
    for _ in List.range ps.length do
      if (← get).isEmpty then break
      attrs := (← readAttribute eof) :: attrs
    return attrs.reverse : OptionParser (List RoleAttribute)).run' ps
  let flags := attrs.filterMap (fun | .flag f b => some (f,b) | _ => none)
  if flags.length == attrs.length then
    if create then
      if let .named n := target then
        if n != "none" then return .create n flags
    else if !flags.isEmpty && target != .named "none" then return .alter target flags
  return .declaration create target attrs

private def memberList (eof : Nat) : List SourcePiece → Except LexError (List SchemaRole)
  | [] => throw ⟨eof,"expected a group member"⟩
  | [r] => return [← CreateSchemaParser.writtenRole r]
  | r :: sep :: tail => do
    unless kind sep "','" do throw ⟨sep.token.startOffset,"expected a comma between group members"⟩
    return (← CreateSchemaParser.writtenRole r) :: (← memberList eof tail)

def owned (source : String) (reassign : Bool) (pieces : List SourcePiece) : Except ParseError OwnedCommand := do
  let args := if pieces.getLast?.any (kind · "';'") then pieces.dropLast else pieces
  let parsed : Except LexError OwnedCommand := do
    let some byToken := args.head? | throw ⟨source.utf8ByteSize,"expected BY"⟩
    unless kind byToken "BY" do throw ⟨byToken.token.startOffset,"expected BY"⟩
    let rest := args.drop 1
    if reassign then
      let roles := rest.takeWhile (fun p => !kind p "TO")
      let [_,recipient] := rest.drop roles.length | throw ⟨source.utf8ByteSize,"expected TO role"⟩
      return ⟨← memberList source.utf8ByteSize roles,.reassign (← CreateSchemaParser.role recipient)⟩
    -- CASCADE and RESTRICT are legal role identifiers inside role_list.
    let suffix := match rest.reverse with
      | last :: previous :: _ => if kind previous "','" then none else some last
      | _ => none
    let cascade := suffix.any (kind · "CASCADE")
    let explicit := cascade || suffix.any (kind · "RESTRICT")
    return ⟨← memberList source.utf8ByteSize (if explicit then rest.dropLast else rest),.drop cascade⟩
  parsed.mapError (sourceError source)

def parseAfterAlias (source head : String) (alias : RoleAlias) (pieces : List SourcePiece) : Except ParseError RoleDDL := do
  let args := if pieces.getLast?.any (kind · "';'") then pieces.dropLast else pieces
  let parsed : Except LexError RoleEdit := do
    if head == "drop" then
      let guarded := (args[0]?).any (kind · "IF_P") && (args[1]?).any (kind · "EXISTS")
      let names ← memberList source.utf8ByteSize (if guarded then args.drop 2 else args)
      if let [.named n] := names then
        if n != "none" then return .drop n guarded
      return .dropList names guarded
    else if let name :: rest := args then
      if head == "create" then return ← declaration source.utf8ByteSize true (← CreateSchemaParser.writtenRole name) rest
      if alias == .group then
        if let action :: user :: names := rest then
          if (kind action "ADD_P" || kind action "DROP") && kind user "USER" then
            return .groupMembers (← CreateSchemaParser.role name) (kind action "ADD_P") (← memberList source.utf8ByteSize names)
      if alias != .group && RoleSettingParser.starts rest then
        return .settings (← RoleSettingParser.parse name rest source.utf8ByteSize)
      if let [a,b,newName] := rest then
        if kind a "RENAME" && kind b "TO" then
          let n ← CreateSchemaParser.writtenRole name
          let n' ← CreateSchemaParser.writtenRole newName
          if let .named old := n then
            if let .named fresh := n' then
              if old != "none" && fresh != "none" then return .rename old fresh
          return .renameSpec n n' 
      if alias != .group then return ← declaration source.utf8ByteSize false (← CreateSchemaParser.writtenRole name) rest
    throw ⟨(args.head?.map (·.token.startOffset)).getD source.utf8ByteSize, "expected a role declaration, attribute edit, rename or single-role drop"⟩
  return ⟨alias, ← parsed.mapError (sourceError source)⟩

end SQLean.Advanced.RoleParser
