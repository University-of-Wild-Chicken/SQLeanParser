import SQLean.RelationTargetParser
import SQLean.RuleSyntax
import SQLean.UtilityParser
namespace SQLean.Advanced.RuleParser
open PostgresGrammar PostgresGrammar.TypedTokens RelationTargetParser

def starts (pieces : List SourcePiece) :=
  (pieces.drop 1 |>.dropWhile (fun p => kind p "OR" || kind p "REPLACE")).head?.any (kind · "RULE")

private def slice (xs : List SourcePiece) := String.join (xs.map fun p => p.trivia ++ p.token.lexeme)

private def collect (stop : List String) : Parser (List SourcePiece) := do
  let mut depth := 0
  let mut xs := #[]
  for _ in [:(← get).length] do
    let some t := (← get).head? | break
    if depth == 0 && stop.any (kind t) then break
    if kind t "'('" then depth := depth+1
    if kind t "')'" then depth := depth-1
    modify (fun ys => ys.drop 1)
    xs := xs.push t
  return xs.toList

private def action (parseBody : String → Except ParseError (RuleAction WithBody MutationTree)) (eof : Nat) (xs : List SourcePiece) :
    Parser (RuleAction WithBody MutationTree) := do
  let sql := slice xs
  if xs.head?.any (kind · "NOTIFY") then
    match UtilityParser.parse sql with
    | .ok (.notify n p) => return .notify n p
    | _ => errorAt eof "expected a NOTIFY rule action"
  match parseBody sql with
  | .ok b => return b
  | .error e => errorAt eof e.message

def parse (source : String) (readExpr : String → Except ParseError Expr)
    (readBody : String → Except ParseError (RuleAction WithBody MutationTree)) : Except ParseError (RuleDefinition ConstraintRef Expr WithBody MutationTree) :=
  parseWith source fun ps eof => do
    let parser : Parser (RuleDefinition ConstraintRef Expr WithBody MutationTree) := do
      expectKind "CREATE" eof
      let replace ← takeKind "OR"
      if replace then expectKind "REPLACE" eof
      expectKind "RULE" eof
      let n ← name false eof
      expectKind "AS" eof
      expectKind "ON" eof
      let ev ← if ← takeKind "SELECT" then pure RuleEvent.select else if ← takeKind "UPDATE" then pure .update
        else if ← takeKind "INSERT" then pure .insert else do expectKind "DELETE_P" eof; pure .delete
      expectKind "TO" eof
      let rel ← qualified eof
      let w ← if ← takeKind "WHERE" then do
        match readExpr (slice (← collect ["DO"])) with
        | .ok e => pure (some e)
        | .error e => errorAt eof e.message
      else pure none
      expectKind "DO" eof
      let instead ← takeKind "INSTEAD"
      if !instead then let _ ← takeKind "ALSO"
      let actions ← if ← takeKind "NOTHING" then pure [] else do
        let rest ← get
        -- A grouped SELECT can itself be a single action. Try the complete
        -- action first, then parse a parenthesized list with empty slots.
        if let .ok b := readBody (slice rest) then set ([] : Input); pure [b]
        else if ← takeKind "'('" then do
          let mut items := #[]
          for _ in [:ps.length] do
            let xs ← collect ["';'","')'"]
            if !xs.isEmpty then items := items.push (← action readBody eof xs)
            if ← takeKind "')'" then break
            expectKind "';'" eof
          pure items.toList
        else do
          let a ← action readBody eof rest
          set ([] : Input)
          pure [a]
      unless (← get).isEmpty do errorAt eof "unexpected trailing rule input"
      return ⟨replace,n,ev,rel,w,instead,actions⟩
    parser.run' ps
end SQLean.Advanced.RuleParser
