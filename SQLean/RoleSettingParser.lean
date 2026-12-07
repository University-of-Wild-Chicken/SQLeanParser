import SQLean.RoleSettingSyntax
import SQLean.GucParser
import SQLean.CreateSchemaParser

namespace SQLean.Advanced.RoleSettingParser
open PostgresGrammar PostgresGrammar.TypedTokens

def starts (rest : List SourcePiece) : Bool :=
  rest.head?.any (fun x => kind x "SET" || kind x "RESET" || kind x "IN_P")

def parseEdit (rest : List SourcePiece) (eof : Nat) : Except LexError PersistentEdit := do
  let spelling := String.join (rest.map fun p => p.trivia ++ p.token.lexeme)
  unless (PostgresGrammar.parse ("ALTER ROLE CURRENT_USER " ++ spelling)).isOk do
    throw ⟨eof,"expected a PostgreSQL persistent setting clause"⟩
  match ← GucParser.command rest eof with
    | .assign .implicit [n] .fromCurrent => pure (.fromCurrent n)
    | .assign .implicit [n] .defaultValue => pure (.set n none)
    | .assign .implicit [n] (.values [v]) =>
      let t := match v with | .text t | .numeric t => t | .integer i => toString i
      pure (.set n (some t))
    | .set .implicit n v => pure (PersistentEdit.set n v)
    | .reset n => pure (.reset n)
    | .resetAll => pure .resetAll
    | cmd@(.assign .implicit ..) | cmd@(.readPath false _) | cmd@(.special .implicit _) => pure (.configuration cmd)
    | _ => throw ⟨eof, "expected a persistent SET or RESET clause"⟩

def parse (name : SourcePiece) (pieces : List SourcePiece) (eof : Nat) : Except LexError RoleSetting := do
  let target ← if kind name "ALL" then pure none else some <$> CreateSchemaParser.writtenRole name
  let (database,rest) ← match pieces with
    | a :: b :: n :: more => if kind a "IN_P" && kind b "DATABASE" then pure (some (← colId n), more) else pure (none,pieces)
    | _ => pure (none,pieces)
  return ⟨target,database,← parseEdit rest eof⟩

end SQLean.Advanced.RoleSettingParser
