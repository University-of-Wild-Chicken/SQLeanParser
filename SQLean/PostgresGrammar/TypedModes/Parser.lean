import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.PostgresGrammar.TypedModes.Syntax
import SQLean.AdvancedParser

namespace SQLean.PostgresGrammar.TypedModes
open Advanced

private def fragmentTokens : GrammarTree → List Token
  | .terminal token => [token]
  | .rule _ children => children.flatMap fragmentTokens

private def spelling (source : String) (ts : List Token) : String := Id.run do
  let some first := ts.head? | return ""
  let some last := ts.getLast? | return ""
  return String.fromUTF8! ((source.toUTF8).extract first.startOffset last.endOffset)

private def childSource (source : String) (tree : GrammarTree) := spelling source (fragmentTokens tree)

private def ruleKind (name : String) : Option Nat :=
  (Generated.nonterminals.find? (·.1 == name)).map Prod.snd

private def isRule (tree : GrammarTree) (name : String) : Bool :=
  match tree with
  | .rule production _ => (Generated.grammar.productions[production]?.map (·.lhs)) == ruleKind name
  | .terminal _ => false

private def direct : GrammarTree → List GrammarTree
  | .rule _ xs => xs | _ => []

private def word (t : GrammarTree) : String :=
  match t with | .terminal x => x.lexeme.toLower | _ => ""

private def words (t : GrammarTree) := (fragmentTokens t).map (·.lexeme.toLower)

private def identifierValue (t : Token) : String :=
  if let .ok input := lex t.lexeme then input.pieces.head?.bind (·.value?) |>.getD t.lexeme.toLower
  else t.lexeme.toLower

private def listLength (tag : String) (tree : GrammarTree) : Nat :=
  match tree with
  | .rule _ (first :: rest) =>
    if isRule first tag then 1 + listLength tag first else if rest.isEmpty then 1 else 0
  | _ => 0

private def rowWidth (tree : GrammarTree) :=
  (direct tree).foldl (fun n x => n + (if isRule x "expr_list" then listLength "expr_list" x
    else if isRule x "a_expr" then 1 else 0)) 0

private def boundOrder (tree : GrammarTree) : Nat :=
  let xs := words tree
  if xs == ["unbounded","preceding"] then 0 else if xs == ["unbounded","following"] then 4
  else if xs.getLast? == some "preceding" then 1 else if xs.getLast? == some "following" then 3 else 2

private def options (tree : GrammarTree) : List String :=
  match tree with
  | .terminal _ => []
  | .rule _ children =>
    if isRule tree "xmltable_column_option_el" then
      let first := (fragmentTokens tree).headD default
      if ["not","null"].contains (word (children.headD (.terminal default))) then ["#nullability"]
      else ["ident." ++ identifierValue first]
    else if isRule tree "xmltable_column_option_list" then children.flatMap options else []

private def namedModifier (tree : GrammarTree) : Bool :=
  match tree with
  | .terminal _ => false
  | .rule _ cs =>
    if isRule tree "func_arg_expr" then cs.any (isRule · "param_name")
    else isRule tree "func_arg_list" && cs.attach.any (fun x =>
      have := List.sizeOf_lt_of_mem x.property
      namedModifier x.val)
  termination_by sizeOf tree
  decreasing_by simp_all; omega

private def steps (tree : GrammarTree) : List GrammarTree :=
  match tree with
  | .terminal _ => []
  | .rule _ cs =>
    if isRule tree "indirection_el" then [tree]
    else if isRule tree "indirection" || isRule tree "opt_indirection" then cs.flatMap steps else []

private def localAction (tree : GrammarTree) : Option String := Id.run do
  let cs := direct tree
  if isRule tree "opt_float" then
    if let [_,number,_] := fragmentTokens tree then
      if let .ok (raw,_) := normalizedNumericPrefix number.lexeme.toList then
        if let some n := raw.toNat? then
          if n == 0 || n > 53 then return some "22023"
  if isRule tree "AexprConst" && cs.any (isRule · "func_arg_list") then
    if cs.any namedModifier || cs.any (fun x => isRule x "opt_sort_clause" && !(fragmentTokens x).isEmpty) then
      return some "42601"
  if isRule tree "indirection" || isRule tree "opt_indirection" then
    if (steps tree).dropLast.any (fun x => words x == [".","*"]) then return some "42601"
  if isRule tree "a_expr" then
    if cs.head?.any (fun x => word x == "unique") then return some "0A000"
    if let [left,op,right] := cs then
      if word op == "overlaps" && (rowWidth left != 2 || rowWidth right != 2) then return some "42601"
  if isRule tree "limit_clause" && cs.any (fun x => word x == ",") then return some "42601"
  if isRule tree "PLpgSQL_Expr" then
    if (fragmentTokens (cs[7]?.getD (.rule 0 []))).isEmpty &&
        cs[8]?.any ReductionErrors.withTies then return some "42601"
  if isRule tree "frame_extent" then
    let bounds := (cs.filter (isRule · "frame_bound")).map boundOrder
    let lo := bounds.headD 2
    let hi := bounds[1]?.getD 2
    if lo == 4 || hi == 0 || hi < lo then return some "42P20"
  if isRule tree "xmltable_column_el" then
    let xs := cs.flatMap options
    if !(xs.all (["ident.default","ident.path","#nullability"].contains ·)) || !xs.Nodup then return some "42601"
  if isRule tree "json_encoding_clause_opt" then
    if let [_,name] := fragmentTokens tree then
      unless ["utf8","utf16","utf32"].contains (identifierValue name).toLower do return some "22023"
  if isRule tree "func_name" && cs.any (fun x => isRule x "indirection" && (fragmentTokens x).any
      (fun t => t.lexeme == "*" || t.lexeme == "[")) then return some "42601"
  return none

/-- These checks mirror the pinned grammar's bottom-up actions. A successful
context-free derivation can still raise an error while constructing its native node. -/
private def actionError (tree : GrammarTree) : Option String :=
  match tree with
  | .terminal _ => none
  | .rule _ xs => xs.attach.findSome? (fun x =>
      have := List.sizeOf_lt_of_mem x.property
      actionError x.val) <|> localAction tree
  termination_by sizeOf tree
  decreasing_by simp_all; omega

private structure Edit where
  start : Nat
  stop : Nat
  text : String

/-- Bare target labels have a wider keyword category than expression identifiers.
The grammar also resolves a bare ColId that follows NOT. Quote precisely those
identified keywords before passing the expression to the shared typed parser. -/
private def edits (tree : GrammarTree) : List Edit :=
  match tree with
  | .terminal _ => []
  | .rule _ children =>
    let ts := fragmentTokens tree
    if let [t] := ts then
      if (isRule tree "BareColLabel" || isRule tree "ColId") &&
          (Generated.keyword t.lexeme.toLower).any (·.symbol == t.kind) then
        let quoted := "\"" ++ t.lexeme.toLower ++ "\""
        [⟨t.startOffset,t.endOffset,(if isRule tree "BareColLabel" then " AS " else "") ++ quoted⟩]
      else children.flatMap edits
    else if isRule tree "for_locking_clause" && ts.map (·.lexeme.toLower) == ["for","read","only"] then
      [⟨(ts.headD default).startOffset,(ts.getLastD default).endOffset,""⟩]
    else children.flatMap edits

private def rewritten (source : String) (tree : GrammarTree) : String := Id.run do
  let ts := fragmentTokens tree
  let some first := ts.head? | return ""
  let some last := ts.getLast? | return ""
  let bytes := source.toUTF8
  let mut result := ByteArray.empty
  let mut atByte := first.startOffset
  for e in edits tree do
    result := result ++ bytes.extract atByte e.start ++ e.text.toUTF8
    atByte := e.stop
  return String.fromUTF8! (result ++ bytes.extract atByte last.endOffset)

private def clearItems (q : Advanced.Query) : Advanced.Query :=
  match _h : q.body with
  | .select s => {q with body := .select {s with items := []}}
  | .namedWindows s ds args => {q with body := .namedWindows {s with items := []} ds args}
  | .fetchWithTies inner => {q with body := .fetchWithTies (clearItems inner)}
  | _ => q
  termination_by sizeOf q
  decreasing_by cases q; simp_all; omega

private def queryValue (source : String) (tree : GrammarTree) : Except String Advanced.Query := do
  let .rule _ (distinct :: targets :: clauses) := tree | throw "unexpected PLpgSQL_Expr grammar shape"
  let emptyDistinct := (fragmentTokens targets).isEmpty && (fragmentTokens distinct).head?.any (·.lexeme.toLower == "distinct")
  let pieces := rewritten source distinct :: (if emptyDistinct then "0" else rewritten source targets) ::
    clauses.map (rewritten source)
  match ← (Advanced.parse ("SELECT " ++ String.intercalate " " pieces)).mapError toString with
  | .query q => pure (if emptyDistinct then clearItems q else q)
  | _ => throw "expected a PL/pgSQL expression target list"

private def assign (mode : AssignmentMode) (source : String) (tree : GrammarTree) :
    Except String (Fragment mode.entry) := do
  let .rule _ [lhs,ind,sign,rhs] := tree | throw "unexpected PLAssignStmt grammar shape"
  let (base,steps) ← (parseFragmentTarget (spelling source (fragmentTokens lhs ++ fragmentTokens ind))).mapError toString
  let root := match base with | .inl n => TargetRoot.variable n | .inr n => .parameter n
  return .assignment mode ⟨root,steps,childSource source sign == ":=",← queryValue source rhs⟩

def project (source : String) (tree : GrammarTree) : (mode : RawParseMode) → Except String (Fragment mode)
  | .default => .error "use the statement parser for default mode"
  | .typeName => Fragment.typeName <$> (parseFragmentType source).mapError toString
  | .plpgsqlExpr => Fragment.expression <$> queryValue source tree
  | .plpgsqlAssign1 => assign .one source tree
  | .plpgsqlAssign2 => assign .two source tree
  | .plpgsqlAssign3 => assign .three source tree

structure Parsed (mode : RawParseMode) (source : String) where
  grammar : ModeParsed mode source
  actions : actionError grammar.fragmentTree = none
  value : Fragment mode
  projected : project source grammar.fragmentTree mode = .ok value

inductive Error where
  | grammar (failure : ParseFailure)
  | action (sqlstate : String)
  | semantic (reason : String)
  deriving Repr

def parse (mode : RawParseMode) (source : String) (fuel : Nat := 1000000) : Except Error (Parsed mode source) := do
  let grammar ← (parseMode mode source fuel).mapError .grammar
  match actions : actionError grammar.fragmentTree with
  | some code => throw (.action code)
  | none => match checked : project source grammar.fragmentTree mode with
    | .error reason => throw (.semantic reason)
    | .ok value => return ⟨grammar,actions,value,checked⟩

end SQLean.PostgresGrammar.TypedModes
