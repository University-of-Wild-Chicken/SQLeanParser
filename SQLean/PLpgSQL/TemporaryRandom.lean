import SQLean.PLpgSQL.DynamicStatement
import SQLean.PLpgSQL.CommandArguments
import SQLean.PLpgSQL.TemporaryPlan

/-! A nonempty generate_series and string_agg supply the text used by
FORMAT. Random draws are caller observations. The actual expanded DDL
must parse with that precise literal in the CHECK expression. -/
namespace SQLean.PLpgSQL.TemporaryRandom
open Advanced SelectContract
open Lean (Json toJson)

structure Plan where
  table : Name
  column : Name
  count : Nat
  format : String

def shape (table col value : Name) : Advanced.Statement :=
  let c : Advanced.Column := {name := col, type := ⟨.text,[]⟩}
  let test := Advanced.Expr.binary .lt (.column none col none) (.literal (.text value))
  let rule : TableRule := ⟨none,.check test,[]⟩
  let options : CreateTableOptions :=
    {persistence := .temporary, onCommit := some .drop, declarations := [.column c [rule]]}
  .createTable {name := table,columns := [c],options}

def project? (body : PLProgram) : Option Plan := do
  let .executeSQL (.runtime (.call ["format"] [.literal (.text fmt),.scalarQuery q])) [] .discard .done :=
    body | none
  let .select s := q.body | none
  let some (.rangeFunction (.call ["generate_series"] [.literal (.int 1),.literal (.int n)])
    (some rel) [col] false false) := s.source | none
  let part := Advanced.Expr.concat (.concat (.cast (.column (some rel) col none) ⟨.text,[]⟩)
    (.literal (.text ":"))) (.cast (.call ["random"] []) ⟨.text,[]⟩)
  let agg := Advanced.Expr.call ["string_agg"] [part,.literal (.text "|")]
  guard (0 < n && n ≤ 128 && [rel,col].all TemporaryPlan.nameOK &&
    q == {body := .select {source := s.source,items := [.expression agg]}})
  let [lead,tail] := fmt.splitOn "%L" | none
  guard (!lead.contains '%' && !tail.contains '%' && fmt.utf8ByteSize ≤ 512 &&
    fmt.toList.all (fun c => c.isAlphanum || c.isWhitespace || ['_','(',')','<','%'].contains c))
  let .createTable t ← DynamicStatement.parse? (lead ++ "'1:0.5'" ++ tail) | none
  let [c] := t.columns | none
  guard ([t.name,c.name].all TemporaryPlan.nameOK && DDLContract.userColumn c.name &&
    Advanced.Statement.createTable t == shape t.name c.name "1:0.5")
  return ⟨t.name,c.name,n,fmt⟩

structure Open (b : PLProgram) where
  plan : Plan
  complete : project? b = some plan

def certify (b : PLProgram) : Option (Open b) :=
  match h : project? b with
  | some p => some ⟨p,h⟩
  | none => none

private def digits (s : String) := !s.isEmpty && s.toList.all Char.isDigit

def generated? (item : String) : Option Nat := do
  let [index,draw] := item.splitOn ":" | none
  let i ← index.toNat?
  guard (toString i == index && draw.utf8ByteSize ≤ 25)
  match draw.splitOn "e-" with
  | [x] =>
    if x != "0" then
      let ["0",fraction] := x.splitOn "." | none
      guard (digits fraction)
  | [x,exp] =>
    let lead :: rest := x.splitOn "." | none
    guard (digits lead && lead.length == 1 && lead != "0" && rest.length ≤ 1 && rest.all digits &&
      digits exp && exp.length == 2 && (← exp.toNat?) ≥ 5)
  | _ => none
  return i

def covers (count : Nat) (text : String) : Bool := Id.run do
  if text.utf8ByteSize > 3500 then return false
  let some ids := (text.splitOn "|").mapM generated? | return false
  return ids.length == count && (List.range count).all (fun n => ids.contains (n+1))

def decode? (p : Plan) (schema : String) : Option (TemporaryPlan.State × String) := do
  let doc ← (Json.parse schema).toOption
  let state ← (doc.getObjValAs? TemporaryPlan.State "plpgsqlTemporary").toOption
  let text ← (doc.getObjValAs? String "plpgsqlGeneratedCheck").toOption
  guard (TemporaryPlan.closed state && covers p.count text &&
    doc == Json.mkObj [("tables",.arr #[]),("plpgsqlTemporary",toJson state),("plpgsqlGeneratedCheck",toJson text)])
  return (state,text)

def expand (p : Plan) (text : String) : Option String := do
  let .ok result ← CommandArguments.render #[some text] 0 .ordinary 4096 p.format.toList | none
  return String.ofList result

structure Entry (b : PLProgram) (schema : String) where
  program : Open b
  state : TemporaryPlan.State
  value : String
  sql : String
  observed : decode? program.plan schema = some (state,value)
  formatted : expand program.plan value = some sql
  checked : (DynamicStatement.parse? sql == some (shape program.plan.table program.plan.column value)) = true

def execute? (w : Open b) (schema : String) : Option (Entry b schema) := do
  match observed : decode? w.plan schema with
  | none => none
  | some (state,value) =>
    match expanded : expand w.plan value with
    | none => none
    | some sql =>
      if checked : (DynamicStatement.parse? sql == some (shape w.plan.table w.plan.column value)) = true then
        return ⟨w,state,value,sql,observed,expanded,checked⟩
      none

def conditions := TemporaryPlan.conditions ++ [
  "The supplied text equals this execution's non-null string_agg in the observed order with the actual random() outputs. Builtin format, generated series and text comparison are unshadowed. On a successful commit PostgreSQL drops the temporary table."]

def Open.report (w : Open b) := Json.mkObj [
  ("kind","temporary-check"),("stage","inline-execution"),("table",toJson w.plan.table),
  ("count",toJson w.plan.count),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the temporary namespace and the aggregate text for the generated CHECK expression."])]

def Entry.occupied (e : Entry b schema) := e.state.relations.any (·.name == e.program.plan.table)

def Entry.issue (e : Entry b schema) : Option Diagnostic :=
  if e.occupied then some ⟨"postgresql.42P07","The temporary relation name is occupied"⟩ else none

def Entry.fields (e : Entry b schema) := [("temporaryCheck",Json.mkObj [
  ("stage","inline-execution"),("table",toJson e.program.plan.table),("column",toJson e.program.plan.column),
  ("sql",toJson e.sql),("created",toJson (!e.occupied)),("dropAtCommit",toJson (!e.occupied))])]

end SQLean.PLpgSQL.TemporaryRandom
