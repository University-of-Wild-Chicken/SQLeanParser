import SQLean.PLpgSQL.TemporaryPlan
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types

/-! An INSERT into a just-created temporary table calls a float8
function on a numeric zero. Distinguish a lookup failure from an error
inside the resolved callee, after checking the complete callee body. -/
namespace SQLean.PLpgSQL.TemporaryInsert
open Advanced SelectContract
open Lean (Json toJson ToJson FromJson)

structure Plan where
  table : Name
  column : Name
  callee : Name
  result : String

def Plan.body (p : Plan) : PLProgram :=
  let col : Advanced.Column := {name := p.column,type := ⟨.named none "float8",[]⟩}
  let create : CreateTable := {name := p.table,columns := [col],options := {persistence := .temporary}}
  let f := Advanced.Expr.call [p.callee] [.decimal "0.0"]
  let q : Advanced.Query := {body := .select {items := [.expression f]}}
  .sqlStatement (.table (.create create)) (.mutation (.insert {table := p.table,source := .query q})
    none (.returnValue (.literal (.text p.result)) .done))

def project? (r : Routine) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.properties.isEmpty && r.schema.all (· == "public") && r.result == .scalar ⟨.text,[]⟩)
  let .plpgsql (.sqlStatement (.table (.create t)) (.mutation (.insert i) none
    (.returnValue (.literal (.text answer)) .done))) := r.body | none
  let [c] := t.columns | none
  let .query q := i.source | none
  let .select s := q.body | none
  let [.expression (.call [f] _) none] := s.items | none
  guard ([t.name,c.name,f].all TemporaryPlan.nameOK && DDLContract.userColumn c.name &&
    f != t.name && f != r.name && !InitialCatalog.routineNames.contains f && !InitialCatalog.catalogNames.contains f)
  return ⟨t.name,c.name,f,answer⟩

structure Open (r : Routine) where
  plan : Plan
  projected : project? r = some plan
  fullBody : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some p =>
    if same : (r.body == .plpgsql p.body) = true then return ⟨p,h,same⟩
    none

structure Candidate where
  oid : Nat
  schema : Name
  language : Name
  kind : String
  input : List Nat
  output : Nat
  argNames : List Name
  plain : Bool
  source : String
  deriving FromJson, ToJson

structure Lookup where
  name : Name
  complete : Bool
  typeMatch : Bool
  candidates : List Candidate
  deriving FromJson, ToJson

def reciprocal (arg : Name) : PLProgram :=
  .returnValue (.binary .div (.literal (.int 1)) (.column none arg none)) .done

def divides (c : Candidate) : Bool := Id.run do
  let [arg] := c.argNames | return false
  return c.oid > 0 && c.oid < 4294967296 && c.schema == "public" && c.language == "plpgsql" &&
    c.kind == "f" && c.input == [701] && c.output == 701 && c.plain && TemporaryPlan.nameOK arg &&
    c.source.utf8ByteSize ≤ 4096 && !c.source.contains (Char.ofNat 0) &&
    (Advanced.parsePLBlock c.source).toOption == some (reciprocal arg)

def decode? (p : Plan) (doc : Json) : Option (TemporaryPlan.State × Lookup) := do
  let s ← (doc.getObjValAs? TemporaryPlan.State "plpgsqlTemporary").toOption
  let l ← (doc.getObjValAs? Lookup "plpgsqlTemporaryCallee").toOption
  guard (TemporaryPlan.closed s && l.name == p.callee && l.complete && !l.typeMatch &&
    doc == Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",.arr #[]),
      ("plpgsqlTemporary",toJson s),("plpgsqlTemporaryCallee",toJson l)])
  return (s,l)

inductive Stop where
  | duplicate | missing | zero (oid : Nat)

def Stop.code : Stop → String
  | .duplicate => "42P07"
  | .missing => "42883"
  | .zero _ => "22012"

def busy (p : Plan) (s : TemporaryPlan.State) := s.relations.any (·.name == p.table)

inductive First (p : Plan) (s : TemporaryPlan.State) (l : Lookup) : Stop → Prop where
  | duplicate (occupied : busy p s = true) : First p s l .duplicate
  | missing (free : busy p s = false) (absent : l.candidates = []) : First p s l .missing
  | zero (free : busy p s = false) (resolved : l.candidates = [c]) (body : divides c = true) :
      First p s l (.zero c.oid)

theorem First.deterministic (x : First p s l a) (y : First p s l b) : a = b := by
  cases x <;> cases y <;> simp_all

structure Entry (r : Routine) (doc : Json) where
  program : Open r
  state : TemporaryPlan.State
  lookup : Lookup
  stop : Stop
  supplied : decode? program.plan doc = some (state,lookup)
  reached : First program.plan state lookup stop

def check? (w : Open r) (doc : Json) : Option (Entry r doc) := do
  match supplied : decode? w.plan doc with
  | none => none
  | some (s,l) =>
    match free : busy w.plan s with
    | true => return ⟨w,s,l,.duplicate,supplied,.duplicate free⟩
    | false =>
      match found : l.candidates with
      | [] => return ⟨w,s,l,.missing,supplied,.missing free found⟩
      | [c] =>
        if body : divides c = true then return ⟨w,s,l,.zero c.oid,supplied,.zero free found body⟩
        none
      | _ => none

def conditions := TemporaryPlan.conditions ++ [
  "The callee lookup closes all visible overloads and type-name conversions. A sole reciprocal function uses stock numeric-to-float8 conversion and int4/float8 division on zero. The failure is at routine entry, before any caller-side rollback."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","temporary-insert"),("stage","invocation"),("table",toJson w.plan.table),
  ("callee",toJson w.plan.callee),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the temporary namespace, empty argument list and complete lookup of the invoked function."])]

def Entry.issue (e : Entry r doc) : Diagnostic :=
  ⟨"postgresql." ++ e.stop.code,"The temporary-table command sequence fails before RETURN"⟩

def Entry.report (e : Entry r doc) := Json.mkObj [
  ("stage","invocation"),("table",toJson e.program.plan.table),("callee",toJson e.program.plan.callee),
  ("sqlstate",toJson e.stop.code),("functionOid",toJson (match e.stop with | .zero oid => some oid | _ => none)),
  ("failedCommand",toJson (match e.stop with | .duplicate => "CREATE TEMP TABLE" | _ => "INSERT"))]

end SQLean.PLpgSQL.TemporaryInsert
