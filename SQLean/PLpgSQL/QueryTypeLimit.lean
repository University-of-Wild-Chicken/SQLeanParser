import SQLean.PLpgSQL.RuntimeSQL
import SQLean.SelectContract.Spec
import Lean.Data.Json

/-! Repeated doubling of a parenthesized query in a DO block. The
outer OR has one literal on the left and an entire balanced AND tree
on the right. In PostgreSQL 16.15 both extension parsers store a signed
16-bit left offset. intarray uses a negative offset and ltree uses a
positive offset, which gives different boundary cases. -/
namespace SQLean.PLpgSQL.QueryTypeLimit
open Advanced SelectContract
open Lean (Json toJson)

inductive Family where
  | integer | label
  deriving BEq, DecidableEq

def Family.typeName : Family → Name
  | .integer => "query_int"
  | .label => "ltxtquery"

def Family.spec : Family → String × String × String × String
  | .integer => ("intarray","1.5","bqarr_in","$libdir/_int")
  | .label => ("ltree","1.2","ltxtq_in","$libdir/ltree")

def Family.sample : Family → String × String
  | .integer => ("1","0|")
  | .label => ("a","b|")

def Family.bound : Family → Nat
  | .integer => 15
  | .label => 14

structure Plan where
  family : Family
  target : Name
  index : Name
  count : Nat

def Plan.body (p : Plan) : PLProgram :=
  let (seed,lead) := p.family.sample
  let x := Advanced.Expr.column none p.target none
  let text (s : String) := Advanced.Expr.literal (.text s)
  let step := Advanced.Expr.concat (.concat (.concat (.concat (text "(") x) (text "&")) x) (text ")")
  let cast := Advanced.Expr.cast (.concat (text lead) x) ⟨.named none p.family.typeName,[]⟩
  .declared [.scalar {name := p.target,type := ⟨.text,[]⟩,initializer := some (text seed)}]
    (.forRange none p.index false (.literal (.int 1)) (.literal (.int p.count)) none
      (.assign p.target step .done) (.perform cast .done)) .done

def project? (p : PLProgram) : Option Plan := do
  let .declared [.scalar d] (.forRange none i false _ (.literal (.int n)) _ _
    (.perform (.cast _ ⟨.named none name,[]⟩) .done)) .done := p | none
  let f ← [Family.integer,.label].find? (·.typeName == name)
  guard (d.name != i && [d.name,i].all (fun x => RuntimeSQL.simpleIdentifier x && x != "found"))
  return ⟨f,d.name,i,n⟩

structure Open (body : PLProgram) where
  plan : Plan
  projected : project? body = some plan
  complete : (body == plan.body) = true
  bounded : plan.count ≤ plan.family.bound

def certify (b : PLProgram) : Option (Open b) := do
  match h : project? b with
  | some p =>
    if bounded : p.count ≤ p.family.bound then
      if exact : (b == p.body) = true then return ⟨p,h,exact,bounded⟩
    none
  | none => none

/-- Size of the right subtree in postfix or prefix items. A binary
AND contributes its two copies of the operand and one operator. -/
def items : Nat → Nat
  | 0 => 1
  | n+1 => items n * 2 + 1

def bytes : Nat → Nat
  | 0 => 1
  | n+1 => bytes n * 2 + 3

theorem jump (n : Nat) : items n + 1 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [items, Nat.pow_succ _ (n+1), ← ih]
    omega

theorem size (n : Nat) : bytes n + 3 = 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [bytes, Nat.pow_succ _ (n+2), ← ih]
    omega

def delta (family : Family) (n : Nat) : Int :=
  match family with
  | .integer => -Int.ofNat (items n + 1)
  | .label => Int.ofNat (items n + 1)

def fits (family : Family) (n : Nat) : Bool :=
  -32768 ≤ delta family n && delta family n ≤ 32767

theorem fits_iff (family : Family) (n : Nat) :
    fits family n = true ↔ 2^(n+1) ≤ (if family = .integer then 32768 else 32767 : Nat) := by
  unfold fits delta
  rw [jump]
  generalize 2^(n+1) = m
  cases family <;> simp <;> omega

theorem inner_fits (family : Family) (small large : Nat) (le : small ≤ large)
    (h : fits family large = true) : fits family small = true := by
  rw [fits_iff] at h ⊢
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le)) h

def descriptor (f : Family) (oid inputOid : Nat) : Json :=
  let (ext,version,fn,lib) := f.spec
  Json.mkObj [("oid",toJson oid),("schema","public"),("kind","b"),("extension",toJson ext),
    ("version",toJson version),("inputOid",toJson inputOid),("input",toJson fn),("library",toJson lib),
    ("symbol",toJson fn),("language","c")]

def decode? (f : Family) (source : String) : Option (Option Nat) := do
  let doc ← (Json.parse source).toOption
  let state ← (doc.getObjVal? "plpgsqlQueryType").toOption
  let target ← (state.getObjVal? "target").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("plpgsqlQueryType",Json.mkObj [
    ("name",toJson f.typeName),("complete",toJson true),("searchPath",toJson ["pg_catalog","public"]),
    ("target",target)])])
  if target == .null then return none
  let oid ← (target.getObjValAs? Nat "oid").toOption
  let fn ← (target.getObjValAs? Nat "inputOid").toOption
  guard ([oid,fn].all (fun n => n > 0 && n < 4294967296) && target == descriptor f oid fn)
  return some oid

inductive Result where
  | missing | tooLarge | accepted

def evaluate (p : Plan) (target : Option Nat) : Result :=
  if target.isNone then .missing else if fits p.family p.count then .accepted else .tooLarge

theorem accepted_iff (p : Plan) (target : Option Nat) :
    evaluate p target = .accepted ↔ target.isSome = true ∧ fits p.family p.count = true := by
  cases target <;> simp [evaluate] <;> split <;> simp_all

structure Entry (b : PLProgram) (schema : String) where
  program : Open b
  target : Option Nat
  supplied : decode? program.plan.family schema = some target

def execute? (w : Open b) (schema : String) : Option (Entry b schema) :=
  match h : decode? w.plan.family schema with
  | some oid => some ⟨w,oid,h⟩
  | none => none

def conditions := [
  "PostgreSQL 16.15 UTF8, implicit pg_catalog then public, no temporary schema, complete type lookup and unmodified intarray 1.5 or ltree 1.2 when present.",
  "Stock extension input routines, text operators and PL/pgSQL. No hooks, cancellation or resource failure. The bounded tree has single-byte operands and no other failing input limits."]

def Open.report (w : Open b) := Json.mkObj [
  ("kind","query-type-limit"),("stage","inline-execution"),("type",toJson w.plan.family.typeName),
  ("iterations",toJson w.plan.count),("bytes",toJson (bytes w.plan.count + 2)),
  ("offset",toJson (delta w.plan.family w.plan.count)),("conditions",toJson conditions),
  ("obligations",toJson ["Supply the visible target and extension input routine or a complete negative type lookup."])]

def Entry.issue (e : Entry b schema) : Option Diagnostic :=
  match evaluate e.program.plan e.target with
  | .accepted => none
  | .missing => some ⟨"postgresql.42704","The cast target does not exist"⟩
  | .tooLarge => some ⟨"postgresql.54000","The left operand offset exceeds the extension's signed 16-bit field"⟩

def Entry.fields (e : Entry b schema) :=
  let p := e.program.plan
  [("queryTypeLimit",Json.mkObj [
    ("stage","inline-execution"),("type",toJson p.family.typeName),("typeOid",toJson e.target),
    ("iterations",toJson p.count),("bytes",toJson (bytes p.count + 2)),
    ("items",toJson (items p.count + 2)),("offset",toJson (delta p.family p.count))])]

end SQLean.PLpgSQL.QueryTypeLimit
