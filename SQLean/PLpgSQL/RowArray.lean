import SQLean.PLpgSQL.TemporaryPlan
import SQLean.InitialCatalog.Types

/-! Assign one text element through a RECORD field after a typed row
cast. The input language is a nonempty one-dimensional list of bare
ASCII words. The assignment may extend either end of the array. -/
namespace SQLean.PLpgSQL.RowArray
open Advanced SelectContract
open Lean (Json toJson FromJson ToJson)

structure Plan where
  localName : Name
  typeName : Name
  field : Name
  key : Nat
  input : List String
  index : Nat
  replacement : String

def words? (s : String) : Option (List String) := do
  let word (v : String) := !v.isEmpty && v.length ≤ 64 && v.toUpper != "NULL" && v.toList.all Char.isAlpha
  guard (s.utf8ByteSize ≤ 4096 && s.startsWith "{" && s.endsWith "}")
  let words := (((s.drop 1).dropEnd 1).toString.splitOn ",")
  guard (!words.isEmpty && words.length ≤ 64 && words.all word)
  return words

def Plan.body (p : Plan) : PLProgram :=
  let input := "{" ++ String.intercalate "," p.input ++ "}"
  let cast := Advanced.Expr.cast (.row [.literal (.int p.key),.literal (.text input)]) ⟨.named none p.typeName,[]⟩
  let finish := PLProgram.returnValue (.column (some p.localName) p.field none) .done
  .declared [.recordVar p.localName] (.assign p.localName cast
    (.assignSubscript p.localName (some p.field) [.index (.literal (.int p.index))]
      (.literal (.text p.replacement)) finish)) .done

def project? (r : Routine) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public") && r.properties.isEmpty && r.result == .scalar ⟨.array .text,[]⟩)
  let .plpgsql (.declared [.recordVar x] (.assign _ (.cast (.row [.literal (.int n),.literal (.text raw)])
      ⟨.named none ty,[]⟩) (.assignSubscript _ (some field) [.index (.literal (.int idx))]
        (.literal (.text value)) _)) .done) := r.body | none
  guard (TemporaryPlan.nameOK x && TemporaryPlan.nameOK ty && !InitialCatalog.catalogNames.contains ty &&
    DDLContract.userColumn field && n ≤ 2147483647 && idx ≤ 128 &&
    value.utf8ByteSize ≤ 4096 && !value.contains (Char.ofNat 0))
  return ⟨x,ty,field,n,← words? raw,idx,value⟩

structure Open (r : Routine) where
  plan : Plan
  shape : project? r = some plan
  exactBody : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some p =>
    if exact : (r.body == .plpgsql p.body) = true then return ⟨p,h,exact⟩
    none

structure Descriptor where
  oid : Nat
  relationOid : Nat
  schema : Name
  kind : String
  persistence : String
  fields : List (Name × Nat)
  deriving FromJson, ToJson

def valid (d : Descriptor) : Bool := Id.run do
  let some suffix := d.schema.dropPrefix? "pg_temp_" | return false
  let some id := suffix.toString.toNat? | return false
  return id > 0 && id ≤ 262144 && d.schema == "pg_temp_" ++ toString id &&
    d.kind == "r" && d.persistence == "t" && d.fields.length ≤ 16 &&
    [d.oid,d.relationOid].all (fun n => n > 0 && n < 4294967296) &&
    (d.fields.map Prod.fst).Nodup &&
    d.fields.all fun f => DDLContract.userColumn f.1 && [23,1007,1009].contains f.2

def decode? (p : Plan) (doc : Json) : Option (Option Descriptor) := do
  let data ← (doc.getObjVal? "plpgsqlArrayRow").toOption
  let target ← (data.getObjValAs? (Option Descriptor) "target").toOption
  guard (target.all valid && doc == Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",.arr #[]),
    ("plpgsqlArrayRow",Json.mkObj [("complete",toJson true),("name",toJson p.typeName),("target",toJson target)])])
  return target

abbrev Values := List (Option String)

def write (xs : List String) (index : Nat) (v : String) : Values :=
  let old := xs.map some
  if index == 0 then some v :: old
  else old.take (index-1) ++ List.replicate (index-1-old.length) none ++ [some v] ++ old.drop index

theorem write_zero (xs : List String) (v : String) :
    write xs 0 v = some v :: xs.map some := rfl

theorem write_length (xs : List String) (index : Nat) (v : String) (positive : index > 0) :
    (write xs index v).length = max xs.length index := by
  have nz : index ≠ 0 := by omega
  simp [write,nz]
  omega

theorem written_value (xs : List String) (index : Nat) (v : String) (positive : index > 0) :
    (write xs index v)[index-1]? = some (some v) := by
  let old := xs.map some
  let prior := old.take (index-1) ++ List.replicate (index-1-old.length) none
  have n : prior.length = index-1 := by
    simp [prior]
    omega
  have nz : (index == 0) = false := by simp; omega
  unfold write
  simp only [nz, Bool.false_eq_true, ↓reduceIte]
  change (prior ++ [some v] ++ old.drop index)[index-1]? = _
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_of_eq n),n,Nat.sub_self]
  rfl

inductive Result where
  | failure (step state : String)
  | assigned (lower : Nat) (values : Values)
  deriving BEq, DecidableEq

def evaluate (p : Plan) (target : Option Descriptor) : Option Result := do
  let some d := target | return .failure "type" "42704"
  match d.fields with
  | [(key,23),(field,1009)] =>
    if p.field == key then none
    else if p.field != field then return .failure "field" "42703"
    else return .assigned (if p.index == 0 then 0 else 1) (write p.input p.index p.replacement)
  | [(_,23),(_,23)] | [(_,23),(_,1007)] => return .failure "input" "22P02"
  | [] | [(_,23)] | (_,23)::(_,1009)::_::_ => return .failure "arity" "42846"
  | _ => none

structure Entry (r : Routine) (doc : Json) where
  program : Open r
  target : Option Descriptor
  result : Result
  supplied : decode? program.plan doc = some target
  checked : evaluate program.plan target = some result

def check? (w : Open r) (doc : Json) : Option (Entry r doc) := do
  match h : decode? w.plan doc with
  | none => none
  | some target =>
    match e : evaluate w.plan target with
    | none => none
    | some result => return ⟨w,target,result,h,e⟩

def conditions := [
  "After installation in PostgreSQL 16.15 the type lookup is complete. A supplied target is the current session's temporary heap row type with the listed live attributes and no dropped columns.",
  "Stock row casts, text array input, array_nulls on, array extension and PL/pgSQL assignment apply. No other errors intervene."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","record-array-write"),("stage","function-invocation"),("type",toJson w.plan.typeName),
  ("field",toJson w.plan.field),("index",toJson w.plan.index),("conditions",toJson conditions),
  ("obligations",toJson ["Supply empty arguments and a complete plpgsqlArrayRow lookup of the cast target."])]

def Entry.issue (e : Entry r doc) : Option Diagnostic :=
  match e.result with
  | .failure step state => some ⟨"postgresql." ++ state,"The RECORD array assignment fails at " ++ step⟩
  | .assigned .. => none

def Entry.report (e : Entry r doc) : Json :=
  let detail : List (String × Json) := match e.result with
    | .failure step code => [("failedAt",toJson step),("sqlstate",toJson code)]
    | .assigned lower xs => [("lower",toJson lower),("value",toJson xs)]
  Json.mkObj ([("type",toJson e.program.plan.typeName),("typeOid",toJson (e.target.map Descriptor.oid)),
    ("field",toJson e.program.plan.field),("index",toJson e.program.plan.index)] ++ detail)

end SQLean.PLpgSQL.RowArray
