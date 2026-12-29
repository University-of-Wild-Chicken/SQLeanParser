import SQLean.PLpgSQL.StandaloneInvocation
import SQLean.ExplainContract.Spec

/-! Conditional entry for argument-dependent dynamic SQL. Installation
is proved on the exact source. The function body can be instantiated only
when its caller satisfies the corresponding command judgment. -/
namespace SQLean.PLpgSQL.IsolationDynamic
open Advanced SelectContract
open Lean (Json toJson)

inductive Frame where
  | compare | strictJson | discard
  deriving BEq, Lean.ToJson

private def ref (n : Name) := Advanced.Expr.column none n none

private def distinct (names : List Name) :=
  names.eraseDups == names && names.all fun n => TableNamespace.idOK n &&
    !["found","sqlstate","sqlerrm"].contains n

private def comparison (r : Routine) (b : PLProgram) : Bool := Id.run do
  let [⟨some comment,⟨.text,[]⟩,.input⟩,⟨some a,⟨.named none "anynonarray",[]⟩,.input⟩,
       ⟨some op,⟨.text,[]⟩,.input⟩,⟨some z,⟨.named none "anynonarray",[]⟩,.input⟩] := r.arguments | return false
  let .declared [.scalar ⟨n,localType,false,false,none⟩]
    (.executeSQL (.runtime cmd) args (.into false [dest])
      (.raiseMessage .notice msg values (.returnValue out .done))) .done := b | return false
  let typeOf := fun x => Advanced.Expr.call ["pg_typeof"] [ref x]
  let bools : List DataType := [⟨.bool,[]⟩,⟨.named none "bool",[]⟩]
  return bools.contains localType && bools.any (fun t => r.result == .scalar t) && distinct [comment,a,op,z,n] &&
    cmd == .call ["format"] [.literal (.text "SELECT $1 %s $2"),ref op] &&
    args == [ref a,ref z] && dest == n && out == ref n && formatSlots msg.toList == 7 &&
    values == [ref comment,typeOf a,ref a,ref op,typeOf z,ref z,ref n]

def frame? (r : Routine) : Option Frame := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty && r.schema.all (· == "public"))
  let .plpgsql b := r.body | none
  if comparison r b then return .compare
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  match b with
  | .executeSQL (.runtime e) [] .discard .done =>
    guard (distinct [arg] && e == ref arg && r.result == .voidFunction)
    return .discard
  | .declared [.scalar ⟨n,⟨.json,[]⟩,false,false,none⟩]
      (.executeSQL (.runtime e) [] (.into true [dest]) (.returnValue result .done)) .done =>
    guard (distinct [arg,n] && e == ref arg && dest == n && result == ref n && r.result == .scalar ⟨.json,[]⟩)
    return .strictJson
  | _ => none

def usingEnv (t : TypeName) : SelectContract.ParameterEnv :=
  [⟨1,⟨t,[]⟩,true⟩,⟨2,⟨t,[]⟩,true⟩]

def formatCommand (op : String) := "SELECT $1 " ++ op ++ " $2"

/-- The caller supplies the operator, never the values, by interpolation.
The same non-array type is bound twice through USING. -/
structure Comparison (t : TypeName) (op : String) where
  scalar : t = .text ∨ t = .numeric ∨ t = .int
  operator : op ∈ ["=","<>",">","<","<=",">="]
  query : Advanced.Query
  parsed : Advanced.parseQuery (formatCommand op) = .ok query
  checked : SelectContract.Certificate .basicV37 [] (usingEnv t) query
  result : checked.output.map (·.type.base) = [.bool]

def comparison? (t : TypeName) (op : String) : Option (Comparison t op) := do
  if h : (t = .text ∨ t = .numeric ∨ t = .int) ∧ op ∈ ["=","<>",">","<","<=",">="] then
    match parsed : Advanced.parseQuery (formatCommand op) with
    | .ok query =>
      let c ← (SelectContract.checkQuery .basicV37 [] (usingEnv t) query).toOption
      if out : c.output.map (·.type.base) = [.bool] then
        return ⟨h.1,h.2,query,parsed,c,out⟩
      none
    | _ => none
  else none

/-- EXPLAIN JSON returns one row whose value is the JSON document, even
when the analyzed SELECT itself produces zero or multiple rows. -/
structure Explanation (catalog : Catalog) (sql : String) where
  options : List ExplainOption
  child : Advanced.Query
  parsed : Advanced.parse sql = .ok (.explain options child)
  format : ExplainContract.resultType options = .json
  valid : ExplainContract.Valid .basicV37 catalog [] (.explain options child) [⟨"QUERY PLAN",.json,false⟩]

def explanation? (catalog : Catalog) (sql : String) : Option (Explanation catalog sql) := do
  match parsed : Advanced.parse sql with
  | .ok (.explain opts q) =>
    if h : ExplainContract.OptionsValid opts ∧ ExplainContract.resultType opts = .json then
      let checked ← (SelectContract.checkQuery .basicV37 catalog [] q).toOption
      return ⟨opts,q,parsed,h.2,by rw [← h.2]; exact .query h.1 checked.valid⟩
    none
  | _ => none

/-- In the void wrapper there is no INTO target and no constraint on
the number, types or cardinality of the discarded SELECT columns. -/
structure Discard (catalog : Catalog) (sql : String) where
  query : Advanced.Query
  parsed : Advanced.parse sql = .ok (.query query)
  checked : SelectContract.Certificate .basicV37 catalog [] query

def discard? (catalog : Catalog) (sql : String) : Option (Discard catalog sql) := do
  match parsed : Advanced.parse sql with
  | .ok (.query q) => return ⟨q,parsed,← (SelectContract.checkQuery .basicV37 catalog [] q).toOption⟩
  | _ => none

def planCatalog : Catalog := [{name := "horizons_tst",columns := [{name := "data",type := ⟨.int,[]⟩}]}]
def planSql := "EXPLAIN (FORMAT json, BUFFERS, ANALYZE) SELECT * FROM horizons_tst ORDER BY data"

/-- Nonempty, separately checked entry domains. A new command argument
must discharge the same predicate. No caller value is inferred from CREATE. -/
inductive Entry : Frame → Type where
  | comparison (eq : Comparison .text "=") (ne : Comparison .text "<>") (gt : Comparison .numeric ">") :
      Entry .compare
  | plan (checked : Explanation planCatalog planSql) : Entry .strictJson
  | discard (checked : Discard [] "SELECT 1") : Entry .discard

def entry? : (f : Frame) → Option (Entry f)
  | .compare => do return .comparison (← comparison? .text "=") (← comparison? .text "<>") (← comparison? .numeric ">")
  | .strictJson => do return .plan (← explanation? planCatalog planSql)
  | .discard => do return .discard (← discard? [] "SELECT 1")

structure Certificate (source : String) (r : Routine) where
  installed : StandaloneInvocation.Installation source r
  frame : Frame
  bound : frame? r = some frame
  entry : Entry frame

def check? (source : String) : Option (Σ r, Certificate source r) := do
  let ⟨r,installed⟩ ← StandaloneInvocation.install? source
  let ⟨f,h⟩ ← (frame? r).attach
  return ⟨r,installed,f,h,← entry? f⟩

def Certificate.conditions (c : Certificate source r) :=
  ["Conditional invocation of the registered function under stock PostgreSQL 16.15 signatures, default search path, consistent UTF8 collations and sufficient privileges and resources. No guarantee of successful execution for arbitrary inputs.",
   match c.frame with
   | .compare => "The anynonarray arguments resolve to the same text, numeric or int4 type. The operator is a non-null checked comparison token. The formatted SELECT must satisfy comparison? for that pair."
   | .strictJson => "The non-null text argument is a single raw-valid EXPLAIN with JSON format and a checked SELECT child satisfying explanation? under the caller's complete table catalog. The JSON document occupies one row."
   | .discard => "The non-null text argument is a single raw-valid SELECT satisfying discard? under the caller's complete table catalog. Its result is discarded. Dynamic DDL and multi-command inputs are outside this entry."]

def Certificate.report (c : Certificate source r) :=
  let fields := match c.frame with
    | .compare => [("operators",toJson ["=","<>",">","<","<=",">="]),("using",toJson [1,2]),
        ("sameInputOids",toJson [25,1700,23]),("resultOid",toJson 16)]
    | .strictJson => [("example",toJson planSql),("exampleRelation","horizons_tst(data int4)"),
        ("strictRows",toJson 1),("resultOid",toJson 114)]
    | .discard => [("example","SELECT 1"),("resultOid",toJson 2278)]
  Json.mkObj ([("frame",toJson c.frame),("conditional",toJson true)] ++ fields)

end SQLean.PLpgSQL.IsolationDynamic
