import SQLean.PLpgSQL.DynamicStatement
import SQLean.PLpgSQL.TemporaryPlan
import SQLean.InitialCatalog.Types

/-! Three catalog-backed casts with different failure boundaries.
A record input coerces each field before returning the composite to
an int4 caller. regnamespace controls the actual extension command.
regclass resolves a table before the first statistics observation. -/
namespace SQLean.PLpgSQL.TypeResolution
open Advanced SelectContract
open Lean (Json toJson FromJson ToJson)

inductive Plan where
  | composite (name : Name) (first : Nat) (last : String)
  | extension (name tmp query : Name) (lead tail : String)
  | statistics (name start updated index : Name) (limit : Nat)

def Plan.name : Plan → Name
  | .composite n .. | .extension n .. | .statistics n .. => n

def Plan.label : Plan → String
  | .composite .. => "composite"
  | .extension .. => "extension"
  | .statistics .. => "statistics"

def Plan.result : Plan → RoutineResult
  | .composite .. => .scalar ⟨.int,[]⟩
  | _ => .voidFunction

def ref (x : Name) := Advanced.Expr.column none x none
def text (s : String) := Advanced.Expr.literal (.text s)
def clock := Advanced.Expr.call ["clock_timestamp"] []

def Plan.body : Plan → PLProgram
  | .composite n a b =>
    .returnValue (.cast (.row [.literal (.int a),text b]) ⟨.named none n,[]⟩) .done
  | .extension _ tmp query lead tail =>
    let cmd := Advanced.Expr.concat (.concat (text lead) (ref tmp)) (text tail)
    let value := Advanced.Expr.cast (.call ["pg_my_temp_schema"] []) ⟨.named none "regnamespace",[]⟩
    .declared [.scalar {name := tmp,type := ⟨.text,[]⟩},.scalar {name := query,type := ⟨.text,[]⟩}]
      (.selectInto [value] false [tmp] none (.assign query cmd (.raiseMessage .notice "query %" [ref query]
        (.executeSQL (.runtime (ref query)) [] .discard .done)))) .done
  | .statistics name start updated idx limit =>
    let reg := Advanced.Expr.cast (.cast (text name) ⟨.named none "regclass",[]⟩) ⟨.named none "oid",[]⟩
    let test := Advanced.Expr.binary .gt (.call ["pg_stat_get_tuples_hot_updated"] [reg]) (.literal (.int 0))
    let step := PLProgram.selectInto [test] false [updated] none (.transfer false none (some (ref updated))
      (.perform (.call ["pg_sleep_for"] [text "100 milliseconds"])
        (.perform (.call ["pg_stat_clear_snapshot"] []) .done)))
    let elapsed := Advanced.Expr.extract "epoch" (.binary .sub clock (ref start))
    .declared [.scalar {name := start,type := ⟨.named none "timestamptz",[]⟩,initializer := some clock},
        .scalar {name := updated,type := ⟨.named none "bool",[]⟩}]
      (.forRange none idx false (.literal (.int 1)) (.literal (.int limit)) none step
        (.raiseMessage .log "wait_for_hot_stats delayed % seconds" [elapsed] .done)) .done

def project? (r : Routine) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public") && r.properties.isEmpty)
  let .plpgsql b := r.body | none
  match b with
  | .returnValue (.cast (.row [.literal (.int a),.literal (.text b)]) ⟨.named none n,[]⟩) .done =>
    guard (TemporaryPlan.nameOK n && !InitialCatalog.catalogNames.contains n && a ≤ 2147483647 &&
      !b.isEmpty && b.utf8ByteSize ≤ 256 && b.toList.all Char.isAlpha)
    return .composite n a b
  | .declared [.scalar tmp,.scalar query] (.selectInto _ _ _ _ (.assign _
      (.concat (.concat (.literal (.text lead)) _) (.literal (.text tail))) _)) .done =>
    let ["create","extension",name,"schema",""] := lead.toLower.splitOn " " | none
    guard ([tmp.name,query.name,name].all TemporaryPlan.nameOK && tmp.name != query.name &&
      tail.toLower == " cascade;")
    return .extension name tmp.name query.name lead tail
  | .declared [.scalar start,.scalar flag] (.forRange _ idx _ _ (.literal (.int n)) _
      (.selectInto [.binary _ (.call _ [.cast (.cast (.literal (.text name)) _) _]) _] _ _ _ _) _) .done =>
    guard ([start.name,flag.name,idx,name].all TemporaryPlan.nameOK &&
      [start.name,flag.name,idx].Nodup && n > 0 && n ≤ 300)
    return .statistics name start.name flag.name idx n
  | _ => none

structure Open (r : Routine) where
  plan : Plan
  projected : project? r = some plan
  signature : (r.result == plan.result) = true
  block : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match p : project? r with
  | none => none
  | some w =>
    if h : (r.result == w.result) = true then
      if block : (r.body == .plpgsql w.body) = true then return ⟨w,p,h,block⟩
    none

def oid (n : Nat) : Bool := 0 < n && n < 4294967296

inductive Outcome where
  | absent (code : String)
  | record (typeOid : Nat) (stage state : String)
  | command (sql state : String)
  | updated (relationOid attempts sleeps : Nat)

def Outcome.error : Outcome → Option String
  | .absent code | .record _ _ code | .command _ code => some code
  | .updated .. => none

def Outcome.fields : Outcome → List (String × Json)
  | .absent code => [("sqlstate",toJson code)]
  | .record id atStep code => [("typeOid",toJson id),("failedAt",toJson atStep),("sqlstate",toJson code)]
  | .command sql code => [("sql",toJson sql),("sqlstate",toJson code)]
  | .updated id count waits => [("relationOid",toJson id),("attempts",toJson count),("sleeps",toJson waits)]

structure Composite where
  oid : Nat
  relationOid : Nat
  schema : Name
  kind : String
  fields : List (Name × Nat)
  deriving FromJson, ToJson

def record? (target : Json) : Option Outcome := do
  if target == .null then return .absent "42704"
  let c : Composite ← (Lean.fromJson? target).toOption
  guard (target == toJson c && c.schema == "public" && c.kind == "c" && oid c.oid && oid c.relationOid &&
    c.fields.length ≤ 1600 && (c.fields.map Prod.fst).Nodup &&
    c.fields.all (fun x => DDLContract.userColumn x.1 && [23,25].contains x.2))
  match c.fields with
  | [(_,23),(_,23)] => return .record c.oid "second-field" "22P02"
  | [(_,23),(_,25)] => return .record c.oid "return" "22P02"
  | [_,_] => none
  | [] | [(_,23)] | (_,23)::(_,25)::_::_ => return .record c.oid "arity" "42846"
  | _ => none

def extension? (name lead tail : String) (target : Json) : Option Outcome := do
  let id ← (target.getObjValAs? Nat "oid").toOption
  let ns ← (target.getObjValAs? String "display").toOption
  guard (target == Json.mkObj [("oid",toJson id),("display",toJson ns),
    ("installed",toJson false),("available",toJson false),("superuser",toJson true)])
  let cmd := lead ++ ns ++ tail
  if id == 0 then
    guard (ns == "-" && (PostgresGrammar.parse cmd).toOption.isNone)
    return .command cmd "42601"
  let some suffix := ns.dropPrefix? "pg_temp_" | none
  let backend ← suffix.toString.toNat?
  guard (oid id && backend > 0 && backend ≤ 262144 && ns == "pg_temp_" ++ toString backend &&
    DynamicStatement.parse? cmd == some (.extensionDDL ⟨name,.create false [.schema ns,.cascade]⟩))
  return .command cmd "0A000"

/-- Stop at the first positive count. An all-zero trace must include
every iteration, including the final sleep. -/
def pollingComplete (limit : Nat) (xs : List Nat) : Bool :=
  !xs.isEmpty && xs.length ≤ limit && xs.dropLast.all (· == 0) &&
    (xs.length == limit || xs.getLast?.any (· > 0)) && xs.all (· ≤ 9223372036854775807)

theorem short_trace_exits (good : pollingComplete n xs = true) (short : xs.length < n) :
    xs.getLast?.any (· > 0) = true := by
  have neq := Nat.ne_of_lt short
  simp [pollingComplete,neq] at good
  simpa using good.1.2

def statistics? (limit : Nat) (target : Json) : Option Outcome := do
  if target == .null then return .absent "42P01"
  let id ← (target.getObjValAs? Nat "oid").toOption
  let counts ← (target.getObjValAs? (List Nat) "hotUpdates").toOption
  guard (oid id && pollingComplete limit counts && target == Json.mkObj [("oid",toJson id),
    ("schema","public"),("kind","r"),("hotUpdates",toJson counts)])
  return .updated id counts.length (counts.filter (· == 0)).length

def evaluate (p : Plan) (doc : Json) : Option Outcome := do
  let state ← (doc.getObjVal? "plpgsqlTypeResolution").toOption
  let target ← (state.getObjVal? "target").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",.arr #[]),
    ("plpgsqlTypeResolution",Json.mkObj [("name",toJson p.name),("operation",toJson p.label),
      ("complete",toJson true),("target",target)])])
  match p with
  | .composite .. => record? target
  | .extension name _ _ lead tail => extension? name lead tail target
  | .statistics _ _ _ _ limit => statistics? limit target

structure Entry (r : Routine) (j : Json) where
  program : Open r
  result : Outcome
  checked : evaluate program.plan j = some result

def check? (w : Open r) (j : Json) : Option (Entry r j) :=
  match h : evaluate w.plan j with
  | some out => some ⟨w,out,h⟩
  | none => none

def conditions := [
  "One PostgreSQL 16.15 invocation, stock catalog casts, PL/pgSQL I/O fallback, operators and permissions. Complete lookup under implicit pg_catalog then public. No shadowing, custom casts, hooks or resource errors. No concurrent DDL.",
  "Composite attributes are the complete live projection. The temporary namespace display comes from this session. Supplied HOT-update counts are the actual observations at each reached lookup, with working sleep and statistics calls."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","type-resolution"),("stage","function-invocation"),("operation",toJson w.plan.label),
  ("name",toJson w.plan.name),("conditions",toJson conditions),
  ("obligations",toJson ["Supply an empty argument list and the closed type, temporary namespace or statistics lookup."])]

def Entry.issue (e : Entry r j) : Option Diagnostic :=
  e.result.error.map (fun c => ⟨"postgresql." ++ c,"The reached catalog cast or generated command fails"⟩)

def Entry.report (e : Entry r j) := Json.mkObj ([
  ("stage",toJson "function-invocation"),("operation",toJson e.program.plan.label),
  ("name",toJson e.program.plan.name)] ++ e.result.fields)

end SQLean.PLpgSQL.TypeResolution
