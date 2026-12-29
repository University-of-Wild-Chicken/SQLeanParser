import SQLean.PLpgSQL.StackedCall

/-! A protected projection of one OUT attribute. The callee either
raises P0001 or assigns both outputs before a bare RETURN. The caller
returns its own literals, independently of the selected value. -/
namespace SQLean.PLpgSQL.HandledField
open Advanced SelectContract
open Lean (Json toJson)

structure Plan where
  callee : Name
  argument : Name
  target : Name
  field : Name
  fallback : Nat
  normal : Nat

def boolTy : DataType := ⟨.named none "bool",[]⟩
def intTy : DataType := ⟨.int,[]⟩

def ref (name : Name) := Advanced.Expr.column none name none

def Plan.body (p : Plan) : PLProgram :=
  let call := Advanced.Expr.fieldSelect (.call [p.callee] [ref p.argument]) p.field
  .declared [.scalar {name := p.target,type := intTy}]
    (.handled [] (.assign p.target call .done) (.last [.others] (.returnValue (.literal (.int p.fallback)) .done))
      (.returnValue (.literal (.int p.normal)) .done)) .done

def project? (r : Routine) : Option Plan := do
  let [⟨some arg,ty,.input⟩] := r.arguments | none
  guard (ty == boolTy && r.result == .scalar intTy && r.properties.isEmpty)
  let .plpgsql (.declared [.scalar d] (.handled _
    (.assign _ (.fieldSelect (.call [callee] _) field) _) (.last _ (.returnValue (.literal (.int a)) _))
    (.returnValue (.literal (.int b)) _)) _) := r.body | none
  guard (a ≤ 2147483647 && b ≤ 2147483647 && d.name != arg && [arg,d.name,callee,field].all StackCalls.localOK)
  return ⟨callee,arg,d.name,field,a,b⟩

def outputs? (target : Routine) (p : Plan) : Option Nat := do
  let [⟨some arg,ty,.input⟩,⟨some a,first,.output⟩,⟨some b,second,.output⟩] := target.arguments | none
  guard (RoutineContract.headerSupported target && target.name == p.callee && target.schema == some "public" &&
    target.properties.isEmpty && target.defaults.isEmpty && [arg,a,b].Nodup && [arg,a,b].all StackCalls.localOK &&
    ty == boolTy && first == intTy && second == intTy && target.result == .scalar ⟨.named none "record",[]⟩)
  let .plpgsql (.branch (.column none x none) (.raiseMessage .exception msg [] .done) .done
    (.assign f (.literal (.int n)) (.assign g (.literal (.int m)) (.returnVoid .done)))) := target.body | none
  guard (arg == x && f == a && g == b && StackCalls.plain msg && n ≤ 2147483647 && m ≤ 2147483647)
  if p.field == a then return n
  if p.field == b then return m
  none

def decode? (r : Routine) (p : Plan) (schema : String) : Option (Option Bool × Nat) := do
  let ([v],[_,target]) ← StackCalls.definitions? r schema | none
  let flag : Option Bool ← (Lean.fromJson? v).toOption
  return (flag,← outputs? target p)

structure Entry (r : Routine) (schema : String) where
  site : SuppliedResolution.OpenCall r
  plan : Plan
  projected : project? r = some plan
  same : plan.callee = site.plan.name
  exactBody : (r.body == .plpgsql plan.body) = true
  flag : Option Bool
  field : Nat
  resolved : decode? r plan schema = some (flag,field)

def check? (r : Routine) (schema : String) : Option (Entry r schema) := do
  let site ← SuppliedResolution.openCall? r
  match h : project? r with
  | none => none
  | some p =>
    if same : p.callee = site.plan.name then
      if body : (r.body == .plpgsql p.body) = true then
        match hit : decode? r p schema with
        | some (flag,v) => return ⟨site,p,h,same,body,flag,v,hit⟩
        | none => none
    none

def conditions := [
  "The supplied public definitions are installed in PostgreSQL 16.15. The search path, permissions, visible overloads and stock operators resolve the call as shown. No hooks or other errors intervene."]

def Entry.report (e : Entry r schema) : Json :=
  let raised := e.flag == some true
  Json.mkObj [("callee",toJson e.plan.callee),("caught",if raised then "P0001" else Json.null),
    ("selected",if raised then Json.null else toJson e.field),
    ("value",toJson (if raised then e.plan.fallback else e.plan.normal))]

end SQLean.PLpgSQL.HandledField
