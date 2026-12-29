import SQLean.SelectContract.Obligations
import SQLean.SelectContract.RequirementLookup

namespace SQLean.SelectContract.ObligationLookup
open Advanced Obligations
open Lean (Json toJson)

def profileName := "sqlean-pg16-select-obligations-v0.1"

private def written? (site : Site) : (e : Advanced.Expr) → Option {r // Written site e r}
  | .call _ _ => some ⟨_,.positional⟩
  | .namedCall _ _ => some ⟨_,.named⟩
  | _ => none

private def source? : (f : Advanced.From) → Option {r // Source r f}
  | .rangeFunction e _ cols _ ord => do
    let c ← written? (.range cols ord) e
    return ⟨_,.range c.property⟩
  | .functionTable _ (e::_) => do
    let c ← written? .member e
    return ⟨_,.first c.property⟩
  | .join _ l r _ =>
    (source? l).map (fun x => ⟨_,.left x.property⟩) <|>
      (source? r).map fun x => ⟨_,.right x.property⟩
  | _ => none

structure Obligation (q : Advanced.Query) where
  request : Request
  required : Required q request

theorem Obligation.necessary (c : Obligation q) (ok : Analyzed visible q) :
    ∃ candidate, visible candidate ∧ Necessary c.request candidate :=
  Obligations.necessary c.required ok

private def child (step : RequiredCalls.Child (.term a) (.term b))
    (hit : Option {r // Operand r b}) : Option {r // Operand r a} :=
  hit.map fun h => ⟨_,.via step h.property⟩

private def operand? : Nat → (e : Advanced.Expr) → Option {r // Operand r e}
  | 0,_ => none
  | k+1,.cast e _ => child (.mandatory .cast) (operand? k e)
  | k+1,.unary _ e => child (.mandatory .unary) (operand? k e)
  | k+1,.isNull e _ => child (.mandatory .nullTest) (operand? k e)
  | k+1,.aggregate _ e _ => child (.mandatory .aggregate) (operand? k e)
  | k+1,.binary _ a b =>
    child (.mandatory .left) (operand? k a) <|> child (.mandatory .right) (operand? k b)
  | k+1,.inList e args =>
    child (.mandatory .subject) (operand? k e) <|>
      args.attach.findSome? fun c => child (.mandatory (.valueIn c.property)) (operand? k c.val)
  | k+1,.array es =>
    es.attach.findSome? fun c => child (.mandatory (.array c.property)) (operand? k c.val)
  | k+1,e =>
    ((written? .operand e).map fun w => ⟨_,.here w.property⟩) <|>
      (RequiredCalls.operands e).attach.findSome? fun c =>
        child (.argument c.property) (operand? k c.val)

def check? (q : Advanced.Query) (rangeSite : Bool) : Option (Obligation q) := do
  match shape : q.body with
  | .select core =>
    if !rangeSite then
      if let some hit := core.items.attach.findSome? (fun
        | ⟨.expression e _,mem⟩ => do
          if let some c := written? .target e then
            return Obligation.mk c.val (.target shape mem c.property)
          let c ← operand? 256 e
          return Obligation.mk c.val (.nested shape mem c.property)
        | _ => none) then return hit
      match clause : core.whereClause with
      | some e =>
        if let some c := operand? 256 e then return ⟨c.val,.predicate shape clause c.property⟩
      | none => pure ()
    match source : core.source with
    | some f =>
      let c ← source? f
      return ⟨c.val,.source shape source c.property⟩
    | none => none
  | _ => none

private def argument (a : CallArgument) : Json :=
  let k := match input a.expression with
    | .boolean => "bool" | .int4 => "int4" | .int8 => "int8" | .numeric => "numeric"
    | .string => "unknown-string" | .nullValue => "unknown-null" | .pending => "unresolved"
  Json.mkObj [("name",toJson a.name?),("input",toJson k)]

def Obligation.json (c : Obligation q) : Json :=
  let r := c.request
  let range := match r.site with
    | .range names ord => [("columnAliases",toJson names),("withOrdinality",toJson ord)]
    | _ => []
  let site := match r.site with
    | .target => "target" | .operand => "operand" | .range .. => "range" | .member => "function-table-member"
  let kinds := (alternatives r).map fun
    | .routine => "routine" | .conversion => "type-conversion" | .projection => "field-projection"
  let remaining := ["visible-binding","argument-coercions","result-type"] ++
    (if r.site == .target || r.site == .operand then [] else ["range-descriptor"]) ++ ["enclosing-query"]
  Json.mkObj ([("kind",toJson "select-application"),("status",toJson "conditional"),
    ("stage",toJson "catalog-check"),("profile",toJson profileName),("site",toJson site),
    ("path",toJson r.path),("actualArity",toJson r.arguments.length),
    ("arguments",toJson (r.arguments.map argument)),("formalNames",toJson (labels r)),
    ("bindingAlternatives",toJson kinds),("minimumResultFields",toJson (minimum r.site)),
    ("obligations",toJson remaining)] ++ range)

private def tuples? : (items : List Advanced.SelectItem) → Option {cols // Tuples items cols}
  | [] => some ⟨_,.nil⟩
  | .expression (.cast (.literal (.text raw)) ⟨.named ns "tid",[]⟩) alias :: rest => do
    guard (alias.all TableNamespace.idOK)
    if valid : (ns = none ∨ ns = some "pg_catalog") ∧ tupleId raw = true then
      let tail ← tuples? rest
      return ⟨_,.cons (.literal valid.1 valid.2) tail.property⟩
    none
  | _ => none

private def int4 : Advanced.Expr → Bool
  | .literal (.int n) => n ≥ 0 && n ≤ 2147483647
  | _ => false

structure Exact (path : List Name) (args : List Advanced.Expr) where
  signature : InitialCatalog.FunctionInventory.Signature
  name : builtinName path = some signature.name
  unique : InitialCatalog.Functions.candidates signature.name args.length = [signature]
  simple : signature.variadicText = false ∧ signature.outputs = []

private def exact? (path : List Name) (args : List Advanced.Expr) : Option (Exact path args) := do
  match name : builtinName path with
  | some n =>
    match hit : InitialCatalog.Functions.candidates n args.length with
    | [p] =>
      if valid : n = p.name ∧ p.variadicText = false ∧ p.outputs = [] then
        return ⟨p,by rw [← valid.1]; exact name,by rw [← valid.1]; exact hit,valid.2⟩
      none
    | _ => none
  | _ => none

inductive Projection : Advanced.Query → List OutputColumn → Option Nat → Prop where
  | tuples (bounded : items ≠ [] ∧ items.length ≤ 1664) (proof : Tuples items cols) :
      Projection ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ cols none
  | namespaceOid (c : Exact path []) (stock : ns = none ∨ ns = some "pg_catalog")
      (signature : c.signature.inputs = [] ∧ c.signature.result = 26) :
      Projection ⟨.select ⟨[.expression (.cast (.call path []) ⟨.named ns "regnamespace",[]⟩) alias],
        none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩
        [StockCalls.field (alias.getD c.signature.name) (.catalogAtom .regnamespace)] (some c.signature.oid)
  | relationOid (c : Exact path (.cast (.literal (.text raw)) ⟨.named ns "regclass",[]⟩ :: rest))
      (stock : ns = none ∨ ns = some "pg_catalog")
      (bound : raw ∈ InitialCatalog.relationNames)
      (signature : c.signature.inputs = 26 :: List.replicate rest.length 23 ∧ rest.all int4 = true)
      (output : InitialCatalog.FunctionInventory.scalar c.signature.result = some ty) :
      Projection ⟨.select ⟨[.expression (.call path (.cast (.literal (.text raw))
        ⟨.named ns "regclass",[]⟩ :: rest)) alias],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ [StockCalls.field (alias.getD c.signature.name) ty]
        (some c.signature.oid)

structure Projected (q : Advanced.Query) where
  columns : List OutputColumn
  procedure : Option Nat
  valid : Projection q columns procedure

def project? : (q : Advanced.Query) → Option (Projected q)
  | ⟨.select ⟨[.expression (.cast (.call path []) ⟨.named ns "regnamespace",[]⟩) alias],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    guard (alias.all TableNamespace.idOK)
    let c ← exact? path []
    if valid : (ns = none ∨ ns = some "pg_catalog") ∧ c.signature.inputs = [] ∧ c.signature.result = 26 then
      return ⟨_,_,.namespaceOid c valid.1 valid.2⟩
    none
  | ⟨.select ⟨[.expression (.call path (.cast (.literal (.text raw))
      ⟨.named ns "regclass",[]⟩ :: rest)) alias],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => do
    guard (alias.all TableNamespace.idOK && NominalContract.simpleIdentifier raw)
    let c ← exact? path (.cast (.literal (.text raw)) ⟨.named ns "regclass",[]⟩ :: rest)
    if valid : (ns = none ∨ ns = some "pg_catalog") ∧ raw ∈ InitialCatalog.relationNames ∧
        c.signature.inputs = 26 :: List.replicate rest.length 23 ∧ rest.all int4 = true then
      match ty : InitialCatalog.FunctionInventory.scalar c.signature.result with
      | some _ => return ⟨_,_,.relationOid c valid.1 valid.2.1 valid.2.2 ty⟩
      | none => none
    else none
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    if bound : items ≠ [] ∧ items.length ≤ 1664 then
      let c ← tuples? items
      return ⟨_,_,.tuples bound c.property⟩
    none
  | _ => none

def conditions := [
  "The named type, operator, cast and input functions resolve to their unmodified PostgreSQL 16.15 declarations. The stock relation names in regclass literals are visible.",
  "The selected pg_catalog signature is unique at the written arity. No competing function, conversion, temporary type or hook participates. Execution, object contents and privileges are external."]

end SQLean.SelectContract.ObligationLookup
