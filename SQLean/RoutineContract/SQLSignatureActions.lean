import SQLean.InitialCatalog.Routines
import SQLean.RoutineContract.SQLSignature

/-! Conditional checks for quoted SQL functions with application types.
The fresh-cluster refusal, declaration binding and stored SQL body are
separate judgments. The OIDs introduced here are internal witnesses. -/
namespace SQLean.RoutineContract.SQLSignature.Actions
open Advanced LanguageRoutineContract
open Lean (Json toJson)

abbrev Key := Name × Name
def key (slot : Slot) : Key := (slot.ref.schema.getD "public",slot.ref.name)

/-- One nominal completion per judgment. A row is a freestanding
composite type, not a relation available as a SELECT source. -/
inductive Shape where
  | domain
  | row (fields : List (Name × Nat))
  deriving DecidableEq, BEq

inductive Gap where
  | relation (name : Name)
  | sequence (name : Name)
  | routine (name : Name)
  deriving DecidableEq, BEq

def Gap.absent : Gap → Bool
  | .relation n | .sequence n => !InitialCatalog.relationNames.contains n
  | .routine n => !InitialCatalog.routineNames.contains n && !InitialCatalog.catalogNames.contains n

structure Plan where
  shape : Shape
  missing : Option Gap
  deriving DecidableEq, BEq

def appTypes (p : Request source r) :=
  ((p.first :: p.rest).map key).eraseDups

def model (p : Request source r) (shape : Shape) : State :=
  let names := appTypes p
  let extra := (p.header.schema.toList ++ names.map Prod.fst).eraseDups
  let types := names.zipIdx.flatMap fun ((ns,n),i) =>
    let id := 16384+2*i
    let array := (p.first :: p.rest).any fun k => k.ref.array && key k == (ns,n)
    let ids := if array then [id+1] else []
    let base : TypeBinding := ⟨id,ns,n,true,true,ids.head?,some (shape != .domain)⟩
    base :: ids.map fun a => ⟨a,ns,"_" ++ n,true,true,none,some false⟩
  {p.initial with
    schemas := (p.initial.schemas ++ extra).eraseDups
    searchPath := (p.initial.searchPath ++ extra).eraseDups
    createSchemas := [p.header.schema.getD "public"]
    actor := "sqlean_author", superuser := false
    types := p.initial.types ++ types}

private def resolved (s : State) (k : Slot) : Nat :=
  (typeOid s k.ref.written).toOption.getD 0

/-- Check each occurrence and the complete pg_proc signature in one
catalog. In particular, repeated uses of a type share one OID. -/
def binding? (p : Request source r) (s : State) : Option (Binding p s) := do
  match dest : creationNamespace s p.header.schema, sig : signature s p.header with
  | .ok target, .ok (args,result,set) =>
    if present : target ∈ s.schemas then
      if grants : target ∈ s.createSchemas then
        if ok : (p.first :: p.rest).all (fun k => (typeOid s k.ref.written).isOk) then
          have found : ∀ k ∈ p.first :: p.rest, typeOid s k.ref.written = .ok (resolved s k) := by
            intro k mem
            have hit := List.all_eq_true.mp ok k mem
            simp only [resolved]
            cases eq : typeOid s k.ref.written <;> simp [eq,Except.isOk,Except.toBool,Except.toOption] at hit ⊢
          return ⟨target,dest,present,grants,resolved s,found,args,result,set,sig⟩
        else none
      else none
    else none
  | _,_ => none

/-- Resolve the first FROM range before targets and predicates. A single
nonrecursive CTE sees no self binding. A nested FROM has no preceding
lateral inputs. -/
private def range? : Nat → Advanced.Query → Option Name
  | 0,_ => none
  | fuel+1,q => do
    guard (!q.recursive && q.locking.isEmpty)
    if let [c] := q.ctes then return ← range? fuel c.query
    guard q.ctes.isEmpty
    let .select sel := q.body | none
    match sel.source with
    | some (.table n _ _ none) => pure n
    | some (.derived sub ..) | some (.derivedAnonymous sub ..) => range? fuel sub
    | none =>
      let [.expression (.cast (.exists sub) ⟨.text,[]⟩) _] := sel.items | none
      range? fuel sub
    | _ => none

def firstRange? : RoutineBody → Option Name
  | .quoted [.query q] => range? 8 q
  | .quoted [.insert i] => if i.schema.isNone then some i.table else none
  | _ => none

private def index? (r : Routine) : Advanced.Expr → Option Nat
  | .parameter (.numbered i) => if i > 0 && i ≤ r.arguments.length then some (i-1) else none
  | .column none n none => do
    let [(_,i)] := r.arguments.zipIdx.filter (fun (a,_) => a.name == some n) | none
    return i
  | _ => none

private def stock (s : State) (t : DataType) : Option Nat := do
  let n ← (typeOid s t).toOption
  guard ([16,20,23,25,701,1700].contains n && t.modifiers.isEmpty)
  return n

private def atom (s : State) (r : Routine) : Advanced.Expr → Option Nat
  | .literal (.int n) => if n ≤ 2147483647 then some 23 else none
  | .decimal n => if n.length < 256 && n.toList.all (fun c => c.isDigit || c == '.') then some 1700 else none
  | .literal (.bool _) => some 16
  | e => do
    let a ← r.arguments[← index? r e]?
    stock s a.type

private def rowFields (s : State) (r : Routine) (terms : List Advanced.Expr) :
    Option (List (Name × Nat)) := do
  guard (!terms.isEmpty && terms.length ≤ 1600)
  let types ← terms.mapM (atom s r)
  return types.zipIdx.map fun (oid,i) => ("f" ++ toString (i+1),oid)

private def field? (r : Routine) : Advanced.Expr → Option (Nat × Name)
  | .column (some qualifier) field none => do
    guard (qualifier != r.name)
    return (← index? r (.column none qualifier none),field)
  | .fieldSelect e field => do return (← index? r e,field)
  | _ => none

/-- Under a domain-over-int4 completion an input loses its domain for
assignment to int4, and int4 can be cast back to an unconstrained domain.
A composite instead needs the exact selected field or positional row. -/
private def projection? (p : Request source r) : Option Shape := do
  let .quoted [.query ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩] := r.body | none
  let result ← match r.result with
    | .scalar t | .setOf t => some t
    | _ => none
  let terms ← items.mapM fun item => do
    let .expression e _ := item | none
    return e
  let s := model p .domain
  let target ← (typeOid s result).toOption
  let argOid := fun (i : Nat) => do
    let a ← r.arguments[i]?
    (typeOid s a.type).toOption
  if let [term] := terms then
    if let .call ["array_append"] [arr,.cast (.row values) t] := term then
      let input ← r.arguments[← index? r arr]?
      guard (input.type == result && result == (⟨.array t.name,[]⟩ : DataType) &&
        t.modifiers.isEmpty && target ≥ 16384 && (appTypes p).length == 1)
      return .row (← rowFields s r values)
    guard (!(p.first :: p.rest).any (·.ref.array))
    if let .caseExpr (some (.cast x ⟨.text,[]⟩))
        [(.cast y ⟨.text,[]⟩,.literal (.bool _))] (some (.literal (.bool _))) := term then
      guard (target == 16 && (← argOid (← index? r x)) ≥ 16384 && (← argOid (← index? r y)) ≥ 16384)
      return .domain
    let fieldName := fun e => do
      let (i,f) ← field? r e
      guard (exactIdentifier f && (← argOid i) ≥ 16384)
      return f
    -- A single uncast record can supply a named composite result.
    if let .row values := term then
      guard (target ≥ 16384)
      return .row (← rowFields s r values)
    -- The parameter prevents this text concatenation from being a bare
    -- input literal. The final coercion is checked here, its value at call time.
    if let .cast (.concat (.cast (.literal (.text _)) ⟨.text,[]⟩)
          (.cast arg ⟨.text,[]⟩)) t := term then
      guard (t == result && target ≥ 16384 && (← argOid (← index? r arg)) == 23)
      return .domain
    if let .call ["length"] [e] := term then
      guard (target == 23)
      return .row [(← fieldName e,25)]
    if let .concat (.concat x (.literal (.text _))) y := term then
      guard (target == 25)
      return .row ([(← fieldName x,25),(← fieldName y,25)] : List (Name × Nat)).eraseDups
    if let .binary .and (.distinctFrom x y _) (.distinctFrom z w _) := term then
      guard (target == 16)
      let cols ← [x,y,z,w].mapM fieldName
      return .row (cols.eraseDups.map fun name => (name,23))
    if let some (i,f) := field? r term then
      guard (exactIdentifier f && (← argOid i) ≥ 16384)
      -- A SQL function may supply the fields of the result row positionally.
      -- Give both nominal types the same one-column layout, preserving OIDs.
      if target ≥ 16384 then return .row [(f,23)]
      guard ([16,20,23,25].contains target)
      return .row [(f,target)]
    if let .cast (.row values) t := term then
      guard (t == result && target ≥ 16384)
      return .row (← rowFields s r values)
    if let .cast .null t := term then
      guard (t == result)
      return .domain
    if let .isNull e _ := term then
      guard (target == 16 && (index? r e).isSome)
      return .domain
    if let .cast e t := term then
      guard (t == result && target ≥ 16384 && atom s r e == some 23)
      return .domain
    if let some i := index? r term then
      let oid ← argOid i
      guard (oid == target || (oid ≥ 16384 && target == 23))
      return .domain
    guard (atom s r term == some target)
    return .domain
  guard (target ≥ 16384 && !result.name.isArray)
  return .row (← rowFields s r terms)

private def arm? (s : State) (r : Routine) (q : Advanced.Query) :
    Option (List (Name × Nat)) := do
  let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  rowFields s r (← items.mapM fun item => do
    let .expression e _ := item | none
    return e)

/-- Both UNION inputs have the same positional typing. The optional
ORDER BY may only refer to an existing output by ordinal. -/
private def union? (p : Request source r) : Option Shape := do
  let .setOf t := r.result | none
  let .quoted [.query ⟨.set .union _ left right,[],false,order,none,none,[],false⟩] := r.body | none
  let s := model p .domain
  guard (!t.name.isArray && (← (typeOid s t).toOption) ≥ 16384)
  let fields ← arm? s r left
  guard (arm? s r right == some fields)
  guard (order.all fun term => match term.expr,term.direction with
    | .literal (.int n),.basic _ => 0 < n && n ≤ fields.length
    | _,_ => false)
  return .row fields

private def outputRow? (p : Request source r) : Option Shape := do
  let .procedure := r.result | none
  let [⟨_,t,.inout⟩] := r.arguments | none
  let .quoted [.query ⟨.select ⟨[.expression (.row values) _],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩] := r.body | none
  let s := model p .domain
  guard (!t.name.isArray && (← (typeOid s t).toOption) ≥ 16384)
  return .row (← rowFields s r values)

/-- A lone unresolved application call cannot be a direct self-call,
a functional type cast or a field projection on a composite argument.
The domain argument is bound before considering the callee. -/
private def callee? (p : Request source r) : Option Gap := do
  let .quoted [.query ⟨.select ⟨[.expression (.call [fn] [arg]) _],none,none,[],none,false,[]⟩,
      [],false,[],none,offset,[],false⟩] := r.body | none
  guard (offset.all fun x => x matches .literal (.int 0))
  guard (exactIdentifier fn && fn != r.name && !fn.startsWith "_" &&
    !(appTypes p).any (fun k => k.2 == fn))
  let input ← match arg with
    | .pgScalar (.recordStar [owner,n]) [] => do
      guard (owner == r.name)
      index? r (.column none n none)
    | _ => index? r arg
  let a ← r.arguments[input]?
  guard (!a.type.name.isArray && (← (typeOid (model p .domain) a.type).toOption) ≥ 16384)
  return .routine fn

/-- Resolve a stock int4 series before coercing the nextval argument
to regclass. Only simple lowercase, nonnumeric relation names enter. -/
private def sequence? (p : Request source r) : Option Gap := do
  let .quoted [.query ⟨.select ⟨[.expression (.column none field none) _,
      .expression (.call ["nextval"] [.literal (.text n)]) _],
      some (.rangeFunction (.call ["generate_series"] [lo,hi]) (some label) [] false false),
      none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩] := r.body | none
  let s := model p .domain
  guard (label == field && atom s r lo == some 23 && atom s r hi == some 23)
  guard (exactIdentifier n && n.toList.head?.any Char.isLower &&
    n.toList.all fun c => c.isLower || c.isDigit || c == '_')
  return .sequence n

def firstGap? (p : Request source r) : Option Gap :=
  (firstRange? r.body).map Gap.relation <|> callee? p <|> sequence? p

def plan? (p : Request source r) : Option Plan := do
  guard (r.defaults.isEmpty && r.properties.all (fun prop => prop matches .volatility _ | .strict _))
  if let some shape := outputRow? p then return ⟨shape,none⟩
  guard (r.arguments.all (·.mode == .input))
  if let some gap := firstGap? p then
    guard (gap.absent && match gap with
      | .relation n => exactIdentifier n
      | _ => true)
    return ⟨.domain,some gap⟩
  return ⟨← (projection? p <|> union? p),none⟩

def matchesBody (r : Routine) (parsed : PostgresScript.Parsed text) : Bool := Id.run do
  let [item] := parsed.statements | return false
  let some (some command) := PostgresScript.definitionCommand item.ast | return false
  return r.body == .quoted [command] && (StatementContract.rawDefinitionError item.ast).isNone

/-- Evidence for the precise AS literal passed to the built-in validator. -/
structure Analysis (p : Request source r) (a : Plan) (stored : String) where
  literal : PostgresScript.quotedBody? source = some stored
  parsed : PostgresScript.Parsed stored
  reductions : PostgresGrammar.ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none
  linked : matchesBody r parsed = true
  result : plan? p = some a

def Plan.diagnostic (a : Plan) : SelectContract.Diagnostic :=
  match a.missing with
  | some (.routine _) => ⟨"postgresql.42883","The SQL body call has no visible function or type coercion"⟩
  | some (.sequence _) => ⟨"postgresql.42P01","The nextval argument cannot resolve to a visible relation"⟩
  | _ => ⟨"postgresql.42P01","The first SQL body relation is absent from the supplied visible relation inventory"⟩

def analyze? (p : Request source r) (a : Plan) (text : String) : Option (Analysis p a text) := do
  if lit : PostgresScript.quotedBody? source = some text then
    let parsed ← (PostgresScript.parse text).toOption
    if red : PostgresGrammar.ReductionErrors.first parsed.grammar.lexical.pieces parsed.grammar.fragmentTree = none then
      if linked : matchesBody r parsed then
        if ok : plan? p = some a then return ⟨lit,parsed,red,linked,ok⟩
        else none
      else none
    else none
  else none

def Accept (p : Request source r) (a : Plan) (text : String) : Prop :=
  Nonempty (Analysis p a text) ∧ a.missing = none

def run (p : Request source r) (a : Plan) :=
  checkWithValidator (some (model p a.shape)) p.header [] 1024 (Accept p a) fun text => do
    let some result := analyze? p a text | return none
    if ok : a.missing = none then return some ⟨⟨result⟩,ok⟩
    throw (.invalid a.diagnostic)

inductive Outcome (p : Request source r) (a : Plan) where
  | registered (clear : a.missing = none)
      (cert : Registered (some (model p a.shape)) p.header (Accept p a))
      (ok : run p a = .ok cert)
      (stored : Accept p a cert.certificate.row.source)
  | rejected (gap : Gap) (missing : a.missing = some gap)
      (first : firstGap? p = some gap)
      (absent : gap.absent = true)
      (bad : run p a = .error (.invalid a.diagnostic))

theorem Outcome.rejection_excludes (p : Request source r) (a : Plan)
    (bad : run p a = .error (.invalid a.diagnostic)) : ¬ ∃ cert, run p a = .ok cert := by
  rintro ⟨cert,ok⟩
  rw [bad] at ok
  contradiction

structure Decision (p : Request source r) where
  plan : Plan
  selected : plan? p = some plan
  bound : Binding p (model p plan.shape)
  enabled : (model p plan.shape).checkFunctionBodies = true
  outcome : Outcome p plan

/-- Every installed pg_proc signature agrees exactly with the header
binding. The stock rejection cannot also hold in this completion. -/
theorem Decision.registered_signature {p : Request source r} (d : Decision p)
    (cert : Registered (some (model p d.plan.shape)) p.header (Accept p d.plan)) :
    (cert.certificate.row.args,cert.certificate.row.result,cert.certificate.row.setResult) =
      (d.bound.inputs,d.bound.result,d.bound.set) := by
  have eq := congrArg (fun s => signature s p.header) (Option.some.inj cert.supplied)
  exact Except.ok.inj (cert.certificate.types.symm.trans (eq.symm.trans d.bound.resolved))

theorem Decision.not_initial {p : Request source r} (d : Decision p) :
    model p d.plan.shape ≠ p.initial := by
  intro h
  have binding := d.bound
  rw [h] at binding
  exact p.freshUnbound ⟨binding⟩

def check? (p : Request source r) : Option (Decision p) := do
  match selected : plan? p with
  | none => none
  | some a =>
    let b ← binding? p (model p a.shape)
    if enabled : (model p a.shape).checkFunctionBodies = true then
      match status : run p a, gap : a.missing with
      | .ok cert, none =>
        let analysis ← analyze? p a cert.certificate.row.source
        return ⟨a,selected,b,enabled,.registered gap cert status ⟨⟨analysis⟩,gap⟩⟩
      | .error (.invalid d), some n =>
        if same : d = a.diagnostic then
          if first : firstGap? p = some n then
            if absent : n.absent = true then
              return ⟨a,selected,b,enabled,.rejected n gap first absent (same ▸ status)⟩
            else none
          else none
        else none
      | _,_ => none
    else none

def conditions := [
  "Use the displayed application type descriptors, stock PostgreSQL 16.15 objects, default collations and an ordinary role with schema CREATE, language and type usage. Each nominal identity denotes one fresh type with a distinct OID.",
  "The effective search path is pg_catalog, public and the listed application schemas in order. No application relations or competing routines are visible. OR REPLACE takes the insertion branch.",
  "The stock SQL validator runs with check_function_bodies enabled. This judgment checks registration in that completion only. Invocation and other type or relation inventories require separate evidence."]

def Decision.report {p : Request source r} (d : Decision p) : Json :=
  let layout := match d.plan.shape with
    | .domain => Json.mkObj [("kind","domain"),("baseOid",toJson 23),("constraints",Json.arr #[])]
    | .row fields => Json.mkObj [("kind","composite"),("fields",toJson (fields.map fun (n,t) =>
        Json.mkObj [("name",n),("oid",toJson t)]))]
  let (missing,description) : (String × Json) × String := match d.plan.missing with
    | none => (("missingRelation",Json.null),"typed-projection")
    | some (.relation n) => (("missingRelation",n),"missing-first-relation")
    | some (.sequence n) => (("missingRelation",n),"missing-regclass")
    | some (.routine n) => (("missingRoutine",n),"missing-callee")
  Json.mkObj [("kind","nominal-sql-validator"),("checkFunctionBodies",toJson true),
    ("schema",d.bound.target),("routine",r.name),("searchPath",toJson (model p d.plan.shape).searchPath),
    ("types",toJson ((appTypes p).map fun (ns,n) => Json.mkObj [("schema",ns),("name",n),("layout",layout)])),
    missing,("resolution",description)]

end SQLean.RoutineContract.SQLSignature.Actions
