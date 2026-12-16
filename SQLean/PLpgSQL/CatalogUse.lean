import SQLean.PLpgSQL.CatalogInvocation
import SQLean.PLpgSQL.RuntimeSQL

/-!
First-use rules with explicit call-site metadata. Function signatures remain
opaque except for their catalogued input/output and execute privileges. The
lowered body certifies static typing only. It neither runs nor models the
effect or value of a called function, a sequence, or a dynamic command.
-/
namespace SQLean.PLpgSQL.CatalogUse
open Advanced SelectContract

abbrev State := LanguageRoutineContract.State

structure Callable where
  oid : Nat
  schema : Name
  name : Name
  args : List Nat
  result : Nat
  execute : Bool
  deriving Lean.FromJson, Lean.ToJson

structure Sequence where
  oid : Nat
  schema : Name
  name : Name
  usage : Bool
  deriving Lean.FromJson, Lean.ToJson

structure Inputs where
  functions : List Callable
  sequences : List Sequence
  relationArgument : Option String
  deriving Lean.FromJson, Lean.ToJson

private def decode (source : String) : Option Inputs := do
  let doc ← (Lean.Json.parse source).toOption
  let raw ← (doc.getObjVal? "plpgsqlInvocationBindings").toOption
  let facts : Inputs ← (Lean.fromJson? raw).toOption
  guard (Lean.toJson facts == raw)
  return facts

/-- An exact visible function, with no competing candidate. Defaults,
variadics, output parameters and set-returning functions are excluded by
the supplied pg_proc projection. -/
private def callable (s : State) (facts : Inputs) (r : Routine) (name : Name)
    (args : List Nat) (result : Nat) : Bool := Id.run do
  unless name != r.name && s.closedRoutines.contains name do return false
  let [p] := facts.functions.filter (·.name == name) | return false
  return p.oid ≥ 16384 && p.schema == "public" && p.args == args && p.result == result &&
    p.execute && s.existing.filter (·.name == name) == [⟨p.schema,name,args⟩] &&
    !s.types.any (·.name == name)

/-- Only type identity matters to a pair forwarded without examining it.
The replacement comparison uses arguments in their original positions and
provides the Boolean result type of the external function. -/
private def negatedCall (s : State) (facts : Inputs) (r : Routine) (block : PLProgram) : Option Routine := do
  let [a,b] := r.arguments | none
  let .scalar t := r.result | none
  guard (a.type == b.type && a.type.modifiers.isEmpty && (LanguageRoutineContract.typeOid s t).toOption == some 16)
  let oid ← (LanguageRoutineContract.typeOid s a.type).toOption
  guard (s.types.any fun t => t.oid == oid && t.schema == "public" && t.composite == some false)
  let .returnValue (.unary .not (.call [name] [x,y])) .done := block | none
  guard (x == .parameter (.numbered 1) && y == .parameter (.numbered 2) && callable s facts r name [oid,oid] 16)
  return {r with
    arguments := [⟨a.name,⟨.int,[]⟩,.input⟩,⟨b.name,⟨.int,[]⟩,.input⟩],
    body := .plpgsql (.returnValue (.unary .not (.binary .eq x y)) .done)}

private def textCall (s : State) (facts : Inputs) (r : Routine) (block : PLProgram) : Option Routine := do
  let .returnRows q .done := block | none
  let .select sel := q.body | none
  let .expression (.call [name] [x]) alias :: rest := sel.items | none
  let .cast (.column (some _) _ none) ⟨.text,[]⟩ := x | none
  guard (callable s facts r name [25] 25 && sel.source.any (fun src => src matches .rangeFunction ..) &&
    q.ctes.isEmpty && q.orderBy.isEmpty && sel.distinctOn.isEmpty && sel.groupBy.isEmpty && !sel.distinct)
  let projected := {sel with items := .expression x alias :: rest}
  return {r with body := .plpgsql (.returnRows {q with body := .select projected} .done)}

private def sequenceCall (s : State) (facts : Inputs) (r : Routine) (block : PLProgram) : Option Routine := do
  let .forRange none idx false first last none (.returnNext (.row [x,.call ["nextval"]
    [.literal (.text name)]]) .done) .done := block | none
  let [seq] := facts.sequences.filter (·.name == name) | none
  let visible ← s.visibleRelations
  let schema ← s.searchPath.find? (fun ns => visible.contains (ns,name))
  guard (RuntimeSQL.simpleIdentifier name && seq.schema == schema && seq.oid ≥ 16384 && seq.usage &&
    r.properties.isEmpty && r.name != "nextval" && x == .column none idx none &&
    s.closedRoutines.contains "nextval" && s.existing.filter (·.name == "nextval") == [⟨"pg_catalog","nextval",[2205]⟩])
  let wide := Advanced.Expr.cast (.literal (.int 0)) ⟨.bigInt,[]⟩
  let body := PLProgram.returnNext (.row [x,wide]) .done
  return {r with body := .plpgsql (.forRange none idx false first last none body .done)}

/-- Expand two int4 attributes from a known named row literal. Require the
ordered live descriptor and reject shadowed type names or a conflicting
derived-table alias. -/
private def expand (s : State) (name : Name) (cols : List (Name × Nat)) (q : Advanced.Query) : Option Advanced.Query := do
  let [(a,23),(b,23)] := cols | none
  let .select outer := q.body | none
  let some (.derived inner alias [] false) := outer.source | none
  let .select sel := inner.body | none
  let [.expression (.cast (.row [.literal (.int x),.literal (.int y)]) t) none] := sel.items | none
  let star := Advanced.Expr.pgScalar .expressionStar [.column none "row" none]
  let ty ← (LanguageRoutineContract.typeOid s t).toOption
  guard (t == ⟨.named none name,[]⟩ && alias != "row" && x ≤ 2147483647 && y ≤ 2147483647 &&
    s.declarationRelations.any (fun rel => rel.rowType == ty && rel.columns == cols) &&
    inner == {body := .select {items := sel.items}} &&
    q == {body := .select {items := [.expression star none],source := outer.source}})
  return {body := .select {items := [.expression (.literal (.int x)) (some a),
    .expression (.literal (.int y)) (some b)]}}

private def destination : PLDestination → Bool
  | .discard => true
  | .into _ names => names.all (fun n => !n.startsWith "$")
  | _ => false

/-- No assignment to the anonymous input is permitted. Every runtime SQL
command is re-parsed at exactly the supplied relation-name argument. -/
private def specialize (s : State) (name : Name) (cols : List (Name × Nat)) :
    Nat → PLProgram → Option PLProgram
  | 0,_ => none
  | fuel+1,.executeSQL (.runtime e) [] dest tail => do
    guard (destination dest)
    return .executeSQL (← RuntimeSQL.command name e) [] dest (← specialize s name cols fuel tail)
  | fuel+1,.executeSQL (.template (.query q)) [] dest tail => do
    guard (destination dest)
    let query := (expand s name cols q).getD q
    return .executeSQL (.template (.query query)) [] dest (← specialize s name cols fuel tail)
  | fuel+1,.raiseMessage .notice msg values tail => do
    return .raiseMessage .notice msg values (← specialize s name cols fuel tail)
  | _,.returnValue e .done => some (.returnValue e .done)
  | _,_ => none

private def dynamic (s : State) (facts : Inputs) (r : Routine) (block : PLProgram) : Option Routine := do
  let name ← facts.relationArgument
  guard (RuntimeSQL.simpleIdentifier name && r.arguments == [⟨none,⟨.varchar,[]⟩,.input⟩])
  let [rel] := s.declarationRelations.filter (·.name == name) | none
  let visible ← s.visibleRelations
  guard (s.searchPath.find? (fun ns => visible.contains (ns,name)) == some rel.schema)
  let .declared ds body .done := block | none
  guard (ds.all fun
    | .scalar d => !d.name.startsWith "$" && d.initializer.isNone
    | .rowType n _ _ | .recordVar n => !n.startsWith "$"
    | _ => false)
  let lowered ← specialize s name rel.columns 32 body
  return {r with body := .plpgsql (.declared ds lowered .done)}

def project (s : State) (facts : Inputs) (r : Routine) (reason : String) : Option Routine := do
  let .plpgsql block := r.body | none
  guard (s.closedTypes && s.checkFunctionBodies && s.temporarySchema.any (fun ns =>
    s.searchPath == [ns,"pg_catalog","public"]) && r.defaults.isEmpty && r.arguments.all (·.mode == .input) &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && (LanguageRoutineContract.typeOid s ⟨.text,[]⟩).toOption == some 25)
  match reason with
  | "routine_signature" => negatedCall s facts r block
  | "function_signature" => textCall s facts r block <|> sequenceCall s facts r block
  | "plpgsql_dynamic_sql" => dynamic s facts r block
  | _ => none

structure Certificate (s : State) (facts : Inputs) (r : Routine) (reason : String)
    (p : Profile) (catalog : Catalog) (caller : Caller) where
  lowered : Routine
  binding : project s facts r reason = some lowered
  checked : RoutineContract.Certificate p catalog lowered caller

private def check (s : State) (facts : Inputs) (r : Routine) (reason : String) (p : Profile)
    (catalog : Catalog) (caller : Caller) (fuel : Nat) : Option (Certificate s facts r reason p catalog caller) := do
  match h : project s facts r reason with
  | none => none
  | some lowered =>
    let cert ← (RoutineContract.check p catalog lowered fuel caller).toOption
    return ⟨lowered,h,cert.down⟩

def decide? (schema : String) (s : State) (r : Routine) (reason : String) (p : Profile)
    (catalog : Catalog) (caller : Caller) (fuel : Nat) : Option (Except Diagnostic String) := do
  let facts ← decode schema
  if reason == "plpgsql_install_inventory" then
    let .plpgsql (.sqlStatement (.extension cmd) _) := r.body | none
    guard (r.properties.isEmpty && r.defaults.isEmpty && r.arguments.all (·.mode == .input))
    let ext ← caller.extensions
    guard (ext.actor == s.actor && ext.superuser == s.superuser && ext.searchPath == s.searchPath &&
      ext.schemas == s.schemas && ext.creationSchema == some s.creationSchema)
    let .error (.invalid issue) := ExtensionContract.check caller.extensions cmd fuel | none
    guard (issue.code == "extension.exists")
    return .error ⟨"postgresql.42710","The first unguarded CREATE EXTENSION names an installed extension."⟩
  let _ ← check s facts r reason p catalog caller fuel
  let condition ← if reason == "plpgsql_dynamic_sql" then do
      let name ← facts.relationArgument
      pure ("The sole non-NULL argument is exactly '" ++ name ++ "'. The generated SQL is checked at this value only. ")
    else pure ""
  return .ok (condition ++ "The supplied callable signatures, sequence identities, privileges and live table descriptors are current. Built-ins use stock resolution. Called routines, sequence effects and dynamic command execution are external.")

end SQLean.PLpgSQL.CatalogUse
