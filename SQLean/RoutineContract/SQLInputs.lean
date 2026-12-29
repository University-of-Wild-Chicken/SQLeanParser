import SQLean.RoutineContract.InitialExecution
import SQLean.LanguageRoutineContract.Json

/-! SQL defaults, regclass inputs and procedure-call slots. A regclass
literal binds a relation at definition time. Only execution of nextval
will test sequence kind, privileges, current value and bounds. -/
namespace SQLean.RoutineContract.SQLInputs
open Advanced SelectContract
open Lean (Json toJson)

private def ordinary (r : Routine) : Bool :=
  headerSupported r && r.properties.isEmpty && r.schema.all (· == "public") &&
  !r.replace && !hasPolySignature r

private def key (s : String) : Bool :=
  exactIdentifier s && s.toList.head?.any (fun c => c.isLower || c == '_') &&
    s.toList.all (fun c => c.isLower || c.isDigit || c == '_')

private def integer (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 9 && s.toList.all Char.isDigit

private def pair (s : String) : Bool := Id.run do
  unless s.startsWith "(" && s.endsWith ")" do return false
  let [x,y] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  return integer x && integer y

inductive Plan where
  | relation (name : Name) (isDefault : Bool)
  | composite (name field : Name)
  | procedure (name : Name) (slots : List (List Nat)) (inoutPositions : List Nat)

private def procedure? (r : Routine) : Option Plan := do
  let .quotedCommands (cmd :: cmds) := r.body | none
  let .procedureCall first := cmd | none
  guard (r.result == .procedure && r.defaults.isEmpty && !r.arguments.isEmpty &&
    r.arguments.all (fun a => (a.mode == .input || a.mode == .inout) && a.name.isSome) &&
    first.name != r.name && first.schema.isNone &&
    (InitialCatalog.QueryLookup.callFailure [first.name] first.arguments false matches some (.noRoutine _)))
  let slot := fun (e : Advanced.Expr) => do
    match e with
    | .parameter (.numbered n) => guard (n > 0 && n ≤ r.arguments.length); return n
    | .column none n none =>
      let [(_,i)] := r.arguments.zipIdx.filter (fun a => a.1.name == some n) | none
      return i + 1
    | _ => none
  let calls ← (cmd :: cmds).mapM fun c => do
    let .procedureCall call := c | none
    guard (call.name == first.name && call.schema.isNone && !call.variadic &&
      call.namedArguments.isEmpty && call.modifier == .ordinary && call.orderBy.isEmpty)
    call.arguments.mapM slot
  return .procedure first.name calls (r.arguments.zipIdx.filterMap fun (a,i) =>
    if a.mode == .inout then some (i+1) else none)

def plan? (r : Routine) : Option Plan := do
  guard (ordinary r)
  if r.result == .procedure then return ← procedure? r
  let .scalar ret := r.result | none
  guard (routineType ret == some .int32)
  if let .directReturn (.call ["nextval"] [.literal (.text n)]) := r.body then
    guard (r.arguments.isEmpty && r.defaults.isEmpty && key n)
    return .relation n false
  let [a] := r.arguments | none
  guard (a.mode == .input && routineType a.type == some .int32)
  let .quoted [.query ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩] := r.body | none
  match e with
  | .column none name none => guard (a.name == some name)
  | .parameter (.numbered 1) => pure ()
  | _ => none
  match r.defaults with
  | [(0,.call ["nextval"] [.literal (.text n)])] =>
    guard (key n)
    return .relation n true
  | [(0,.fieldSelect (.cast (.literal (.text value)) ⟨.named none n,[]⟩) field)] =>
    guard (pair value && exactIdentifier n && exactIdentifier field && !InitialCatalog.catalogNames.contains n)
    return .composite n field
  | _ => none

structure Request (r : Routine) where
  plan : Plan
  selected : plan? r = some plan

def request? (r : Routine) : Option (Request r) := do
  match selected : plan? r with
  | some p => return ⟨p,selected⟩
  | none => none

def Plan.detail : Plan → String × Json × List String
  | .relation n d => ("regclass-input",Json.mkObj [("name",toJson n),("default",toJson d)],
      ["visibleRelations","stock-nextval","int8-to-int4-assignment"])
  | .composite n field => ("composite-default",Json.mkObj [("name",toJson n),("field",toJson field)],
      ["two-integer-fields","row-input","default-assignment"])
  | .procedure n calls positions => ("procedure-inputs",Json.mkObj [("name",toJson n),
      ("inputSlots",toJson calls),("inoutPositions",toJson positions)],
      ["routineRegistry","procedure-overload","out-argument-restrictions"])

def Request.report {r} (req : Request r) : Json :=
  let (kind,detail,needs) := req.plan.detail
  Json.mkObj [("kind",toJson kind),("stage","conditional-sql-body"),("detail",detail),
    ("routine",toJson r.name),("obligations",toJson needs),
    ("conditions",toJson [
      "Use the selected routine's input scope, the effective search path, complete visible bindings and standard coercions. A table list alone supplies no negative evidence for missing types, sequences or overloads.",
      "Only static binding and result conversion are considered. Installation privileges, execution and value-dependent failures remain external."])]

/-- The dependency of nextval's regclass literal is determined at parse
analysis time. Only the first matching namespace contributes a dependency. -/
def resolveRelation (path : List Name) (rows : List (Name × Name)) (n : Name) : Option Name :=
  path.find? fun ns => rows.contains (ns,n)

theorem resolveRelation_missing :
    resolveRelation path rows n = none ↔ ∀ ns ∈ path, (ns,n) ∉ rows := by
  simp [resolveRelation,List.find?_eq_none]

theorem resolveRelation_first (h : resolveRelation path rows n = some ns) :
    (ns,n) ∈ rows ∧ ∃ earlier later, path = earlier ++ ns :: later ∧
      ∀ other ∈ earlier, (other,n) ∉ rows := by
  refine ⟨List.contains_iff_mem.mp (List.find?_some (p := fun x => rows.contains (x,n)) (l := path) (a := ns) h),?_⟩
  induction path with
  | nil => contradiction
  | cons x xs ih =>
    by_cases present : (x,n) ∈ rows
    · have eq : x = ns := by simpa [resolveRelation,present] using h
      exact ⟨[],xs,by simp [eq]⟩
    · have rest : resolveRelation xs rows n = some ns := by
        simpa [resolveRelation,present] using h
      obtain ⟨a,b,rfl,free⟩ := ih rest
      exact ⟨x :: a,b,rfl,by simpa using And.intro present free⟩

/-- The original public-only profile assumes stock nextval. For a wider
path, require a closed name inventory and the exact regclass signature.
Visible overloads can take precedence for an unknown string literal. -/
def stockNextval (s : LanguageRoutineContract.State) : Bool :=
  let visible := s.existing.filter (fun r => r.name == "nextval" && s.searchPath.contains r.schema)
  let stock : LanguageRoutineContract.Identity := ⟨"pg_catalog","nextval",[2205]⟩
  if s.closedRoutines.contains "nextval" then visible == [stock]
  else s.searchPath == ["pg_catalog","public"] && (visible.isEmpty || visible == [stock])

private def inventory? (schema : String) (n : Name) : Option (Option Name) := do
  let doc ← (Json.parse schema >>= Json.getObj?).toOption
  guard (doc.toList.all (fun kv => ["tables","languageRoutineState"].contains kv.1))
  let some s ← (LanguageRoutineContract.decode schema).toOption | none
  guard (LanguageRoutineContract.legal s && s.checkFunctionBodies && !s.registerSql &&
    s.searchPath.head? == some "pg_catalog" && s.searchPath.all exactIdentifier &&
    s.temporarySchema.isNone && stockNextval s)
  let rows ← s.visibleRelations
  guard (rows.all (fun row => s.searchPath.contains row.1 && exactIdentifier row.2) && decide rows.Nodup)
  return resolveRelation s.searchPath rows n

private def rowAnswer? (cols : List OutputColumn) (field : Name) : Option Bool := do
  guard (!cols.isEmpty && cols.all (·.type.base == .int32) && decide (cols.map OutputColumn.name).Nodup &&
    (cols.length != 2 || cols.any (·.name == field)))
  return cols.length == 2

inductive Resolution (schema : String) (catalog : Catalog) : Plan → Option String → Option Name → Prop where
  | relation (empty : catalog = []) (inventory : inventory? schema n = some resolved)
      (assignment : fieldAssignment? .int64 .int32 = some true) :
      Resolution schema catalog (.relation n d) (if resolved.isSome then none else some "42P01") resolved
  | composite (valid : EnvironmentEvidence .basicV37 catalog [])
      (source : PLpgSQL.tableRow? catalog none n = some fields)
      (layout : rowAnswer? fields f = some ok) :
      Resolution schema catalog (.composite n f) (if ok then none else some "22P02") none

structure Result {r} (req : Request r) (schema : String) (catalog : Catalog) where
  issue : Option String
  boundRelation : Option Name
  derived : Resolution schema catalog req.plan issue boundRelation

def check? {r} (req : Request r) (schema : String) (catalog : Catalog) :
    Option (Result req schema catalog) := do
  match plan : req.plan with
  | .relation n d =>
    if empty : catalog = [] then
      match inventory : inventory? schema n with
      | some _ => return ⟨_,_,plan.symm ▸ Resolution.relation (n := n) (d := d) empty inventory (by decide)⟩
      | none => none
    else none
  | .composite n f =>
    let doc ← (Json.parse schema >>= Json.getObj?).toOption
    guard (doc.toList.all (·.1 == "tables"))
    match source : PLpgSQL.tableRow? catalog none n with
    | some fields =>
      match layout : rowAnswer? fields f with
      | some _ =>
        let env ← (checkEnvironment .basicV37 catalog []).toOption
        return ⟨_,_,plan.symm ▸ Resolution.composite env.down source layout⟩
      | none => none
    | none => none
  | .procedure .. => none

def conditions := [
  "Stock nextval(regclass), ordinary live relation descriptors, unshadowed casts and built-in input functions. Table fields are complete and in physical order.",
  "SQL body and default binding only. No sequence kind, value, privilege, execution or installation outcome follows."]

end SQLean.RoutineContract.SQLInputs
