import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.SuppliedResolution

/-! Conditional first-use rules for schema operations and lookups in
installed routines. The observed before and after states are premises of
a call, never defaults for an unbound routine. -/
namespace SQLean.PLpgSQL.EntryFacts
open Advanced
open Lean (Json toJson)

structure View where
  name : Name
  column : Name
  value : Nat
  populated : Bool

def views? : PLProgram → Option (List View)
  | .done => some []
  | .sqlStatement (.materialization (.create true false none n [] q data)) rest => do
    let .select s := q.body | none
    let [.expression (.literal (.int v)) (some c)] := s.items | none
    guard (TableNamespace.idOK n && TableNamespace.idOK c && v ≤ 2147483647 &&
      q == ({body := .select {items := [.expression (.literal (.int v)) (some c)]}} : Advanced.Query))
    return ⟨n,c,v,data⟩ :: (← views? rest)
  | _ => none

def conflict (occupied : List Name) : List View → Option Name
  | [] => none
  | v::vs => if occupied.contains v.name then some v.name else conflict (v.name::occupied) vs

theorem conflict_first {occupied : List Name} (v : View) (vs : List View) (h : v.name ∈ occupied) :
    conflict occupied (v::vs) = some v.name := by
  simp [conflict,h]

theorem conflict_iff (xs : List View) (occupied : List Name) :
    conflict occupied xs = none ↔
      (xs.map View.name).Nodup ∧ ∀ n ∈ xs.map View.name, n ∉ occupied := by
  induction xs generalizing occupied with
  | nil => simp [conflict]
  | cons v vs ih =>
    simp only [conflict]
    split
    · simp_all
    · rw [ih]
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.contains_iff_mem] at *
      grind

inductive Plan where
  | views (items : List View)
  | comment (name : Name) (text : Option String) (result : Nat)
  | rewrite
  | strictNull
  | duplicateExtension (name : Name) (version : String)
  | protectedCall (name : Name) (normal caught : Nat)
  | fullJoin (left right key : Name)
  | namedCall (name arg : Name) (value : Nat)
  | xpath

private def returned (alias key : Name) : List Advanced.SelectItem :=
  [.expression (.cast (.column (some alias) "tableoid" none) ⟨.named none "regclass",[]⟩),
   .expression (.column (some alias) key none)]

private def fullJoin? (r : Routine) (b : PLProgram) : Option Plan := do
  let .returnRows q .done := b | none
  let .select sel := q.body | none
  let some (.join .full (.table l (some x) [] none) (.table m (some y) [] none) (.using [k])) := sel.source | none
  let oid : DataType := ⟨.named none "regclass",[]⟩
  let types : List DataType := [oid,⟨.int,[]⟩,oid,⟨.int,[]⟩]
  let names ← r.arguments.mapM (·.name)
  guard (r.properties.isEmpty && r.result == .setOf ⟨.named none "record",[]⟩ &&
    r.arguments == (names.zip types).map (fun (n,t) => ⟨some n,t,.output⟩) && names.length == 4 &&
    (names ++ [x,y,k]).eraseDups.length == 7 && !names.contains "tableoid" && k != "tableoid" &&
    [l,m,x,y,k].all TableNamespace.idOK && l != m && !InitialCatalog.relationNames.contains l &&
    !InitialCatalog.relationNames.contains m &&
    q == ({body := .select {items := returned x k ++ returned y k,source := sel.source}, orderBy := [{expr := .literal (.int 2)}, {expr := .literal (.int 4)}]} : Advanced.Query))
  return .fullJoin l m k

private def classify? (r : Routine) (reason : String) : Option Plan := do
  let .plpgsql b := r.body | none
  guard (r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.defaults.isEmpty)
  if reason == "plpgsql_install_inventory" then
    let .sqlStatement (.extension ⟨n,.create false [.version v]⟩) _ := b | none
    guard (TableNamespace.idOK n && !v.isEmpty && r.properties.isEmpty &&
      r.arguments.length == 1 && r.arguments.all (fun a => a.mode == .input && a.type == ⟨.int,[]⟩))
    return .duplicateExtension n v
  guard (r.schema.all (· == "public"))
  if reason == "routine_signature" then
    if (Initial.observesRewrite r b).isSome then return .rewrite
    return ← fullJoin? r b
  if reason == "routine_property" && (Initial.strictBackend r b).isSome then return .strictNull
  if reason == "object_address.catalog" then
    guard ((Initial.lexicalRoutine r b).isSome)
    let .declared [.scalar d] (.assign _ (.binary .mul _ (.literal (.int m)))
      (.routineComment c _)) .done := b | none
    let some (.literal (.int i)) := d.initializer | none
    return .comment r.name c.value (i*m)
  if reason == "nonvolatile_function_body" then
    let .handled [] (.perform (.call [n] []) (.raiseMessage .warning msg []
      (.returnValue (.literal (.int yes)) .done)))
      (.last [.others] (.returnValue (.literal (.int no)) .done)) .done := b | none
    guard (r.properties == [.volatility "immutable"] && r.arguments == [⟨none,⟨.int,[]⟩,.input⟩] &&
      r.result == .scalar ⟨.int,[]⟩ && n != r.name && !msg.contains '%' &&
      yes ≤ 2147483647 && no ≤ 2147483647 && TableNamespace.idOK n)
    return .protectedCall n yes no
  guard (reason == "materialization.catalog" && r.arguments.isEmpty &&
    r.properties.isEmpty && r.result == .voidFunction)
  let items ← views? b
  guard (!items.isEmpty)
  return .views items

private def inline? (b : PLProgram) (reason : String) : Option Plan := do
  if reason == "plpgsql_local_type" && (Initial.xpathText b).isSome then return .xpath
  guard (reason == "named_function_signature")
  let .declared [.scalar d] (.selectInto [.namedCall [n] [.named key (.literal (.int v)) _]]
    false [dest] none (.raiseMessage .info msg [.column none x none] .done)) .done := b | none
  guard (d == ({name := dest,type := ⟨.int,[]⟩} : PLLocalDecl) && x == dest && v ≤ 2147483647 &&
    TableNamespace.idOK n && formatSlots msg.toList == 1)
  return .namedCall n key v

def source? (stmt : Statement) (reason : String) : Option Plan :=
  match stmt with
  | .routine r => classify? r reason
  | .doBlock b => inline? b reason
  | _ => none

structure Evidence (stmt : Statement) (reason : String) where
  plan : Plan
  source : source? stmt reason = some plan

def certify (stmt : Statement) (reason : String) : Option (Evidence stmt reason) := do
  let ⟨p,h⟩ ← (source? stmt reason).attach
  return ⟨p,h⟩

def Plan.conditions (p : Plan) := [
  "Execution reaches this body after successful compilation. Use stock PL/pgSQL, casts, operators and settings, sufficient resources and no hooks or concurrent changes.",
  match p with
  | .views _ => "The creation namespace is public. The occupied list gives all existing target relations. No independent row type conflicts or other DDL restrictions apply."
  | .comment .. => "The visible function is this installed definition. The owner flag states effective ownership. Comment storage is writable."
  | .rewrite => "The supplied relfilenodes are the actual observations for the same regclass argument around successful execution of the text argument. A missing row gives NULL."
  | .strictNull => "The strict backend function resolves in pg_catalog. The evaluated argument is SQL NULL."
  | .duplicateExtension .. => "The named extension is already installed. The first CREATE runs before any subsequent installation or update."
  | .protectedCall .. => "The supplied outcome describes the reached zero-argument call. A negative lookup excludes every visible overload and type coercion."
  | .fullJoin .. => "The named tables in public have exactly the listed non-null int4 keys, with duplicates. NULL instead of a list means no visible relation. No inheritance, policies or hidden rows apply."
  | .namedCall .. => "The named argument is int4. The visible overload is the supplied integer identity or no matching function exists."
  | .xpath => "Use the supplied server encoding and stock pg_catalog.xml and xpath functions with XML support."]

def View.fields (v : View) : Json := Json.mkObj [
  ("name",toJson v.name),("column",toJson v.column),("integer",toJson v.value),("populated",toJson v.populated)]

def Plan.report (p : Plan) : Json :=
  let stage := match p with | .xpath | .namedCall .. => "inline-entry" | _ => "function-invocation"
  let make (kind : String) (needs : List String) (fields : List (String × Json)) :=
    Json.mkObj ([("kind",toJson kind),("stage",toJson stage),("invocation","unresolved"),
      ("conditions",toJson p.conditions),("obligations",toJson needs)] ++ fields)
  match p with
  | .views items => make "view-sequence" ["Supply creation authority and the occupied target names in public."]
      [("views",toJson (items.map View.fields))]
  | .comment n text result => make "self-comment" ["Resolve the visible function to this definition and determine ownership."]
      [("name",toJson n),("comment",toJson text),("product",toJson result)]
  | .rewrite => make "rewrite-check" ["Supply the two pg_class observations and the result of executing the text argument."]
      [("field","relfilenode")]
  | .strictNull => make "strict-backend-call" ["Use the stock strict function. A null pid skips backend termination."]
      [("nullResult",.null)]
  | .duplicateExtension n v => make "extension-entry" ["Resolve the extension before any following definitions.",
      "An existing installation fails with 42710. Continuing needs the post-install catalog."]
      [("extension",toJson n),("version",toJson v)]
  | .protectedCall n yes no => make "protected-call" ["Resolve the zero-argument function and supply its outcome.",
      "A missing function enters the OTHERS handler."] [("callee",toJson n),
      ("normal",toJson yes),("caught",toJson no)]
  | .fullJoin l r k => make "full-join-return" ["Resolve both tables in order and supply their visible integer key values and table OIDs."]
      [("left",toJson l),("right",toJson r),("key",toJson k)]
  | .namedCall n arg v => make "named-lookup" ["Supply a closed negative lookup or an installed integer identity overload with that parameter name."]
      [("callee",toJson n),("argument",toJson arg),("integer",toJson v)]
  | .xpath => make "xpath-text" ["Supply the server encoding and the stock XML and XPath implementation."]
      [("selector","text()")]

structure Outcome where
  state : Option String := none
  value : Json := .null
  facts : List (String × Json) := []

def Outcome.fields (o : Outcome) : List (String × Json) := [("entryObservation",Json.mkObj
  ([("sqlstate",toJson o.state),("value",o.value)] ++ o.facts))]

def Outcome.issue (o : Outcome) : Option SelectContract.Diagnostic :=
  o.state.map fun state => ⟨"postgresql." ++ state,"The reached PL/pgSQL operation fails in the supplied context"⟩

private def intList (j : Json) : Option (List Int) := do
  let xs ← (Lean.fromJson? (α := List Int) j).toOption
  guard (xs.length ≤ 32 && xs.all (fun x => -2147483648 ≤ x && x < 2147483648) && toJson xs == j)
  return xs.mergeSort (fun a b => decide (a ≤ b))

/-- The right column of an unmatched left row is null. The remaining
right rows sort after every non-null left key in ORDER BY 2, 4. -/
def joinRows (lhs rhs : Name) (xs ys : List Int) : List Json :=
  let paired := xs.flatMap fun x =>
    let hits := ys.filter (· == x)
    if hits.isEmpty then [Json.arr #[toJson lhs,toJson x,.null,.null]]
    else hits.map fun y => Json.arr #[toJson lhs,toJson x,toJson rhs,toJson y]
  paired ++ (ys.filter (fun y => !xs.contains y)).map fun y => Json.arr #[.null,.null,toJson rhs,toJson y]

theorem join_empty_left (l r : Name) (ys : List Int) :
    joinRows l r [] ys = ys.map (fun y => Json.arr #[.null,.null,toJson r,toJson y]) := by
  have h : ys.filter (fun _ => true) = ys := by
    induction ys <;> simp_all
  simp [joinRows,h]

def changed (before after : Option Nat) : Option Bool := do
  return (← before) != (← after)

theorem no_observation (before : Option Nat) : changed before none = none := by
  cases before <;> rfl

theorem same_heap (n : Nat) : changed (some n) (some n) = some false := by
  simp [changed]

private def only (v : Json) (keys : List String) : Bool :=
  v.getObj?.toOption.any fun fields => fields.toList.length == keys.length &&
    keys.all (fun k => fields.contains k)

def run? (p : Plan) (source : String) : Option Outcome := do
  let doc ← (Json.parse source).toOption
  let j ← (doc.getObjVal? "plpgsqlEntry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("plpgsqlEntry",j)])
  let get (k : String) := (j.getObjVal? k).toOption
  let flag (k : String) := (j.getObjValAs? Bool k).toOption
  let failure := fun code => some ({state := some code} : Outcome)
  match p with
  | .views items =>
    guard (only j ["canCreate","occupied"])
    let taken ← (j.getObjValAs? (List String) "occupied").toOption
    guard (taken.Nodup && taken.all (fun n => items.any (·.name == n)))
    if !(← flag "canCreate") then
      guard taken.isEmpty
      return ← failure "42501"
    if let some target := conflict taken items then
      return {state := some "42P07",facts := [("collision",toJson target)]}
    return {facts := [("created",toJson (items.map View.fields))]}
  | .comment name text product =>
    guard (only j ["visibleSelf","owner"] && (← get "visibleSelf") == toJson name)
    if !(← flag "owner") then return ← failure "42501"
    return {value := toJson product,facts := [("comment",toJson text)]}
  | .rewrite =>
    guard (only j ["before","after","commandSucceeded"] && (← flag "commandSucceeded"))
    let before ← (j.getObjValAs? (Option Nat) "before").toOption
    let after ← (j.getObjValAs? (Option Nat) "after").toOption
    guard (before.all (· < 4294967296) && after.all (· < 4294967296))
    return {value := toJson (changed before after)}
  | .strictNull =>
    guard (j == Json.mkObj [("pid",.null),("stockStrict",.bool true)])
    return {facts := [("operationInvoked",.bool false)]}
  | .duplicateExtension n _ =>
    guard (j == Json.mkObj [("installedExtension",toJson n)])
    return ← failure "42710"
  | .protectedCall name yes no =>
    guard (only j ["callee","outcome"] && (← get "callee") == toJson name)
    let kind ← (j.getObjValAs? String "outcome").toOption
    guard (["missing","completed","division-by-zero"].contains kind)
    return {value := toJson (if kind == "completed" then yes else no), facts := [("caught",toJson (kind != "completed"))]}
  | .namedCall n key v =>
    guard (only j ["callee","parameter","resolution"] && (← get "callee") == toJson n &&
      (← get "parameter") == toJson key)
    match ← get "resolution" with
    | .str "missing" => return ← failure "42883"
    | .str "int4-identity" => return {value := toJson v}
    | _ => none
  | .xpath =>
    guard (only j ["encoding","stockXml"] && (← flag "stockXml"))
    match ← get "encoding" with
    | .str "UTF8" => return {facts := [("xpathEvaluated",.bool true)]}
    | .str "LATIN1" => return {facts := [("xpathEvaluated",.bool false)]}
    | _ => none
  | .fullJoin l r k =>
    guard (only j ["left","right","key","leftKeys","rightKeys"] && (← get "left") == toJson l &&
      (← get "right") == toJson r && (← get "key") == toJson k)
    let left ← get "leftKeys"
    let right ← get "rightKeys"
    if left == .null then return ← failure "42P01"
    let xs ← intList left
    if right == .null then return ← failure "42P01"
    let ys ← intList right
    return {value := toJson (joinRows l r xs ys)}

structure Execution {stmt reason} (w : Evidence stmt reason) (source : String) where
  result : Outcome
  checked : run? w.plan source = some result

def execute? (w : Evidence stmt reason) (source : String) : Option (Execution w source) := do
  let ⟨out,h⟩ ← (run? w.plan source).attach
  return ⟨out,h⟩

end SQLean.PLpgSQL.EntryFacts
