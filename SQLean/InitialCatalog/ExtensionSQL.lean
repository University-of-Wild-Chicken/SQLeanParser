import SQLean.PostgresScript
import SQLean.InitialCatalog.Creation
import Lean.Data.Json

/-!
Definition-time SQL wrappers whose callees live outside initdb. Derive a
row type and ordered signature obligations independently of availability.
A stock failure and a certificate under supplied bindings are separate.
No shared library, extension or routine body is executed.
-/
namespace SQLean.InitialCatalog.ExtensionSQL
open Advanced RoutineContract
open Lean (Json toJson)

abbrev Fields := List (Name × Nat)

/-- OIDs, including exact order and names of a set-returning record. -/
structure Link where
  schema : Name
  name : Name
  args : List Nat
  result : Nat
  columns : Fields := []
  deriving BEq, DecidableEq, Repr

def Link.json (x : Link) : Json :=
  Json.mkObj [("schema",toJson x.schema),("name",toJson x.name),("args",toJson x.args),
    ("result",toJson x.result),("setResult",toJson (!x.columns.isEmpty)),
    ("columns",toJson (x.columns.map fun (n,t) => Json.mkObj [("name",toJson n),("oid",toJson t)]))]

structure Signature where
  args : List Nat
  parameters : Fields
  results : List Nat
  deriving Repr

def signature? (r : Routine) : Option Signature := do
  guard ((r.schema.all (· == "public") || (r.schema == some "pg_catalog" && r.name == "pg_file_rename")) &&
    TableNamespace.idOK r.name && !routineNames.contains r.name && !catalogNames.contains r.name &&
    r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments.length ≤ 100 && signatureNamesValid r && agreesWithOutputs r &&
    r.arguments.all (fun a => (a.mode == .input || a.mode == .output) && a.name.all TableNamespace.idOK &&
      a.type.modifiers.isEmpty) && (functionBehavior r).isOk &&
    r.properties.all (fun p => p matches .volatility _ | .strict _ | .parallelSafety _))
  let state ← initialRoutineState []
  let (args,result,many) ← (LanguageRoutineContract.signature state (PostgresScript.inlineHeader r)).toOption
  let names := ((inputArgs r).zip args).filterMap fun (a,t) => a.name.map (·,t)
  if !many && (outputArgs r).isEmpty then return ⟨args,names,[result]⟩
  guard (many && result == 2249 && (outputArgs r).length > 1)
  let fields ← (outputArgs r).mapM fun a => (LanguageRoutineContract.typeOid state a.type).toOption
  return ⟨args,names,fields⟩

private def heapFields : Fields :=
  [("lp",21),("lp_off",21),("lp_flags",21),("lp_len",21),("t_xmin",28),("t_xmax",28),
   ("t_field3",23),("t_ctid",27),("t_infomask2",23),("t_infomask",23),("t_hoff",21),
   ("t_bits",25),("t_oid",26)]

private def link? (names : List Name) (args : List Nat) : Option Link := do
  match names, args with
  | ["pg_catalog","pg_file_rename"], [25,25,25] => return ⟨"pg_catalog","pg_file_rename",args,16,[]⟩
  | ["xpath_list"], [25,25,25] => return ⟨"public","xpath_list",args,25,[]⟩
  | ["xpath_nodeset"], [25,25,25,25] => return ⟨"public","xpath_nodeset",args,25,[]⟩
  | ["earth"], [] => return ⟨"public","earth",[],701,[]⟩
  | ["heap_page_items"], [17] => return ⟨"public","heap_page_items",args,2249,heapFields ++ [("t_data",17)]⟩
  | ["heap_page_item_attrs"], [17,2205,16] =>
    return ⟨"public","heap_page_item_attrs",args,2249,heapFields ++ [("t_attrs",1001)]⟩
  | ["tuple_data_split"], [2205,17,23,23,25,16] =>
    -- regclass to oid is a binary-compatible implicit cast (pg_cast).
    return ⟨"public","tuple_data_split",[26,17,23,23,25,16],1001,[]⟩
  | ["pg_freespace"], [2205,20] => return ⟨"public","pg_freespace",args,21,[]⟩
  | _, _ => none

structure Inferred where
  oid : Nat
  requires : List Link := []
  deriving Repr

private def numeric (op : BinOp) (a b : Nat) : Option Nat := do
  if [23,701].contains a && [23,701].contains b && (a == 701 || b == 701) then
    if op == .lt || op == .gt then return 16
    if op == .mul || op == .div then return 701
  if op == .div && a == 20 && b == 20 || op == .sub && a == 20 && b == 23 then return 20
  none

private def scalar? (ns : List Name) (args : List Inferred) : Option Inferred := do
  let ts := args.map (·.oid)
  let needed := args.flatMap (·.requires)
  match ns,ts with
  | ["pi"],[] | ["asin"],[701] | ["sin"],[701] => return ⟨701,needed⟩
  | ["pg_relation_size"],[2205] => return ⟨20,needed⟩
  | _,_ =>
    let target ← link? ns ts
    guard target.columns.isEmpty
    return ⟨target.result,needed ++ [target]⟩

/-- Literal input is restricted to the finite safe float values and text
arguments below. Unsuffixed text literals here have a unique text target.
The search order for names is FROM columns before named SQL inputs. -/
private def expression? (s : Signature) (cols : Fields) : Nat → Advanced.Expr → Option Inferred
  | 0, _ => none
  | fuel+1, e => do
    let eval := expression? s cols fuel
    match e with
    | .parameter (.numbered n) =>
      guard (n > 0)
      return ⟨← s.args[n-1]?,[]⟩
    | .column none n none => return ⟨← (cols.lookup n <|> s.parameters.lookup n),[]⟩
    | .literal (.int i) => guard (i ≤ 2147483647); return ⟨23,[]⟩
    | .literal (.bool _) => return ⟨16,[]⟩
    | .literal (.text v) => guard (["",",","block_size"].contains v); return ⟨25,[]⟩
    | .cast .null ⟨.named (some "pg_catalog") "text",[]⟩ => return ⟨25,[]⟩
    | .cast (.literal (.text t)) ⟨.named none "float8",[]⟩ =>
      guard (["0","1","2"].contains t)
      return ⟨701,[]⟩
    | .cast (.literal (.int i)) ⟨.named none "float8",[]⟩ =>
      guard (i ≤ 2147483647)
      return ⟨701,[]⟩
    | .cast (.call ["current_setting"] [.literal (.text "block_size")]) ⟨.bigInt,[]⟩ =>
      return ⟨20,[]⟩
    | .call ns xs => scalar? ns (← xs.mapM eval)
    | .binary op a b =>
      let left ← eval a
      let right ← eval b
      return ⟨← numeric op left.oid right.oid,left.requires ++ right.requires⟩
    | .caseExpr none branches (some other) =>
      guard (!branches.isEmpty)
      let needed ← branches.mapM fun (test,result) => do
        let t ← eval test
        let r ← eval result
        guard (t.oid == 16 && r.oid == 701)
        return t.requires ++ r.requires
      let last ← eval other
      guard (last.oid == 701)
      return ⟨701,needed.flatten ++ last.requires⟩
    | _ => none

private def range? (s : Signature) : Option Advanced.From → Option (Fields × List Link)
  | none => some ([],[])
  | some (.rangeFunction (.call ns xs) alias [] false false) => do
    let args ← xs.mapM (expression? s [] 32)
    let ts := args.map (·.oid)
    let before := args.flatMap (·.requires)
    if ns == ["generate_series"] && ts == [23,20] then
      let col ← alias
      return ([(col,20)], before)
    let target ← link? ns ts
    guard (!target.columns.isEmpty)
    return (target.columns, before ++ [target])
  | _ => none

def derive? (s : Signature) : RoutineBody → Option (List Nat × List Link)
  | .directReturn e => do
    let value ← expression? s [] 64 e
    return ([value.oid],value.requires)
  | .quoted [.query q] => do
    let .select stmt := q.body | none
    guard (q == {body := .select {items := stmt.items, source := stmt.source}})
    let (cols,needs) ← range? s stmt.source
    if stmt.items == [.all none none] && !cols.isEmpty then return (cols.map Prod.snd,needs)
    let items ← stmt.items.mapM fun
      | .expression e _ => expression? s cols 64 e
      | _ => none
    return (items.map (·.oid),needs ++ items.flatMap (·.requires))
  | _ => none

private def absent (r : Routine) (s : Signature) (link : Link) :=
  !routineNames.contains link.name && !catalogNames.contains link.name &&
    (link.name != r.name || link.args.length != s.args.length)

/-- A type derivation is conditional on every required routine descriptor,
in its precise search path. The first missing descriptor is a failure under
initdb, including when the new SQL function itself has another arity. -/
structure Contract (r : Routine) where
  signature : Signature
  header : signature? r = some signature
  first : Link
  rest : List Link
  typed : derive? signature r.body = some (signature.results,first::rest)
  unavailable : (first::rest).all (absent r signature) = true

def check? (r : Routine) : Option (Contract r) := do
  match header : signature? r with
  | some s =>
    match typed : derive? s r.body with
    | some (ts,first::rest) =>
      if same : ts = s.results then
        if absent : (first::rest).all (absent r s) then
          return ⟨s,header,first,rest,same ▸ typed,absent⟩
    | _ => none
  | _ => none
  none

def Contract.bindings {r} (c : Contract r) := (c.first::c.rest).eraseDups

def Contract.links {r} (c : Contract r) := toJson (c.bindings.map Link.json)

def Contract.inputs {r} (c : Contract r) :=
  Json.mkObj [("tables",Json.arr #[]),("sqlBodyBindings",c.links)]

def Contract.report {r} (c : Contract r) :=
  [("stage",toJson "sql-body"),("requiredSqlBindings",c.links),
   ("sqlBodyResultOids",toJson c.signature.results)]


theorem Contract.missing_first {r : Routine} (c : Contract r) :
    c.first.name ∉ routineNames ∧ c.first.name ∉ catalogNames ∧
    (c.first.name = r.name → c.first.args.length ≠ c.signature.args.length) := by
  have f := (List.all_eq_true.mp c.unavailable) c.first (by simp)
  simp [absent] at f
  grind

/-- The supplied schema must be exactly the one checked. An empty or
conflicting snapshot never imports a link from these defaults. -/
structure Supplied (r : Routine) (snapshot : Json) where
  contract : Contract r
  supplied : (snapshot == contract.inputs) = true

def bind? (r : Routine) (source : String) : Option (Contract r) := do
  let snapshot ← (Json.parse source).toOption
  guard (snapshot.getObjVal? "sqlBodyBindings").isOk
  let c ← check? r
  if h : snapshot == c.inputs then
    let proof : Supplied r snapshot := ⟨c,h⟩
    return proof.contract
  none

private def textLocal (name : Name) (arg : Advanced.Expr) :=
  PLDeclaration.scalar ⟨name,⟨.named (some "pg_catalog") "text",[]⟩,false,false,some arg⟩
private def schemaValue :=
  Advanced.Expr.call ["pg_catalog","quote_ident"] [.call ["pg_catalog","current_schema"] []]
private def pathValue :=
  Advanced.Expr.call ["pg_catalog","current_setting"] [.literal (.text "search_path")]
private def setPath :=
  Advanced.Expr.call ["pg_catalog","set_config"]
    [.literal (.text "search_path"),.literal (.text "pg_catalog, pg_temp"),.literal (.bool true)]

/-- The only cast between the prelude's catalog calls is the implicit
name-to-text conversion. The native gate checks the signatures and cast
context. These are static results even if current_schema() is NULL. -/
inductive PreludeExpr : Advanced.Expr → Nat → Prop where
  | schema : PreludeExpr (.call ["pg_catalog","current_schema"] []) 19
  | nameText : PreludeExpr e 19 → PreludeExpr e 25
  | quote : PreludeExpr e 25 → PreludeExpr (.call ["pg_catalog","quote_ident"] [e]) 25
  | text : PreludeExpr (.literal (.text str)) 25
  | boolean : PreludeExpr (.literal (.bool val)) 16
  | setting : PreludeExpr key 25 → PreludeExpr (.call ["pg_catalog","current_setting"] [key]) 25
  | localSetting : PreludeExpr key 25 → PreludeExpr val 25 → PreludeExpr flag 16 →
    PreludeExpr (.call ["pg_catalog","set_config"] [key,val,flag]) 25

/-- Index the compiled block by its first catalog-dependent suffix.
The local bindings and path manipulation are checked independently of
the catalog updates. No extension upgrade, data or privileges are assumed. -/
inductive Prelude : PLProgram → PLProgram → Prop where
  | intro (schemaTyped : PreludeExpr schemaValue 25) (old : PreludeExpr pathValue 25) (path : PreludeExpr setPath 25) :
    Prelude (.declared [textLocal "my_schema" schemaValue,textLocal "old_path" pathValue]
      (.perform setPath next) .done) next

def prelude? : (b : PLProgram) → Option {next // Prelude b next}
  | .declared ds (.perform op next) .done => by
    match ds, op with
    | [.scalar ⟨"my_schema",⟨.named (some "pg_catalog") "text",[]⟩,false,false,
        some (.call ["pg_catalog","quote_ident"] [.call ["pg_catalog","current_schema"] []])⟩,
       .scalar ⟨"old_path",⟨.named (some "pg_catalog") "text",[]⟩,false,false,
        some (.call ["pg_catalog","current_setting"] [.literal (.text "search_path")])⟩],
      .call ["pg_catalog","set_config"] [.literal (.text "search_path"),.literal (.text "pg_catalog, pg_temp"),
        .literal (.bool true)] =>
      exact some ⟨next,.intro (.quote (.nameText .schema)) (.setting .text) (.localSetting .text .text .boolean)⟩
    | _, _ => exact none
  | _ => none

def preludeInfo (b : PLProgram) : Option Json := do
  let ⟨next,_⟩ ← prelude? b
  let suffix ← match next with
    | .mutation (.update u) none _ => do
      guard (u.schema.all (· == "pg_catalog") && ["pg_proc","pg_depend","pg_aggregate"].contains u.table)
      pure ("update of " ++ u.table)
    | .performRows .. => pure "catalog query"
    | _ => none
  return Json.mkObj [("stage","compiled-prelude"),("localTypeOids",toJson [25,25]),
    ("localNames",toJson ["my_schema","old_path"]),("localSearchPath","pg_catalog, pg_temp"),
    ("pending",toJson suffix),("scope","Compile the block and type its two text initializers and local search-path call. The following catalog-dependent SQL and its effects remain deferred.")]

end SQLean.InitialCatalog.ExtensionSQL
