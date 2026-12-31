import SQLean.InitialCatalog.ExtensionSQL

/-!
First use of catalog selectors in PL/pgSQL upgrade blocks. These rules
concern a standalone DO in a fresh database under a specified evaluation
order. They make no claims about an installed extension or its upgrade.
-/
namespace SQLean.InitialCatalog.ExtensionEntry
open Advanced
open Lean (Json toJson)

private abbrev E := Advanced.Expr
private def col (n : Name) : E := .column none n none
private def text (s : String) : E := .literal (.text s)
private def eq (l r : E) : E := .binary .eq l r
private def both (l r : E) : E := .binary .and l r
private def sys (n : Name) : TypeName := .named (some "pg_catalog") n
private def restore : E := .call ["pg_catalog","set_config"]
  [text "search_path",col "old_path",.literal (.bool true)]

private def identifier (s : String) : Bool :=
  TableNamespace.idOK s && !s.toList.head?.any Char.isDigit &&
  s.toList.all (fun c => c.isLower || c.isDigit || c == '_')

/-- A compact subset of the type-name grammar in regprocedure input.
Only checked aliases and plain stock names are admitted. A public type
is missing even when a type in pg_catalog shares its spelling. -/
structure TypeRef where
  spelling : String
  oid : Option Nat
  deriving Repr

private def typeRef? (s : String) : Option TypeRef := do
  match s.splitOn "." with
  | ["public",n] =>
    guard (identifier n && (PostgresGrammar.Generated.keyword n).all (·.category == "UNRESERVED_KEYWORD") &&
      !creationTypes.any (fun t => t.schema == "public" && t.name == n))
    return ⟨s,none⟩
  | parts =>
    let n ← match parts with
      | ["pg_catalog","internal"] => some "internal"
      | ["smallint"] => some "int2"
      | [n] => do
        guard (["bytea","date","float4","float8","int2","int4","int8","internal","interval",
          "money","oid","text","time","timestamp","timestamptz","_int4"].contains n)
        pure n
      | _ => none
    let ty ← creationTypes.find? (fun t => t.schema == "pg_catalog" && t.name == n)
    return ⟨s,some ty.oid⟩

structure Signature where
  name : Name
  args : List TypeRef
  deriving Repr

def Signature.spelling (s : Signature) :=
  "public." ++ s.name ++ "(" ++ String.intercalate "," (s.args.map TypeRef.spelling) ++ ")"

private def signature? (v : String) : Option Signature := do
  let [qualified,params] := v.splitOn "(" | none
  let ["public",n] := qualified.splitOn "." | none
  guard (identifier n && params.endsWith ")")
  let args ← ((params.dropEnd 1).toString.splitOn ",").mapM typeRef?
  guard (args.length ≤ 100)
  return ⟨n,args⟩

/-- Evaluate only text concatenations rooted at the declared schema
variable. Its value is quote_ident(current_schema()) in the stock session. -/
private def schemaText? : Nat → E → Option String
  | 0, _ => none
  | _+1, .column none "my_schema" none => some "public"
  | k+1, .concat l (.literal (.text s)) => (schemaText? k l).map (· ++ s)
  | k+1, .concat l (.column none "my_schema" none) => (schemaText? k l).map (· ++ "public")
  | _, _ => none

/-- Resolve argument types before looking for an exact function identity.
The relation contains only rows in public, including the empty relation
after initdb. SQL to_regprocedure turns these lookup failures into NULL. -/
abbrev Public := List ((Name × List Nat) × Nat)

def resolve (rows : Public) (s : Signature) : Except String Nat := do
  let some ids := s.args.mapM TypeRef.oid | throw "42704"
  let some oid := rows.lookup (s.name,ids) | throw "42883"
  return oid

def soft (rows : Public) (s : Option Signature) : Option Nat :=
  s.bind fun sig => (resolve rows sig).toOption

def selected (rows : Public) (keys : List (Option Signature)) (oid : Nat) : Bool :=
  keys.any (fun s => soft rows s == some oid)

theorem no_public (s : Option Signature) : soft [] s = none := by
  cases s with
  | none => rfl
  | some sig =>
    unfold soft resolve
    cases h : sig.args.mapM TypeRef.oid <;> simp [h] <;> rfl

/-- For any pg_proc contents outside public, no oid can match a strict
equality whose RHS is NULL. This holds independently of projection order,
even if a discarded row's lateral regtype projection could raise. -/
theorem empty_targets (keys : List (Option Signature)) (oids : List Nat) :
    oids.filter (selected [] keys) = [] := by
  simp [selected,no_public]

private def regclass (c : Name) : E := .cast (text ("pg_catalog." ++ c)) ⟨sys "regclass",[]⟩

private def depend (selector : E) : Update :=
  let same := eq (col "classid") (regclass "pg_amproc")
  let inner := both (both same (eq (col "refclassid") (regclass "pg_proc"))) (eq (col "refobjid") selector)
  let scalar : E := .scalarQuery {body := .select {
    items := [.expression (col "objid") none],source := some (.table "pg_depend" none [] (some "pg_catalog")),
    whereClause := some inner}}
  {table := "pg_depend",schema := some "pg_catalog",assignments := [⟨"deptype",text "a"⟩],
   whereClause := some (both (both (both same (eq (col "objid") scalar))
     (eq (col "refclassid") (regclass "pg_opclass"))) (eq (col "deptype") (text "i")))}

private def strict? (u : Update) : Option Signature := do
  let some pred := u.whereClause | none
  let selector ← match u.table, pred with
    | "pg_proc", .binary .eq (.column none "oid" none) rhs => do
      guard (u == {table := "pg_proc",assignments := [⟨"proparallel",text "s"⟩],whereClause := some pred})
      pure rhs
    | "pg_aggregate", .binary .eq (.column none "aggfnoid" none) rhs => do
      let [⟨"aggcombinefn",.cast val ⟨.named none "regproc",[]⟩⟩] := u.assignments | none
      let ["public",n] := (← schemaText? 8 val).splitOn "." | none
      guard (identifier n && u == {table := "pg_aggregate",assignments := u.assignments,whereClause := some pred})
      pure rhs
    | "pg_depend", .binary .and (.binary .and (.binary .and _ (.binary .eq _ (.scalarQuery q))) _) _ => do
      let .select sub := q.body | none
      let some (.binary .and _ rhs) := sub.whereClause | none
      let .binary .eq _ value := rhs | none
      guard (u == depend value)
      pure value
    | _, _ => none
  let .cast arg ⟨.named (some "pg_catalog") "regprocedure",[]⟩ := selector | none
  signature? (← schemaText? 8 arg)

private def joinQuery (n ext : Name) : Advanced.Query :=
  let field (t k : Name) : E := .column (some t) k none
  let cls (name : Name) : E := .cast (text name) ⟨.named none "regclass",[]⟩
  let p := eq (field "p" "proname") (text n)
  let d := both (both (both p (eq (field "d" "classid") (cls "pg_proc")))
    (eq (field "d" "objid") (field "p" "oid"))) (eq (field "d" "refclassid") (cls "pg_extension"))
  let x := both (eq (field "d" "refobjid") (field "x" "oid")) (eq (field "x" "extname") (text ext))
  {body := .select {
    items := [.expression (.literal (.int 1)) none],source := some
      (.join .inner (.join .inner (.table "pg_proc" (some "p")) (.table "pg_depend" (some "d")) (.on d))
        (.table "pg_extension" (some "x")) (.on x))}}

private def signatureState? (d : RoutineDeclaration) : Option LanguageRoutineContract.State := do
  let s ← initialRoutineState [d.name]
  return {s with languages := ⟨"c",13,false,true,2247,0⟩ :: s.languages, freshShellTypes := true}

/-- A missing extension excludes all rows from the inner join independently
of pg_depend. No installed-library assumptions enter parameter lookup. -/
structure MissingInput where
  extensionName : Name
  absent : extensionName ∉ ["plpgsql"]
  name : Name
  declaration : RoutineDeclaration
  state : LanguageRoutineContract.State
  stock : signatureState? declaration = some state
  absentType : LanguageRoutineContract.parameters state declaration = .error (.sql "42704")
  diagnostic : SelectContract.Diagnostic
  rejected : LanguageRoutineContract.check (some state) declaration [] 1024 = .error (.invalid diagnostic)
  code : diagnostic.code = "postgresql.42704"

theorem MissingInput.no_matches (m : MissingInput) (ext : Name) (h : ext ∈ ["plpgsql"]) :
    ext ≠ m.extensionName := by
  intro e
  exact m.absent (e ▸ h)

/-- NOT FOUND is forced by the empty extension join. Reject the nested
signature before any symbol or library is considered, using the ordinary
registration and parameter checks with no loader facts. -/
private def missingInput? (q : Advanced.Query) (tail : PLProgram) : Option MissingInput := do
  let .branch (.unary .not (.column none "found" none))
      (.perform path (.sqlStatement (.linkRoutine h clauses) _)) .done _ := tail | none
  let .select sel := q.body | none
  let some (.join .inner (.join .inner _ _ (.on pred)) _ (.on last)) := sel.source | none
  let .binary .and _ (.binary .eq _ (.literal (.text ext))) := last | none
  let .binary .and (.binary .and (.binary .and (.binary .eq _ (.literal (.text n))) _) _) _ := pred | none
  guard (path == restore && identifier n && identifier ext && q == joinQuery n ext)
  let [⟨none,⟨.named none t,[]⟩,.input⟩] := h.arguments | none
  let [.source ⟨library,some symbol⟩,.language "c",
    .property (.volatility "immutable"),.property (.strict true)] := clauses | none
  -- An extension script can already have had MODULE_PATHNAME expanded.
  -- In either spelling the parameter lookup below precedes library loading.
  guard (library == "MODULE_PATHNAME" || library == "$libdir/" ++ ext)
  guard (identifier t && identifier h.name && !routineNames.contains h.name && h.name == symbol &&
    h == {
      name := h.name,schema := none,arguments := h.arguments,result := .scalar ⟨.json,[]⟩,
      properties := [.volatility "immutable",.strict true]})
  let d : RoutineDeclaration := ⟨none,h.name,h.arguments,h.result,false,clauses,[],[],[],none⟩
  if absent : ext ∉ ["plpgsql"] then
    match stock : signatureState? d with
    | some state =>
      match missing : LanguageRoutineContract.parameters state d with
      | .error (.sql "42704") =>
        match rejected : LanguageRoutineContract.check (some state) d [] 1024 with
        | .error (.invalid diag) =>
          if code : diag.code = "postgresql.42704" then
            return ⟨ext,absent,t,d,state,stock,missing,diag,rejected,code⟩
        | _ => none
      | _ => none
    | _ => none
  none

private def replaceSchema (n : Name) : E := .call ["replace"] [col n,text "SCH",col "my_schema"]
private def names : E := .call ["unnest"] [col "newtypestext"]
private def aggregate : E := .call ["array_agg"] [.cast (replaceSchema "typ") ⟨.named none "regtype",[]⟩]
private def vector : E :=
  let ids : E := .cast (col "newtypes") ⟨.array (sys "oid"),[]⟩
  .cast (.call ["pg_catalog","array_to_string"] [ids,text " "]) ⟨sys "oidvector",[]⟩
private def len : E := .call ["pg_catalog","array_length"] [col "newtypes",.literal (.int 1)]
private def keyTest : E :=
  let key : E := .concat (.concat (col "my_schema") (text ".")) (replaceSchema "oldproc")
  eq (col "oid") (.call ["to_regprocedure"] [key])

private def bulk (rows : List (List E)) (sep : JoinCondition) : Update :=
  let source : Advanced.From := .rangeFunction names (some "typ") [] false false
  let lateral : Advanced.Query := {body := .select {
    items := [.expression aggregate (some "newtypes")],source := some source}}
  {table := "pg_proc",schema := some "pg_catalog",
   assignments := [⟨"proargtypes",vector⟩,⟨"pronargs",len⟩],
   fromSource := some (.join .cross (.derived {body := .values rows} "update_data" ["oldproc","newtypestext"])
     (.derived lateral "ls" [] true) sep),
   whereClause := some keyTest}

/-- Column types in the fixed VALUES/LATERAL scope. The sentinel gives
oldproc and newtypestext their types. The polymorphic calls instantiate
unnest(text[]) at text and array_agg(regtype) at regtype[]. This is a
typing judgment only. regtype input can still fail when evaluated. -/
inductive Projection : E → Nat → Prop where
  | schema : Projection (col "my_schema") 25
  | old : Projection (col "oldproc") 25
  | textArray : Projection (col "newtypestext") 1009
  | textValue : Projection (text v) 25
  | concat : Projection x 25 → Projection y 25 → Projection (.concat x y) 25
  | replace : Projection (col n) 25 → Projection (col "my_schema") 25 → Projection (replaceSchema n) 25
  | unnest : Projection x 1009 → Projection (.call ["unnest"] [x]) 25
  | element : Projection names 25 → Projection (col "typ") 25
  | regtype : Projection x 25 → Projection (.cast x ⟨.named none "regtype",[]⟩) 2206
  | collect : Projection x 2206 → Projection (.call ["array_agg"] [x]) 2211
  | lateral : Projection aggregate 2211 → Projection (col "newtypes") 2211
  | asOids : Projection x 2211 → Projection (.cast x ⟨.array (sys "oid"),[]⟩) 1028
  | joinText : Projection x 1028 → Projection (.call ["pg_catalog","array_to_string"] [x,text " "]) 25
  | asVector : Projection x 25 → Projection (.cast x ⟨sys "oidvector",[]⟩) 30
  | length : Projection x 2211 → Projection (.call ["pg_catalog","array_length"] [x,.literal (.int 1)]) 23
  | procedure : Projection x 25 → Projection (.call ["to_regprocedure"] [x]) 2202
  | oidEq : Projection x 2202 → Projection (eq (col "oid") x) 16

structure Change where
  key : Signature
  assigned : List TypeRef
  deriving Repr

/-- Restrict text[] input to one nonempty dimension of plain identifiers.
The sentinel carrying explicit type casts sets both VALUES column types.
Its old signature contributes a NULL key, just like a failed soft lookup. -/
private def change? (row : List E) : Option Change := do
  let [.literal (.text old),.literal (.text fresh)] := row | none
  let sig ← signature? ("public." ++ old.replace "SCH" "public")
  guard (fresh.startsWith "{" && fresh.endsWith "}")
  let elems := ((fresh.drop 1).dropEnd 1).toString.splitOn ","
  let ts ← elems.mapM (fun x => typeRef? (x.replace "SCH" "public"))
  guard (ts.length ≤ 100)
  return ⟨sig,ts⟩

private def readRows? (rows : List (List E)) : Option (List Change) := do
  let sentinel :: terms := rows | none
  guard (!terms.isEmpty && sentinel ==
    [.cast .null ⟨sys "text",[]⟩,.cast .null ⟨.array (sys "text"),[]⟩])
  terms.mapM change?

inductive AssignmentType : Name → Nat → Nat → Prop where
  | vector : AssignmentType "proargtypes" 30 30
  | int4ToInt2 : AssignmentType "pronargs" 23 21

inductive BulkTyped : Update → List Change → Prop where
  | intro : (sep = JoinCondition.none ∨ sep = .comma) → (u == bulk rows sep) = true → readRows? rows = some changes →
      Projection keyTest 16 → Projection vector 30 → AssignmentType "proargtypes" 30 30 →
      Projection len 23 → AssignmentType "pronargs" 23 21 → BulkTyped u changes

/-- pronargs is int2. The stock int4-to-int2 assignment cast is checked
separately, and every non-null array is bounded by FUNC_MAX_ARGS. -/
private theorem bulkTyped {u rows changes sep} (separator : sep = JoinCondition.none ∨ sep = .comma)
    (h : (u == bulk rows sep) = true)
    (values : readRows? rows = some changes) : BulkTyped u changes := by
  have a : Projection (col "newtypes") 2211 :=
    .lateral (.collect (.regtype (.replace (.element (.unnest .textArray)) .schema)))
  exact .intro separator h values (.oidEq (.procedure (.concat (.concat .schema .textValue) (.replace .old .schema))))
    (.asVector (.joinText (.asOids a))) .vector (.length a) .int4ToInt2

private def changes? (u : Update) : Option {cs // BulkTyped u cs} := do
  let some (.join .cross (.derived q _ _ _) _ sep) := u.fromSource | none
  let .values rows := q.body | none
  if h : (sep = JoinCondition.none ∨ sep = .comma) ∧ (u == bulk rows sep) = true then
    match values : readRows? rows with
    | some cs => return ⟨cs,bulkTyped h.1 h.2 values⟩
    | none => none
  none

/-- The subsequent single-column writes must each have their own soft
lookup and a checked regtype target. No unexamined tail is admitted. -/
private def returns? : Nat → PLProgram → Option (List Change)
  | _, .perform op .done => if op == restore then some [] else none
  | k+1, .mutation (.update u) none next => do
    let [⟨"prorettype",.cast rhs ⟨.named (some "pg_catalog") "regtype",[]⟩⟩] := u.assignments | none
    let some (.binary .eq (.column none "oid" none) (.call ["pg_catalog","to_regprocedure"] [selector])) :=
      u.whereClause | none
    guard (u == {
      table := "pg_proc",schema := some "pg_catalog",assignments := u.assignments,
      whereClause := u.whereClause})
    let key ← signature? (← schemaText? 8 selector)
    let ty ← typeRef? (← schemaText? 8 rhs)
    return ⟨key,[ty]⟩ :: (← returns? k next)
  | _, _ => none

/-- Strict filters stop at their first lookup. A successful
path requires the complete list of writes and the path restoration. -/
inductive Action where
  | strict (table : Name) (key : Signature)
  | missingInput (proof : MissingInput)
  | softUpdates (batch later : List Change) (u : Update) (typed : BulkTyped u batch)

def action? : PLProgram → Option Action
  | .mutation (.update u) none next => do
    if let some key := strict? u then return .strict u.table key
    let ⟨changes,typed⟩ ← changes? u
    return .softUpdates changes (← returns? 32 next) u typed
  | .performRows q next => return .missingInput (← missingInput? q next)
  | _ => none

def keys (batch later : List Change) :=
  none :: (batch ++ later).map (fun x => some x.key)

/-- The order premise is part of the judgment. In particular a scalar
subquery in a pg_depend filter may be skipped, and projection of a
discarded LATERAL row may try to resolve a missing regtype. -/
inductive Demand where
  | evaluateSelector
  | evaluateBranch
  | filterBeforeProjection
  deriving Repr

inductive Result : Action → Demand → Option String → Prop where
  | strict : resolve [] sig = .error code → Result (.strict n sig) .evaluateSelector (some code)
  | input : Result (.missingInput n) .evaluateBranch (some "42704")
  | empty : (∀ oids : List Nat, oids.filter (selected [] (keys batch later)) = []) →
      Result (.softUpdates batch later u typed) .filterBeforeProjection none

structure Certificate (b : PLProgram) where
  suffix : PLProgram
  prelude : ExtensionSQL.Prelude b suffix
  action : Action
  checked : action? suffix = some action
  order : Demand
  failure : Option String
  result : Result action order failure

def check? (b : PLProgram) : Option (Certificate b) := do
  let ⟨suffix,prelude⟩ ← ExtensionSQL.prelude? b
  match h : action? suffix with
  | some (.strict t k) =>
    match lookup : resolve [] k with
    | .error code => return ⟨suffix,prelude,.strict t k,h,.evaluateSelector,some code,.strict lookup⟩
    | _ => none
  | some (.missingInput n) => return ⟨suffix,prelude,.missingInput n,h,.evaluateBranch,some "42704",.input⟩
  | some (.softUpdates batch later u typed) =>
    return ⟨suffix,prelude,.softUpdates batch later u typed,h,.filterBeforeProjection,none,.empty (empty_targets _)⟩
  | _ => none

def Certificate.conditions {b} (c : Certificate b) : List String :=
  ["A standalone DO in a fresh PostgreSQL 16.15 database with bootstrap access, plpgsql as the sole extension, stock catalogs, default settings and the default search path resolving current_schema() to public. No hooks, prior objects, concurrent changes, session state or resource failures. No installed extension or upgrade is modeled.",
   match c.action with
   | .strict "pg_depend" _ =>
     "The pg_depend plan evaluates the first scalar subquery's regprocedure selector even when no dependency row passes its other filters."
   | .strict _ _ =>
     "The nonempty stock catalog scan evaluates the regprocedure filter before any assignment expressions."
   | .missingInput _ =>
     "The extension join runs against pg_extension before the branch restores search_path for nested signature resolution."
   | .softUpdates .. =>
     "The plan tests pg_proc.oid against to_regprocedure before demanding LATERAL or assignment projections on unmatched rows. There is no success claim for an eager regtype projection."]

def Certificate.diagnostic {b} (c : Certificate b) : Option SelectContract.Diagnostic :=
  c.failure.map fun code =>
    let detail := match c.action with
      | .strict _ sig => "Failed to resolve the regprocedure selector " ++ sig.spelling
      | .missingInput m => "Missing nested function input type " ++ m.name
      | .softUpdates .. => "Catalog projection failed"
    ⟨"postgresql." ++ code, detail⟩

private def changeJson (x : Change) : Json :=
  Json.mkObj [("signature",toJson x.key.spelling),("argumentOids",toJson (x.key.args.map TypeRef.oid)),
    ("projection",toJson (x.assigned.map TypeRef.spelling)),("projectionOids",toJson (x.assigned.map TypeRef.oid))]

def Certificate.describe {b} (c : Certificate b) (prior : Json) : Json :=
  let fields := match c.action with
    | .strict table key =>
      [("rule",toJson "strict-regprocedure"),("table",toJson table),("signature",toJson key.spelling),
       ("argumentOids",toJson (key.args.map TypeRef.oid))]
    | .missingInput m =>
      [("rule",toJson "not-found-signature"),("extension",toJson m.extensionName),("found",toJson false),
       ("missingType",toJson m.name),("routine",toJson m.declaration.name),("loaderReached",toJson false)]
    | .softUpdates batch later _ _ =>
      let missing := ((batch ++ later).flatMap (·.assigned)).filterMap fun t =>
        if t.oid.isNone then some t.spelling else none
      [("rule",toJson "soft-regprocedure"),("batch",toJson (batch.map changeJson)),
       ("later",toJson (later.map changeJson)),("unavailableProjections",toJson missing.eraseDups),
       ("matchedRows",toJson 0),("searchPathRestored",toJson true)]
  let demand := match c.order with
    | .evaluateSelector => "evaluate-selector"
    | .evaluateBranch => "evaluate-branch"
    | .filterBeforeProjection => "filter-before-projection"
  Json.mkObj ([("priorDiagnostic",prior),("evaluation",toJson demand)] ++ fields)

end SQLean.InitialCatalog.ExtensionEntry
