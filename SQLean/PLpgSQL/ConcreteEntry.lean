import SQLean.PLpgSQL.AssignmentEntry
import SQLean.InitialCatalog.FunctionInventory
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types

/-! A single invocation after installation, with a complete argument
vector. Only the consumer of an anonymous record can determine which
descriptor is required. Recursive calls additionally require the visible
registry to resolve the exact routine being checked. -/
namespace SQLean.PLpgSQL.ConcreteEntry
open Advanced SelectContract
open Lean (Json toJson)

private def identifier (n : Name) : Bool :=
  localNameValid n && !n.startsWith "$" && !["found","sqlstate","sqlerrm"].contains n

private def header (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.schema.all (· == "public") && r.defaults.isEmpty &&
    r.arguments.all (fun a => a.mode == .input && a.name.all identifier)

structure Inputs where
  actuals : List Json
  targetList : Bool
  expected : Option (List OutputColumn)
  recursive : Bool

def inputs? (source : String) (caller : Caller) (r : Routine) : Option Inputs := do
  let doc ← (Json.parse source).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all fun (k,_) => ["tables","routineInvocationArguments","routineInvocationNulls",
    "routineResultContext","plpgsqlExpectedRecord","routineRegistry"].contains k)
  guard (obj.get? "tables" == some (.arr #[]))
  let raw ← obj.get? "routineInvocationArguments"
  let actuals := (← raw.getArr?.toOption).toList
  guard (actuals.length == r.arguments.length)
  if let some flags := obj.get? "routineInvocationNulls" then
    guard (flags == toJson (actuals.map (· == .null)))
  let target := obj.get? "routineResultContext"
  guard (target.all (· == .str "target-list") && (target.isNone || caller.expectedRecord.isNone) &&
    caller.expectedRecord.isSome == (obj.get? "plpgsqlExpectedRecord").isSome)
  let registry ← (CallContract.decodeRegistry source).toOption
  guard (registry == caller.registry)
  if let some reg := registry then
    guard (!InitialCatalog.routineNames.contains r.name && !InitialCatalog.catalogNames.contains r.name &&
      reg.searchPath == ["pg_catalog","public"] && reg.dropConditions.isNone &&
      reg.definitions == [{r with schema := some "public"}])
  return ⟨actuals,target.isSome,caller.expectedRecord,registry.isSome⟩

private def intArg (r : Routine) (input : Inputs) : Option (Option Name × Option Int) := do
  let [(name,.int value)] ← InvocationFlow.bind r.arguments input.actuals | none
  return (name,value)

private def argument (name : Option Name) (e : Advanced.Expr) : Bool :=
  e == .parameter (.numbered 1) || name.any (fun n => e == .column none n none)

inductive DateResult where
  | value (iso : Option String)
  | failure (state : String)

/-- No stock int4-to-date assignment cast exists. The PL/pgSQL I/O
fallback supplies the decimal integer spelling to date_in. Restrict the
calendar decision to compact YYMMDD and YYYYMMDD inputs. -/
def compactDate? (n : Int) : Option DateResult := do
  if n == 0 then return .failure "22008"
  let s := toString n
  guard (n > 0 && [6,8].contains s.length)
  match LiteralInput.classify .date s with
  | .accepted =>
    let year := (s.dropEnd 4).toString
    let y ← year.toNat?
    let full := if year.length == 4 then y else y + (if y < 70 then 2000 else 1900)
    return .value (some (toString full ++ "-" ++ ((s.dropEnd 2).takeEnd 2).toString ++ "-" ++ (s.takeEnd 2).toString))
  | .refused "22008" => return .failure "22008"
  | _ => none

private def dateBody (r : Routine) (name : Option Name) (b : PLProgram) : Bool :=
  match b with
  | .returnValue e .done =>
    r.result == .scalar ⟨.date,[]⟩ && r.properties.isEmpty && argument name e
  | _ => false

def date? (r : Routine) (i : Inputs) (b : PLProgram) : Option DateResult := do
  let (name,value) ← intArg r i
  guard (dateBody r name b && !i.targetList && i.expected.isNone && !i.recursive)
  match value with
  | none => return .value none
  | some n => compactDate? n

structure Tuple where
  fields : List (ScalarType × Json)

private def field? : Advanced.Expr → Option (ScalarType × Json)
  | .literal (.int n) => do guard (n ≤ 2147483647); return (.int32,toJson n)
  | .cast (.literal (.int n)) ⟨.numeric,[]⟩ => do guard (n ≤ 2147483647); return (.numeric [],toJson n)
  | .cast (.literal (.text t)) ⟨.text,[]⟩ => do
    guard (t.utf8ByteSize ≤ 1024 && !t.contains '\u0000')
    return (.text,.str t)
  | _ => none

private def tuple? (es : List Advanced.Expr) : Option Tuple := do
  guard (!es.isEmpty && es.length ≤ 32)
  return ⟨← es.mapM field?⟩

private def row? : Advanced.Expr → Option Tuple
  | .row es => tuple? es
  | _ => none

private def keyRow? : Advanced.Expr × Advanced.Expr → Option (Nat × Tuple)
  | (.literal (.int key), row) => do guard (key ≤ 2147483647); return (key,← row? row)
  | _ => none

/-- A simple CASE evaluates alternatives in order. A NULL selector skips
every non-null key. Later duplicate keys cannot override the first hit. -/
def choose (v : Option Int) (fallback : Tuple) : List (Nat × Tuple) → Tuple
  | [] => fallback
  | (key,row)::xs => if v == some (Int.ofNat key) then row else choose v fallback xs

theorem choose_null (fallback : Tuple) (rows : List (Nat × Tuple)) :
    choose none fallback rows = fallback := by
  induction rows with
  | nil => rfl
  | cons item rest ih => cases item; simpa [choose] using ih

theorem choose_first (k : Nat) (row fallback : Tuple) (xs : List (Nat × Tuple)) :
    choose (some k) fallback ((k,row) :: xs) = row := by
  simp [choose]

private def selectRow? (n : Name) (many : Bool) : PLProgram → Option Tuple
  | .selectInto es false [dest] none tail => do
    guard (dest == n && positionalTail n many tail)
    tuple? es
  | _ => none

structure RecordReturn where
  many : Bool
  row : Tuple

/-- Keep every reachable row descriptor until the actual selector arrives.
Simple CASE uses the first matching key. IF takes the fallback on NULL. -/
inductive RowPlan where
  | cases (rows : List (Nat × Tuple)) (fallback : Tuple)
  | threshold (many : Bool) (limit : Nat) (positive negative : Tuple)

def RowPlan.select (v : Option Int) : RowPlan → RecordReturn
  | .cases rows fallback => ⟨false,choose v fallback rows⟩
  | .threshold many limit yes no => ⟨many,if AssignmentEntry.above v limit then yes else no⟩

theorem select_null_cases (xs : List (Nat × Tuple)) (fallback : Tuple) :
    RowPlan.select none (.cases xs fallback) = ⟨false,fallback⟩ := by
  simp [RowPlan.select,choose_null]

theorem select_null_threshold (many : Bool) (k : Nat) (yes no : Tuple) :
    RowPlan.select none (.threshold many k yes no) = ⟨many,no⟩ := by
  simp [RowPlan.select,AssignmentEntry.above]

def plan? (r : Routine) (name : Option Name) (b : PLProgram) : Option RowPlan := do
  let many ← match r.result with
    | .setOf ⟨.named none "record",[]⟩ => some true
    | .scalar ⟨.named none "record",[]⟩ => some false
    | _ => none
  match b with
  | .returnValue (.caseExpr (some e) arms (some fallback)) .done =>
    guard (!many && argument name e && !arms.isEmpty &&
      (r.properties.isEmpty || r.properties == [.parallelSafety "safe"]))
    let rows ← arms.mapM keyRow?
    return .cases rows (← row? fallback)
  | .declared [.recordVar n] (.branch (.binary .gt e (.literal (.int limit))) yes no next) .done =>
    guard (r.properties.isEmpty && ordinaryRecord n && name != some n &&
      argument name e && limit ≤ 2147483647 && (next == .done || (many && next == .returnVoid .done)))
    let positive ← selectRow? n many yes
    let negative ← selectRow? n many no
    return .threshold many limit positive negative
  | _ => none
where
  ordinaryRecord (n : Name) := identifier n && n != r.name

/-- The separate assignment rules handle FROM callers of IF bodies. -/
def record? (r : Routine) (i : Inputs) (b : PLProgram) : Option RecordReturn := do
  guard (!i.recursive && (i.targetList || i.expected.isSome))
  let (name,v) ← intArg r i
  let plan ← plan? r name b
  if let .threshold .. := plan then guard i.targetList
  return plan.select v

theorem record_specializes {r i b row} (h : record? r i b = some row) :
    ∃ name v p, intArg r i = some (name,v) ∧ plan? r name b = some p ∧ row = p.select v := by
  unfold record? at h
  cases input : intArg r i with
  | none => simp [input,guard] at h
  | some pair =>
    obtain ⟨name,v⟩ := pair
    cases shape : plan? r name b with
    | none => simp [input,shape,guard] at h
    | some plan =>
      refine ⟨name,v,plan,rfl,shape,?_⟩
      cases plan <;> simp [input,shape,Option.bind_eq_some_iff,guard] at h <;> grind

def RecordReturn.issue (i : Inputs) (r : RecordReturn) : Option Diagnostic := Id.run do
  if r.many then
    return some ⟨"postgresql.0A000","The target-list call has no materialization descriptor for SETOF record"⟩
  if let some expected := i.expected then
    let fields := r.row.fields.map fun (t,_) => ({name := "",type := ⟨t,false⟩} : OutputColumn)
    unless rowResultAccepts (.named expected) fields do
      return some ⟨"postgresql.42804","The selected tuple does not match the expected record by position"⟩
  return none

/-- Each positive call decrements its first argument. The second argument
is preserved and cast to text by the base case. Both concatenations are
strict, so a NULL second argument propagates through every caller. -/
inductive Countdown (sep : String) (tail : Option Int) : Nat → Option String → Prop where
  | base : Countdown sep tail 0 (tail.map toString)
  | step (prior : Countdown sep tail n value) :
      Countdown sep tail (n+1) (value.map fun s => toString (n+1) ++ sep ++ s)

def unfoldCount (sep : String) (tail : Option Int) : Nat → Option String
  | 0 => tail.map toString
  | n+1 => (unfoldCount sep tail n).map (fun s => toString (n+1) ++ sep ++ s)

theorem countdown (sep : String) (tail : Option Int) (depth : Nat) :
    Countdown sep tail depth (unfoldCount sep tail depth) := by
  induction depth with
  | zero => exact .base
  | succ _ ih => exact .step ih

theorem countdown_null (sep : String) (depth : Nat) : unfoldCount sep none depth = none := by
  induction depth <;> simp_all [unfoldCount]

private def localVar (n : Name) (t : Advanced.TypeName) : PLDeclaration :=
  .scalar {name := n,type := ⟨t,[]⟩}

private def ref (n : Name) : Advanced.Expr := .column none n none

private def countdownBody (fn dest sep : String) : PLProgram :=
  let n := Advanced.Expr.parameter (.numbered 1)
  let tail := Advanced.Expr.parameter (.numbered 2)
  let next := Advanced.Expr.call [fn] [.binary .sub n (.literal (.int 1)),tail]
  let item := Advanced.Expr.concat (.cast n ⟨.text,[]⟩) (.literal (.text sep))
  .declared [localVar dest .text] (.branch (.binary .le n (.literal (.int 0)))
    (.assign dest (.cast tail ⟨.text,[]⟩) .done) (.assign dest (.concat item next) .done)
    (.returnValue (ref dest) .done)) .done

structure Chain where
  separator : String
  tail : Option Int
  depth : Nat

def chainShape? (r : Routine) (b : PLProgram) : Option String := do
  guard (r.result == .scalar ⟨.text,[]⟩ && r.properties.isEmpty)
  let .declared [.scalar d] (.branch _ _ (.assign _ (.concat (.concat _ (.literal (.text sep))) _) _) _) _ := b | none
  guard (identifier d.name && d.name != r.name && sep.utf8ByteSize ≤ 64 && !sep.contains '\u0000' &&
    b == countdownBody r.name d.name sep)
  return sep

def chain? (r : Routine) (i : Inputs) (b : PLProgram) : Option Chain := do
  guard (!i.targetList && i.expected.isNone)
  let [(none,.int (some n)),(none,.int tail)] ← InvocationFlow.bind r.arguments i.actuals | none
  let sep ← chainShape? r b
  guard ((n ≤ 0 || i.recursive) && n ≤ 32)
  return ⟨sep,tail,n.toNat⟩

/-! Ordered JSON descent. A matching object is returned before examining
its children. A missing children key gives SQL NULL to a strict SRF.
A present JSON null is instead a JSON scalar, and expansion raises 22023. -/
structure Keys where
  tag : String
  target : String
  children : String

private def treeBody (fn node result child : Name) (keys : Keys) : PLProgram :=
  let key := fun k => Advanced.Expr.literal (.text k)
  let test := Advanced.Expr.binary .eq (.jsonAccess .fieldText (ref node) (key keys.tag)) (key keys.target)
  let next := Advanced.Expr.jsonAccess .field (ref node) (key keys.children)
  let q := localSelect [.call ["json_array_elements"] [next]] none
  let visit := PLProgram.assign result (.call [fn] [ref child])
    (.branch (.isNull (ref result) true) (.returnValue (ref result) .done) .done .done)
  .declared [localVar result .json,localVar child .json]
    (.branch test (.returnValue (ref node) .done)
      (.forQuery none [child] q visit (.returnValue .null .done)) .done) .done

private def treeFunctions : List InitialCatalog.FunctionInventory.Signature := [
  ⟨"json_object_field",3947,[114,25],0,false,114,false,[]⟩,
  ⟨"json_object_field_text",3948,[114,25],0,false,25,false,[]⟩,
  ⟨"json_array_elements",3955,[114],0,false,114,true,[("value",114)]⟩]

inductive Step where
  | hit
  | skip
  | expand (children : List Json)
  | malformed

def inspect (k : Keys) (node : Json) : Option Step := do
  let some fields := node.getObj?.toOption | return .skip
  match fields.get? k.tag with
  | some (.str name) => if name == k.target then return .hit
  | some .null | none => pure ()
  | _ => none
  match fields.get? k.children with
  | none => return .skip
  | some (.arr children) => return .expand children.toList
  | some _ => return .malformed

inductive SearchResult where
  | hit (value : Json)
  | miss
  | malformed

mutual
  inductive Visits (k : Keys) : Json → SearchResult → Prop where
    | hit (tag : inspect k node = some .hit) : Visits k node (.hit node)
    | missing (tag : inspect k node = some .skip) : Visits k node .miss
    | malformed (tag : inspect k node = some .malformed) : Visits k node .malformed
    | descend (tag : inspect k node = some (.expand children)) (walk : Walk k children result) :
        Visits k node result

  inductive Walk (k : Keys) : List Json → SearchResult → Prop where
    | nil : Walk k [] .miss
    | skip (first : Visits k child .miss) (walk : Walk k tail result) : Walk k (child :: tail) result
    | found (first : Visits k child (.hit value)) : Walk k (child :: tail) (.hit value)
    | error (first : Visits k child .malformed) : Walk k (child :: tail) .malformed
end

mutual
  def visit? (k : Keys) (node : Json) : Nat → Option {x // Visits k node x}
    | 0 => none
    | fuel+1 => do
      match decision : inspect k node with
      | none => none
      | some .hit => return ⟨_,.hit decision⟩
      | some .skip => return ⟨_,.missing decision⟩
      | some .malformed => return ⟨_,.malformed decision⟩
      | some (.expand children) =>
        let walk ← walk? k children fuel
        return ⟨_,.descend decision walk.property⟩

  def walk? (k : Keys) : (children : List Json) → Nat → Option {x // Walk k children x}
    | _,0 => none
    | [],_+1 => some ⟨_,.nil⟩
    | child :: tail,fuel+1 => do
      let head ← visit? k child fuel
      match result : head.val with
      | .miss =>
        let rest ← walk? k tail fuel
        let skipped : Visits k child .miss := result ▸ head.property
        return ⟨_,.skip skipped rest.property⟩
      | .hit value =>
        let found : Visits k child (.hit value) := result ▸ head.property
        return ⟨_,.found found⟩
      | .malformed =>
        let failed : Visits k child .malformed := result ▸ head.property
        return ⟨_,.error failed⟩

end

/-- Round-tripping the actual JSON excludes duplicate keys and ambiguous
number or escape spellings. This check interprets no SQL from a datum. -/
private def jsonInput? : Json → Option Json
  | .null => some .null
  | .str text => do
    guard (text.utf8ByteSize ≤ 4096 && text.toList.all (fun c => c.toNat ≥ 32 && c.toNat ≤ 126 && c != '\\'))
    let value ← (Json.parse text).toOption
    guard (value.compress == text)
    return value
  | _ => none

def treeShape? (r : Routine) (b : PLProgram) : Option Keys := do
  guard (r.properties.isEmpty && r.result == .scalar ⟨.json,[]⟩ &&
    treeFunctions.all InitialCatalog.FunctionInventory.signatures.contains)
  let [⟨some node,⟨.json,[]⟩,.input⟩] := r.arguments | none
  let .declared [.scalar result,.scalar child] (.branch
      (.binary .eq (.jsonAccess .fieldText _ (.literal (.text tag))) (.literal (.text target))) _
      (.forQuery _ _ q _ _) _) _ := b | none
  let .select sel := q.body | none
  let [.expression (.call _ [.jsonAccess .field _ (.literal (.text children))]) _] := sel.items | none
  let names := [node,result.name,child.name]
  let k := Keys.mk tag target children
  guard (names.Nodup && names.all identifier && !names.contains r.name && r.name != "json_array_elements" &&
    b == treeBody r.name node result.name child.name k)
  return k

def tree? (r : Routine) (i : Inputs) (b : PLProgram) : Option (Keys × Json) := do
  guard (!i.targetList && i.expected.isNone)
  let [input] := i.actuals | none
  let value ← jsonInput? input
  let k ← treeShape? r b
  if let .expand (_ :: _) ← inspect k value then guard i.recursive
  return (k,value)

inductive Outcome where
  | date (result : DateResult)
  | tuple (selected : RecordReturn)
  | countdown (steps : Nat) (result : Option String)
  | tree (result : SearchResult)

inductive Derivation (r : Routine) (i : Inputs) (b : PLProgram) : Outcome → Prop where
  | calendar (input : date? r i b = some result) : Derivation r i b (.date result)
  | record (selected : record? r i b = some row) : Derivation r i b (.tuple row)
  | countdown (shape : chain? r i b = some c)
      (computed : Countdown c.separator c.tail c.depth value) :
      Derivation r i b (.countdown c.depth value)
  | descent (shape : tree? r i b = some (k,node)) (visited : Visits k node result) :
      Derivation r i b (.tree result)

private def derive? (r : Routine) (i : Inputs) (b : PLProgram) (reason : String) :
    Option {out // Derivation r i b out} := do
  if reason == "plpgsql_assignment_cast" then
    match input : date? r i b with
    | some _ => return ⟨_,.calendar input⟩
    | none => none
  else if ["plpgsql_return_record","plpgsql_record_assignment"].contains reason then
    match selected : record? r i b with
    | some _ => return ⟨_,.record selected⟩
    | none => none
  else
    guard (reason == "function_signature")
    match fold : chain? r i b with
    | some c => return ⟨_,.countdown fold (countdown c.separator c.tail c.depth)⟩
    | none =>
      match tree : tree? r i b with
      | some (k,node) =>
        let result ← visit? k node 64
        return ⟨_,.descent tree result.property⟩
      | none => none

structure Certificate (source : String) (ctx : Caller) (r : Routine) where
  signature : header r = true
  input : Inputs
  supplied : inputs? source ctx r = some input
  body : PLProgram
  language : r.body = .plpgsql body
  outcome : Outcome
  checked : Derivation r input body outcome

def check? (source : String) (ctx : Caller) (r : Routine) (reason : String) :
    Option (Certificate source ctx r) := do
  if ok : header r = true then
    match supplied : inputs? source ctx r, lang : r.body with
    | some input, .plpgsql b =>
      let proof ← derive? r input b reason
      return ⟨ok,input,supplied,b,lang,proof.val,proof.property⟩
    | _,_ => none
  else none

def Certificate.issue {source ctx r} (p : Certificate source ctx r) : Option Diagnostic :=
  match p.outcome with
  | .date (.failure state) => some ⟨"postgresql." ++ state,"The integer output string is outside the calendar input range"⟩
  | .tuple row => row.issue p.input
  | .tree .malformed => some ⟨"postgresql.22023","json_array_elements reached a non-array value"⟩
  | _ => none

def Certificate.conditions {source ctx r} (p : Certificate source ctx r) : List String :=
  ["One invocation after successful installation, with the complete evaluated argument vector and stock PostgreSQL 16.15 types, operators, casts, deterministic collations and PL/pgSQL settings. Adequate resources and no interfering hooks are assumed."] ++
  (if p.input.recursive then [
    "The supplied registry is complete. The installed public routine resolves to its own definition at each recursive call, with pg_catalog first on the search path and execution privileges throughout."] else []) ++
  match p.outcome with
  | .date _ => ["There is no user-defined assignment cast from integer to date. PL/pgSQL uses int4out and date_in under ISO, MDY."]
  | .tuple _ => if p.input.targetList then
      ["The invocation is a top-level SELECT target with no expected tuple descriptor."] else
      ["The FROM caller supplies the ordered plpgsqlExpectedRecord descriptor. Positional attribute types must match the selected row."]
  | .tree _ => ["The JSON argument is SQL NULL or the supplied compact JSON text. The stock json_array_elements emits the children in order. A matching object returns immediately."]
  | .countdown .. => ["The countdown reaches its base case before exhausting the backend stack. A NULL tail propagates through the strict text concatenations."]

private def oid : ScalarType → Nat
  | .int32 => 23 | .numeric _ => 1700 | .text => 25 | _ => 0

private def Tuple.descriptor (t : Tuple) : Json := toJson (t.fields.map (oid ·.1))

def requirements? (r : Routine) (reason : String) : Option Json := do
  guard (header r)
  let [⟨name,⟨.int,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql b := r.body | none
  let make (kind : String) (requirements : List String) (fields : List (String × Json)) :=
    Json.mkObj ([("kind",toJson kind),("stage","function-invocation"),("invocation","unresolved"),
      ("conditions",toJson ["After successful installation with stock PostgreSQL 16.15 PL/pgSQL and casts."]),
      ("obligations",toJson ("Supply one nullable int4 argument in routineInvocationArguments." :: requirements))] ++ fields)
  if reason == "plpgsql_assignment_cast" && dateBody r name b then
    return make "date-input" ["Use ISO, MDY and no user-defined int4 assignment cast to date.",
      "Non-null inputs use the decimal int4 output spelling. Calendar overflow gives 22008."]
      [("compactDigits",toJson [6,8]),("nullResult",.null)]
  guard (["plpgsql_return_record","plpgsql_record_assignment"].contains reason)
  let plan ← plan? r name b
  let context := ["Supply routineResultContext target-list or the caller's ordered plpgsqlExpectedRecord.",
    "Compare the selected row types by position for a FROM caller. A mismatch gives 42804."]
  match plan with
  | .cases rows fallback =>
    return make "record-return" context
      [("selector","first-equal"),("set",.bool false),("cases",toJson (rows.map fun (k,t) =>
        Json.mkObj [("key",toJson k),("oids",t.descriptor)])),("fallback",fallback.descriptor)]
  | .threshold many k yes no =>
    return make "record-return" (context ++
      (if many then ["A target-list call cannot materialize SETOF record and fails with 0A000."] else []))
      [("selector","greater-than"),("set",toJson many),("limit",toJson k),
       ("then",yes.descriptor),("fallback",no.descriptor)]

def Certificate.report {source ctx r} (p : Certificate source ctx r) : Json :=
  Json.mkObj <| [("stage",toJson "function-invocation"),("selfRegistry",toJson p.input.recursive)] ++
    match p.outcome with
    | .date (.value result) => [("rule","date-input"),("date",toJson result)]
    | .date (.failure _) => [("rule","date-input")]
    | .tuple row => [("rule","record-return"),("targetList",toJson p.input.targetList),
        ("set",toJson row.many),("selectedOids",toJson (row.row.fields.map (oid ·.1))),
        ("selectedFields",toJson (row.row.fields.map Prod.snd))]
    | .countdown n value => [("rule","countdown"),("steps",toJson n),("value",toJson value)]
    | .tree (.hit result) => [("rule","json-descent"),("value",result)]
    | .tree .miss => [("rule","json-descent"),("value",.null)]
    | .tree .malformed => [("rule","json-descent")]

/-- The complete typed recursive arm and base arm are known before a
caller chooses the input. Runtime resolution is required only when that
recursive arm is reached. -/
inductive Recursion (r : Routine) (b : PLProgram) where
  | chain (args : (r.arguments == List.replicate 2 ⟨none,⟨.int,[]⟩,.input⟩) = true)
      (shape : chainShape? r b = some sep)
  | tree (shape : treeShape? r b = some keys)

structure OpenRecursion (r : Routine) where
  block : PLProgram
  body : r.body = .plpgsql block
  signature : header r = true
  program : Recursion r block

def recursion? (r : Routine) : Option (OpenRecursion r) := do
  if signature : header r = true then
    match body : r.body with
    | .plpgsql b =>
      match chain : chainShape? r b with
      | some _ =>
        if args : (r.arguments == List.replicate 2 ⟨none,⟨.int,[]⟩,.input⟩) = true then
          return ⟨b,body,signature,.chain args chain⟩
        none
      | none =>
        match tree : treeShape? r b with
        | some _ => return ⟨b,body,signature,.tree tree⟩
        | none => none
    | _ => none
  else none

def OpenRecursion.report (w : OpenRecursion r) :=
  let (rule,inputs) := match w.program with
    | .chain .. => ("countdown","The first argument is a non-null int4 at most 32. The second may be SQL NULL.")
    | .tree .. => ("json-descent","Supply compact JSON text or SQL NULL. Reached child arrays are traversed in order within the recursion bound.")
  Json.mkObj [("kind","recursive-invocation"),("stage","function-invocation"),
    ("rule",toJson rule),("callee",toJson r.name),
    ("conditions",toJson ["Stock PostgreSQL 16.15 resolution. No shadowing, resource failure or hooks."]),
    ("obligations",toJson [inputs,"Supply routineInvocationArguments and the visible self registry if the recursive arm is reached."])]

end SQLean.PLpgSQL.ConcreteEntry
