import SQLean.PLpgSQL.CursorEntry

/-! Parametric command heads and relation-free PL/pgSQL cursor consumers.
The body certificate is indexed by the actual declaration. Supplied
values specialize that same head and the existing CursorEntry plan before
the parsed statement, descriptor, scan and per-row transfer are checked. -/
namespace SQLean.PLpgSQL.CursorTransfer
open Advanced SelectContract
open Lean (Json toJson)

inductive Head where
  | argument
  | concat (lead : String)
  | format (lead : String)
  deriving BEq

def Head.bind : Head → Option String → Option String
  | .argument, q => q
  | .concat lead, q => q.map (lead ++ ·)
  | .format lead, q => some (lead ++ q.getD "")

theorem nullCommand (h : Head) : h.bind none =
    match h with | .format lead => some lead | _ => none := by
  cases h <;> simp [Head.bind]

theorem argumentRetained (lead text : String) :
    Head.bind (.format lead) (some text) = Head.bind (.concat lead) (some text) := rfl

inductive Consumer where
  | discard | file | clean | accumulate | memory | memo | merge | parallel
  | traversal | estimates | missing (fn : Name)
  | projected (seq bitmap : String) (plan : Bool)
  deriving BEq

structure Template where
  head : Head
  consumer : Consumer
  flag : Option Name

private def ref (n : Name) := Advanced.Expr.column none n none
private def scalar (n : Name) (t : Advanced.TypeName) : PLDeclaration :=
  .scalar {name := n,type := ⟨t,[]⟩}

private def names (xs : List Name) :=
  decide xs.Nodup && xs.all fun x => localNameValid x && !x.startsWith "$" &&
    !["found","sqlstate","sqlerrm"].contains x

private def head? (a : RoutineArgument) (expr : Advanced.Expr) : Option Head := do
  let arg := fun e => e == Advanced.Expr.parameter (.numbered 1) || a.name.any (fun n => e == ref n)
  if arg expr then return .argument
  match expr with
  | .concat (.literal (.text lead)) x =>
    guard (arg x)
    return .concat lead
  | .call ["format"] [.literal (.text fmt),x] =>
    let [lead,""] := fmt.splitOn "%s" | none
    guard (!lead.contains '%' && arg x)
    return .format lead
  | _ => none

private def expr (n pattern replacement : String) (all : Bool := false) : Advanced.Expr :=
  .call ["regexp_replace"] ([ref n,.literal (.text pattern),.literal (.text replacement)] ++
    (if all then [.literal (.text "g")] else []))

private def assignments (n : Name) (steps : List (String × String)) (tail : PLProgram) :=
  steps.foldr (fun (a,b) p => .assign n (expr n a b) p) tail

private def filterProgram (n : Name) : PLProgram :=
  .assign n (expr n "-?\\m\\d+\\M" "N" true)
    (.assign n (expr n "\\m\\d+kB" "NkB" true)
      (.transfer true none (some (.regex (ref n) (.literal (.text " +Buffers: .*")) false false))
        (.transfer true none (some (.binary .eq (ref n) (.literal (.text "Planning:"))))
          (.returnNext (ref n) .done))))

private def memoProgram (n flag : Name) : PLProgram :=
  let conditional := assignments n [("Hits: 0","Hits: Zero"),("Hits: \\d+","Hits: N"),
    ("Misses: 0","Misses: Zero"),("Misses: \\d+","Misses: N")] .done
  let common := assignments n [("Evictions: 0","Evictions: Zero"),("Evictions: \\d+","Evictions: N"),
    ("Memory Usage: \\d+","Memory Usage: N"),("Heap Fetches: \\d+","Heap Fetches: N"),
    ("loops=\\d+","loops=N")] (.returnNext (ref n) .done)
  .branch (.binary .eq (ref flag) (.literal (.bool true))) conditional .done common

private def parallelProgram (n : Name) :=
  assignments n [("Workers Launched: \\d+","Workers Launched: N"),
    ("actual rows=\\d+ loops=\\d+","actual rows=N loops=N"),
    ("Rows Removed by Filter: \\d+","Rows Removed by Filter: N")] (.returnNext (ref n) .done)

private def analyze := "explain (analyze, costs off, summary off, timing off) "

private def loop? (r : Routine) (p : PLProgram) (inputs : List Name) (flag : Option Name)
    (ds : List PLDeclaration) (line : Name) (head : Head) (body tail : PLProgram) : Option Consumer := do
  let decl := scalar line .text
  if (Initial.estimateProjection? r p).isSome then return .estimates
  if head == .concat "explain (analyze, format 'json') " then
    -- Failure is at the first assignment. No fact about the continuation
    -- is needed, and a successful function lookup has no rule here.
    let .assign dest (.call [fn] [.call ["json_extract_path"]
      [.column none n none,.literal (.text "0"),.literal (.text "Plan")]]) _ := body | none
    let .table [(a,⟨.int,[]⟩),(b,⟨.int,[]⟩)] := r.result | none
    guard (n == line && flag.isNone && names (a::b::dest::line::inputs) &&
      ds == [scalar line .json, scalar dest .json] && TableNamespace.idOK fn && r.name != fn &&
      !InitialCatalog.routineNames.contains fn && !InitialCatalog.catalogNames.contains fn)
    return .missing fn
  if r.result == .scalar ⟨.jsonb,[]⟩ then
    let .returnValue (.cast (.column none data none) ⟨.jsonb,[]⟩) .done := tail | none
    guard (head == .argument && flag.isNone && names (data::line::inputs) &&
      ds == [.scalar {name := data,type := ⟨.text,[]⟩,initializer := some (.literal (.text ""))},decl] &&
      body == .assign line (expr line "\\m\\d+\\M" "0" true)
        (.assign data (.concat (ref data) (ref line)) .done))
    return .accumulate
  guard (ds == [decl] && names (line::inputs) && tail == .done)
  if let .table [(out,⟨.text,[]⟩)] := r.result then
    guard (flag.isNone && names (out::line::inputs) && head == .concat analyze &&
      body == .assign out (expr line "\\d+kB" "NNkB" true) (.returnNextOutputs .done))
    return .memory
  guard (r.result == .setOf ⟨.text,[]⟩)
  if let some f := flag then
    guard (head == .format analyze && body == memoProgram line f)
    return .memo
  let emit := PLProgram.returnNext (ref line) .done
  if head == .argument then
    if body == filterProgram line then return .clean
    guard (body == .assign line (expr line "Foreign File: .*/([a-z.]+)$" "Foreign File: .../\\1") emit)
    return .file
  if head == .format analyze then
    guard (body == parallelProgram line)
    return .parallel
  guard (head == .concat "explain (analyze, timing off, summary off, costs off) " &&
    body == .assign line (expr line "(Memory( Usage)?|Buckets|Batches): \\S*" "\\1: xxx" true) emit)
  return .merge

private def template? (r : Routine) : Option Template := do
  let .plpgsql p := r.body | none
  let a :: extra := r.arguments | none
  guard (a.mode == .input && a.type == ⟨.text,[]⟩ && r.defaults.isEmpty &&
    RoutineContract.headerSupported r && r.schema.all (· == "public") &&
    !["format","regexp_replace","regexp_match","jsonb_array_length","json_extract_path",
      "jsonb_typeof","jsonb_build_array"].contains r.name)
  let flag ← match extra with
    | [] => some (none : Option Name)
    | [⟨some n,ty,.input⟩] => do
      guard (ty == ⟨.named none "bool",[]⟩ || ty == ⟨.bool,[]⟩)
      pure (some n)
    | _ => none
  let inputs := a.name.toList ++ flag.toList
  guard (names inputs)
  if let .executeSQL (.runtime e) [] .discard .done := p then
    guard (flag.isNone && head? a e == some .argument && r.result == .voidFunction &&
      (r.properties.isEmpty || r.properties == [.volatility "volatile"]))
    return ⟨.argument,.discard,none⟩
  guard r.properties.isEmpty
  if let .sqlStatement (.setting (.set .implicit "enable_seqscan" (some seq)))
      (.sqlStatement (.setting (.assign .implicit ["enable_bitmapscan"] (.values [.text bitmap])))
        (.executeSQL (.runtime cmd) [] .returnRows .done)) := p then
    guard (flag.isNone && ["on","off"].contains seq && ["on","off"].contains bitmap)
    let h ← head? a cmd
    if h == .argument && r.result == .setOf ⟨.text,[]⟩ then
      return ⟨h,.projected seq bitmap false,none⟩
    let .table [(out,⟨.json,[]⟩)] := r.result | none
    guard (names (out::inputs) && h == .concat "EXPLAIN (ANALYZE, FORMAT json) ")
    return ⟨h,.projected seq bitmap true,none⟩
  if let .declared ds (.forExecute none [line] (.runtime e) [] body tail) .done := p then
    let h ← head? a e
    return ⟨h,← loop? r p inputs flag ds line h body tail,flag⟩
  let _ ← Initial.planTraversal? r p
  let .declared _ (.executeSQL (.runtime e) ..) .done := p | none
  return ⟨← head? a e,.traversal,none⟩

structure Open (r : Routine) where
  template : Template
  source : template? r = some template

def certify (r : Routine) : Option (Open r) :=
  match h : template? r with
  | none => none
  | some plan => some ⟨plan,h⟩

/-! The filters use C-locale word boundaries. A minus immediately before
a numeric word belongs to the first pattern only. The kB pattern has a
left-hand boundary and can be followed by further word characters. -/
inductive Token where
  | word (symbols : List Char)
  | other (c : Char)

def Token.chars : Token → List Char
  | .word cs => cs
  | .other c => [c]

private def wordChar (c : Char) := c.isAlphanum || c == '_'

def tokenize : List Char → List Token
  | [] => []
  | c::cs =>
    let rest := tokenize cs
    if wordChar c then
      match rest with
      | .word more :: xs => .word (c::more) :: xs
      | xs => .word [c] :: xs
    else .other c :: rest

theorem noLoss (cs : List Char) : (tokenize cs).flatMap Token.chars = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [tokenize]
    by_cases word : wordChar c
    · cases h : tokenize cs with
      | nil => simpa [h,word,Token.chars] using ih
      | cons t ts =>
        cases t <;> simp [h,word,Token.chars] at ih ⊢ <;> exact ih
    · simp [word,Token.chars,ih]

private def digits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit

private def mapped (signed : Bool) : List Token → List Char
  | [] => []
  | .other '-' :: .word cs :: xs =>
    let rest := mapped signed xs
    if digits cs then (if signed then ['N'] else ['-','0']) ++ rest
    else '-'::(cs ++ rest)
  | .word cs :: xs =>
    (if digits cs then [if signed then 'N' else '0'] else cs) ++ mapped signed xs
  | .other c :: xs => c::mapped signed xs

private def units : Token → List Char
  | .other c => [c]
  | .word cs =>
    if cs.head?.any Char.isDigit then
      let tail := cs.dropWhile Char.isDigit
      if tail.take 2 == ['k','B'] then 'N'::tail else cs
    else cs

def clean (s : String) :=
  String.ofList ((tokenize (mapped true (tokenize s.toList))).flatMap units)

def zero (s : String) := String.ofList (mapped false (tokenize s.toList))

/-- Greedy middle span selects the last slash in the line. The suffix is
anchored, nonempty and made entirely of lower-case ASCII letters or dots. -/
def shorten (s : String) : String := Id.run do
  let marker := "Foreign File: "
  let first :: rest := s.splitOn marker | return s
  let path := String.intercalate marker rest
  let some file := (path.splitOn "/").getLast? | return s
  if path.contains "/" && !file.isEmpty && file.toList.all (fun c => c.isLower || c == '.') then
    return first ++ marker ++ ".../" ++ file
  return s

/-- SQL NULL survives both CONTINUE tests. The outer option represents
control flow and the inner option represents a nullable returned row. -/
def filterLine : Option String → Option (Option String)
  | none => some none
  | some s =>
    let line := clean s
    if line.contains " Buffers: " || line == "Planning:" then none else some (some line)

theorem retainedNull : filterLine none = some none := rfl

theorem skipped_iff (s : String) : filterLine (some s) = none ↔
    (clean s).contains " Buffers: " = true ∨ clean s = "Planning:" := by
  simp [filterLine]
  grind

inductive Emitted : List (Option String) → List (Option String) → Prop where
  | done : Emitted [] []
  | skip (dropped : filterLine x = none) (next : Emitted xs ys) : Emitted (x::xs) ys
  | keep (selected : filterLine x = some y) (next : Emitted xs ys) : Emitted (x::xs) (y::ys)

theorem ordered (xs ys : List (Option String)) :
    Emitted xs ys ↔ xs.filterMap filterLine = ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; subst ys; exact .done
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | skip q rest => simp [q,(ih _).mp rest]
      | keep q rest => simp [q,(ih _).mp rest]
    · intro h
      subst ys
      cases q : filterLine x with
      | none => simp [q]; exact .skip q ((ih _).mpr rfl)
      | some y => simp [q]; exact .keep q ((ih _).mpr rfl)

def accumulate (initial : Option String) : List (Option String) → Option String
  | [] => initial
  | x :: xs => accumulate (do return (← initial) ++ zero (← x)) xs

theorem nullAccumulated (xs : List (Option String)) : accumulate none xs = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem nullAnywhere (before after : List (Option String)) (start : Option String) :
    accumulate start (before ++ none::after) = none := by
  induction before generalizing start with
  | nil => cases start <;> exact nullAccumulated after
  | cons _ _ ih => exact ih _

private def atom? (s : String) : Option String := do
  let t := s.trimAscii.toString
  if t == "-0" then return "0"
  guard (["0","true","false","null"].contains t)
  return t

/-- The accepted JSON fragment is a scalar primitive or a flat array of
such primitives. An absent SQL datum differs from a JSON null value. -/
def asJson? (value : Option String) : Option (Except String (Option String)) := do
  let some raw := value | return .ok none
  let s := raw.trimAscii.toString
  if ["","[","]","not json","truefalse"].contains s then return .error "22P02"
  if let some scalar := atom? s then return .ok (some scalar)
  guard (s.startsWith "[" && s.endsWith "]")
  let inner := ((s.drop 1).dropEnd 1).toString.trimAscii.toString
  if inner.isEmpty then return .ok (some "[]")
  let parts ← (inner.splitOn ",").mapM atom?
  return .ok (some ("[" ++ String.intercalate ", " parts ++ "]"))

inductive Item where
  | text (s : String)
  | int (n : Int)
  | flag (b : Bool)
  deriving BEq

def Item.output : Item → String
  | .text s => s
  | .int n => toString n
  | .flag b => toString b

private def short (s : String) :=
  s.utf8ByteSize ≤ 256 && s.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127)

private def cell? (type : ScalarType) : Advanced.Expr → Option (Option Item)
  | .null => some none
  | .cast .null t => do
    guard ((type == .text && t == ⟨.text,[]⟩) || (type == .int32 && t == ⟨.int,[]⟩) ||
      (type == .bool && t == ⟨.bool,[]⟩))
    return none
  | .literal (.int n) => do guard (type == .int32 && n ≤ 2147483647); return some (.int n)
  | .unary .neg (.literal (.int n)) => do
    guard (type == .int32 && n ≤ 2147483647)
    return some (.int (-(Int.ofNat n)))
  | .literal (.text s) | .cast (.literal (.text s)) ⟨.text,[]⟩ => do
    guard (type == .text && short s)
    return some (.text s)
  | .literal (.bool b) => do guard (type == .bool); return some (.flag b)
  | _ => none

private def rank (x y : Item) : Bool :=
  match x,y with
  | .text a,.text b => a ≤ b
  | .int a,.int b => a ≤ b
  | .flag a,.flag b => !a || b
  | _,_ => false

structure Order where
  desc : Bool
  nullsFirst : Bool

def Order.compare (o : Order) : Option Item → Option Item → Bool
  | none,none => true
  | none,_ => o.nullsFirst
  | _,none => !o.nullsFirst
  | some x,some y => if o.desc then rank y x else rank x y

def sort (order : Option Order) (xs : List (Option Item)) :=
  match order with
  | none => xs
  | some o => xs.mergeSort o.compare

theorem sameRows (o : Option Order) (xs : List (Option Item)) : (sort o xs).Perm xs := by
  cases o with
  | none => exact List.Perm.refl _
  | some order => exact List.mergeSort_perm _ _

theorem sameLength (o : Option Order) (xs : List (Option Item)) :
    (sort o xs).length = xs.length := (sameRows o xs).length_eq

theorem nullPair (o : Order) (x : Item) :
    o.compare none (some x) = o.nullsFirst ∧ o.compare (some x) none = !o.nullsFirst := ⟨rfl,rfl⟩

structure Rows where
  cells : List (Option Item)
  order : Option Order
  fromValues : Bool

def Rows.lines (r : Rows) := (sort r.order r.cells).map (fun v => v.map Item.output)

private def rows? (q : Advanced.Query) (t : ScalarType) : Option Rows := do
  guard ([ScalarType.int32,.bool,.text].contains t)
  if let .values rows := q.body then
    guard (1 ≤ rows.length && rows.length ≤ 64 && q == {body := .values rows,orderBy := q.orderBy})
    let cells ← rows.mapM fun row => do
      let [e] := row | none
      cell? t e
    let order ← match q.orderBy with
      | [] => some none
      | [⟨.literal (.int 1),.basic desc,nf⟩] => some (some (Order.mk desc (nf.getD desc)))
      | _ => none
    return ⟨cells,order,true⟩
  let .select s := q.body | none
  let [.expression e label] := s.items | none
  guard (label.all TableNamespace.idOK && q ==
    {body := .select {items := s.items,whereClause := s.whereClause}} &&
    (s.whereClause.isNone || s.whereClause == some (.literal (.bool true)) ||
      s.whereClause == some (.literal (.bool false))))
  let x ← cell? t e
  return ⟨if s.whereClause == some (.literal (.bool false)) then [] else [x],none,false⟩

structure Scan (q : Advanced.Query) where
  typed : Descriptor.Certificate .basicV37 [] [] q
  element : ScalarType
  width : typed.output.map (·.type.base) = [element]
  rows : Rows
  checked : rows? q element = some rows

def scan? (q : Advanced.Query) : Option (Scan q) := do
  let cert ← (Descriptor.check .basicV37 [] [] q 512).toOption
  let [ty] := cert.output.map (·.type.base) | none
  if width : cert.output.map (·.type.base) = [ty] then
    match computed : rows? q ty with
    | some rows => return ⟨cert,ty,width,rows,computed⟩
    | none => none
  none

private def analyzeOption := ExplainOption.setting "analyze" .omitted
private def costs := ExplainOption.setting "costs" (.text "off")
private def summary := ExplainOption.setting "summary" (.text "off")
private def timing := ExplainOption.setting "timing" (.text "off")

def options : Consumer → List ExplainOption
  | .discard | .file | .clean | .accumulate | .projected _ _ false => []
  | .estimates => [analyzeOption]
  | .projected _ _ true | .missing _ => [analyzeOption,.format .json]
  | .traversal => [analyzeOption,costs,summary,timing,.format .json]
  | .merge => [analyzeOption,timing,summary,costs]
  | _ => [analyzeOption,costs,summary,timing]

private def one? (sql : String) : Option Advanced.Statement := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains ';' && !sql.contains '\u0000')
  let parsed ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  (Advanced.parse sql).toOption

inductive Parsed (sql : String) (target : Consumer) (q : Advanced.Query) where
  | direct (source : one? sql = some (.query q)) (plain : options target = [])
  | explain (source : one? sql = some (.explain opts q)) (agrees : opts = options target)
      (child : ExplainContract.Certificate .basicV37 [] [] (.explain opts q))

def parse? (sql : String) (target : Consumer) :
    Option ((q : Advanced.Query) × Parsed sql target q) := do
  match source : one? sql with
  | some (.query q) =>
    if h : options target = [] then return ⟨q,.direct source h⟩
    none
  | some (.explain opts q) =>
    if h : opts = options target then
      let child ← (ExplainContract.check .basicV37 [] [] opts q 512).toOption
      return ⟨q,.explain source h child⟩
    none
  | _ => none

/-- A sort's memory consumption is deliberately left open. Two consumers
erase it under their checked patterns. The others have no text-row result
for a sorted input because they preserve this planner-dependent quantity. -/
private def memory? : Consumer → Option String
  | .merge => some "xxx"
  | .memory => some "NNkB"
  | _ => none

def key (o : Order) :=
  let direction := if o.desc then " DESC" else ""
  let nulls := if o.nullsFirst == o.desc then "" else
    if o.nullsFirst then " NULLS FIRST" else " NULLS LAST"
  "  Sort Key: column1" ++ direction ++ nulls

def node (r : Rows) :=
  if r.cells.length ≤ 1 then "Result" else if r.order.isSome then "Sort" else "Values Scan"

private def annotation (c : Consumer) (n : Nat) : String :=
  let rows := if c == .parallel then "N" else toString n
  let loops := if c == .parallel || c == .memo then "N" else "1"
  s!" (actual rows={rows} loops={loops})"

def planLines? (target : Consumer) (r : Rows) : Option (List String) := do
  let suffix := annotation target r.cells.length
  if r.cells.length ≤ 1 then
    return ["Result" ++ suffix] ++ (if r.cells.isEmpty then ["  One-Time Filter: false"] else [])
  let scan := "Values Scan on \"*VALUES*\"" ++ suffix
  let some o := r.order | return [scan]
  return ["Sort" ++ suffix,key o,"  Sort Method: quicksort  Memory: " ++ (← memory? target),
    "  ->  " ++ scan]

theorem preservedMemory (r : Rows) (many : 1 < r.cells.length) (order : r.order = some o) :
    planLines? .memo r = none ∧ planLines? .parallel r = none := by
  simp [planLines?,order,Nat.not_le.mpr many,memory?]

private def emit (xs : List (Option String)) : CursorEntry.Outcome :=
  .rows (xs.map fun x => [x])

def finish? (target : Consumer) (t : ScalarType) (r : Rows) : Option CursorEntry.Outcome := do
  match target with
  | .discard => return .void
  | .file => return emit (r.lines.map fun x => x.map shorten)
  | .clean => return emit (r.lines.filterMap filterLine)
  | .accumulate =>
    match ← asJson? (accumulate (some "") r.lines) with
    | .ok v => return emit [v]
    | .error state => return .failure state
  | .estimates =>
    let n := toString r.cells.length
    let predicted := if r.cells.isEmpty then "1" else n
    return .rows [[some predicted,some n]]
  | .traversal => return emit [some "[]"]
  | .projected _ _ false =>
    if t = .text then return emit r.lines
    return .failure "42804"
  | .projected _ _ true => return .plan
  | .missing _ => return .failure "42883"
  | .memo | .parallel | .memory | .merge =>
    return emit ((← planLines? target r).map some)

theorem estimate (r : Rows) (nonempty : r.cells ≠ []) :
    finish? .estimates ty r =
      some (.rows [[some (toString r.cells.length),some (toString r.cells.length)]]) := by
  simp [finish?,nonempty]

theorem badProjection (r : Rows) (h : ty ≠ ScalarType.text) :
    finish? (.projected a b false) ty r = some (.failure "42804") := by
  simp [finish?,h]

/-- Only a closed search path and exact local registry admit a missing
function conclusion. The input values for this projection contain no
independent claim about the output, execution plan or row count. -/
private def closure? (schema : String) (r : Routine) (callee : Name) : Option String := do
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.searchPath == ["pg_catalog","public"] && reg.dropConditions.isNone &&
    reg.definitions == [{r with schema := some "public"}] &&
    obj.get? "plpgsqlRoutineAbsence" == some (Json.mkObj [("name",toJson callee),
      ("complete",toJson true),("visibleType",toJson false),("publicUsage",toJson true)]))
  return (Json.obj ((obj.erase "plpgsqlRoutineAbsence").erase "routineRegistry")).compress

private def snapshot? (schema : String) (r : Routine) (t : Template) : Option String :=
  match t.consumer with
  | .missing fn => closure? schema r fn
  | _ => some schema

private def argument? (schema : String) : Option (Option String) := do
  let doc ← (Json.parse schema).toOption
  let args ← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption
  match ← args[0]? with
  | .null => return none
  | .str s => return some s
  | _ => none

structure Application {r : Routine} (w : Open r) (schema : String) where
  actual : String
  checked : snapshot? schema r w.template = some actual
  input : Option String
  supplied : argument? actual = some input
  plan : CursorEntry.Plan
  bound : CursorEntry.plan? actual r = some plan
  sql : String
  command : plan.command = some sql
  generated : w.template.head.bind input = some sql

def apply? {r : Routine} (w : Open r) (schema : String) : Option (Application w schema) := do
  match checked : snapshot? schema r w.template with
  | none => none
  | some actual =>
    match supplied : argument? actual, bound : CursorEntry.plan? actual r with
    | some input, some plan =>
      match generated : w.template.head.bind input with
      | none => none
      | some sql =>
        if command : plan.command = some sql then
          return ⟨actual,checked,input,supplied,plan,bound,sql,command,generated⟩
        none
    | _,_ => none

theorem Application.sameCommand {w : Open r} (a : Application w schema) :
    a.plan.command = w.template.head.bind a.input := a.command.trans a.generated.symm

structure Entry (schema : String) (r : Routine) where
  witness : Open r
  applied : Application witness schema
  query : Advanced.Query
  statement : Parsed applied.sql witness.template.consumer query
  scan : Scan query
  outcome : CursorEntry.Outcome
  interpreted : finish? witness.template.consumer scan.element scan.rows = some outcome

def check? (schema : String) (r : Routine) : Option (Entry schema r) := do
  let w ← certify r
  let a ← apply? w schema
  let ⟨q,parse⟩ ← parse? a.sql w.template.consumer
  let s ← scan? q
  match done : finish? w.template.consumer s.element s.rows with
  | none => none
  | some v => return ⟨w,a,q,parse,s,v,done⟩

def Open.instantiate {r : Routine} (w : Open r) {schema : String} (a : Application w schema)
    (valid : Parsed a.sql w.template.consumer q) (s : Scan q)
    (done : finish? w.template.consumer s.element s.rows = some v) :
    Entry schema r :=
  ⟨w,a,q,valid,s,v,done⟩

def Consumer.name : Consumer → String
  | .discard => "discard"
  | .file => "foreign-file"
  | .clean => "number-filter"
  | .accumulate => "json-accumulator"
  | .memory => "sort-memory"
  | .memo => "memoize"
  | .merge => "merge"
  | .parallel => "parallel"
  | .traversal => "plan-traversal"
  | .estimates => "row-estimates"
  | .missing _ => "function-lookup"
  | .projected _ _ false => "return-text"
  | .projected _ _ true => "return-plan"

private def requirements : Consumer → List String
  | .missing f => ["An error at the first consumer assignment needs a closed lookup for " ++ f ++ "(json), including same-name types."]
  | .projected .. => ["Supply the initial active transaction and stock planner settings. The caller must be allowed to SET them."]
  | .file | .clean | .accumulate => ["Supply a single typed column. Text substitutions use printable ASCII under C collation. Empty input and SQL NULL have distinct outcomes."]
  | .memo | .parallel => ["A sort can report an unknown memory value. Leave the text result open in that case."]
  | _ => []

def conditions := [
  "First invocation after successful registration in PostgreSQL 16.15 with stock built-ins, pg_catalog before public, UTF8, C collation and sufficient resources. No shadowing, extra diagnostics, cancellations or hooks.",
  "Use a serial Result or literal Values Scan in source order, with an optional in-memory quicksort on the first column. No parallel worker, JIT, incremental sort or nonstandard EXPLAIN output."]

def Open.report (w : Open r) : Json :=
  let (operation,lead) := match w.template.head with
    | .argument => ("argument","")
    | .concat lead => ("concat",lead)
    | .format lead => ("format",lead)
  Json.mkObj [("kind","cursor-consumer"),("stage","function-invocation"),("invocation","unresolved"),
    ("operation",toJson operation),("lead",toJson lead),("consumer",toJson w.template.consumer.name),
    ("booleanFlag",toJson w.template.flag.isSome),("conditions",toJson conditions),
    ("obligations",toJson (["Supply the evaluated text argument and any Boolean flag. Concatenation propagates NULL and format %s substitutes empty text.",
      "Parse and describe the entire command in its own SQL namespace. A valid command shape does not establish that the cursor or its assignments succeed."] ++
      requirements w.template.consumer))]

def Entry.issue (e : Entry schema r) : Option Diagnostic :=
  match e.outcome with
  | .failure code => some ⟨"postgresql." ++ code,"The supplied dynamic cursor fails at the checked consumer"⟩
  | _ => none

def Entry.report (e : Entry schema r) : Json :=
  let c := e.witness.template.consumer
  let fields := match e.outcome with
    | .rows rows => [("rows",toJson rows)]
    | .void => [("void",toJson true)]
    | .plan => [("planNode",toJson (node e.scan.rows))]
    | .failure _ => []
    | .absent name answer => [("absent",toJson name),("value",toJson answer)]
  let effects := match c,e.outcome with
    | .projected _ _ _,.failure _ => []
    | .projected seq bitmap _,_ =>
      [("enable_seqscan",toJson seq),("enable_bitmapscan",toJson bitmap)]
    | _,_ => []
  let state := match e.outcome with | .failure code => code | _ => "00000"
  Json.mkObj ([("stage",toJson "function-invocation"),("consumer",toJson c.name),
    ("sqlstate",toJson state),("conditions",toJson (conditions ++ requirements c)),
    ("inputRows",toJson e.scan.rows.cells.length)] ++ fields ++ effects)

def Entry.obligations (e : Entry schema r) := conditions ++ requirements e.witness.template.consumer

end SQLean.PLpgSQL.CursorTransfer
