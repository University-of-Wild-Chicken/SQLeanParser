import SQLean.PLpgSQL.TriggerBranch
import SQLean.CallContract.Json
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types
import SQLean.AdvancedParser
import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.SelectContract.LiteralInput

/-! Value transfer for a single installed ordinary row trigger. The current
OLD and NEW records, trigger depth, visible relation absences and pg_trigger
metadata are supplied at the firing. This is distinct from installing the
routine and from checking every command against an unvalued descriptor. -/
namespace SQLean.PLpgSQL.TriggerTransfer
open Advanced SelectContract TriggerSite
open Lean (Json toJson)

/-- An unmodified bpchar datum has no width limit. Bare SQL CHAR is
already represented by the type checker as a width of one. -/
structure CharacterField where
  fixed : Bool
  width : Option Nat
  deriving BEq

namespace CharacterField

def fromType? : ScalarType → Option CharacterField
  | .varchar [] => some ⟨false,none⟩
  | .varchar [n] => some ⟨false,some n⟩
  | .char [] => some ⟨true,none⟩
  | .char [n] => some ⟨true,some n⟩
  | _ => none

/-- In an assignment, excess U+0020 spaces may be discarded, but any
other excess character causes 22001. Widths count characters, not bytes. -/
def fit (fixed : Bool) (width : Nat) (s : String) : Option String :=
  if (s.toList.drop width).all (· == ' ') then
    some (String.ofList (s.toList.take width ++ List.replicate (if fixed then width - s.length else 0) ' '))
  else none

theorem fit_failure (fixed : Bool) (width : Nat) (s : String) :
    fit fixed width s = none ↔ ∃ c ∈ s.toList.drop width, c ≠ ' ' := by
  simp [fit,List.all_eq_true]

theorem fit_length {fixed : Bool} {width : Nat} {s out : String} (h : fit fixed width s = some out) :
    out.length = if fixed then width else min width s.length := by
  unfold fit at h
  split at h
  · cases h
    cases fixed <;> simp [String.length_toList] <;> omega
  · contradiction

theorem varying_exact {width : Nat} {s : String} (h : s.length ≤ width) :
    fit false width s = some s := by
  have len : s.toList.length ≤ width := by simpa [String.length_toList] using h
  simp [fit,List.drop_eq_nil_of_le len,List.take_of_length_le len]

/-- Concatenation converts bpchar to text, removing only trailing ASCII
blanks. The original image still retains all of the stored padding. -/
def asText (field : CharacterField) (s : String) : String :=
  if field.fixed then (s.dropEndWhile (· == ' ')).toString else s

def acceptsImage (field : CharacterField) (s : String) : Bool :=
  field.width.all fun n => if field.fixed then s.length == n else s.length ≤ n

end CharacterField

/-- SQL NULL retains its declared field type. Errors are values of a
reached assignment or expression, never substitutes for missing evidence. -/
inductive Datum where
  | integer (n : Option Int)
  | text (s : Option String)
  | character (field : CharacterField) (s : Option String)
  | date (ymd : Option String)
  | boolean (b : Option Bool)
  | vector (xs : Option (List String))
  | fault (sqlstate : String)
  deriving BEq

abbrev Row := List (Name × Datum)

def Datum.json : Datum → Json
  | .integer n => toJson n
  | .text s | .date s | .character _ s => toJson s
  | .boolean b => toJson b
  | .vector xs => toJson xs
  | .fault _ => .null

def Datum.output : Datum → Option String
  | .integer n => n.map toString
  | .text s | .date s | .character _ s => s
  | .boolean b => b.map (fun x => if x then "t" else "f")
  | .fault _ | .vector _ => none

def Datum.nul : Datum → Datum
  | .integer _ => .integer none
  | .text _ => .text none
  | .character field _ => .character field none
  | .date _ => .date none
  | .boolean _ => .boolean none
  | .vector _ => .vector none
  | .fault s => .fault s

def Datum.asText? : Datum → Option (Option String)
  | .character field value => some (value.map field.asText)
  | .text value => some value
  | _ => none

/-- PostgreSQL also allows int4 on either side of a text operand, using
the decimal output function. A pair of integers has no such operator. -/
def concatenate? (a b : Datum) : Option Datum := do
  let (x,y) ← match a,b with
    | .integer n,.text s => some (n.map toString,s)
    | .text s,.integer n => some (s,n.map toString)
    | _,_ => do pure (← a.asText?,← b.asText?)
  return .text (do return (← x) ++ (← y))

theorem concatenate_integer (n : Int) (s : String) :
    concatenate? (.integer (some n)) (.text (some s)) =
      some (.text (some (toString n ++ s))) := rfl

theorem concatenate_null_integer (s : Option String) :
    concatenate? (.integer none) (.text s) = some (.text none) := rfl

def CharacterField.assign (field : CharacterField) (value : Option String) : Datum :=
  match field.width, value with
  | some n, some s =>
    match CharacterField.fit field.fixed n s with
    | none => .fault "22001"
    | some result => .character field (some result)
  | _, _ => .character field value

theorem CharacterField.overflow (fixed : Bool) (n : Nat) (s : String) :
    CharacterField.assign ⟨fixed,some n⟩ (some s) = .fault "22001" ↔
      ∃ c ∈ s.toList.drop n, c ≠ ' ' := by
  rw [← CharacterField.fit_failure fixed]
  unfold assign
  cases h : CharacterField.fit fixed n s <;> simp [h]

theorem CharacterField.assigned_size (field : CharacterField) (source target : Option String)
    (success : field.assign source = .character field target) :
    target.all field.acceptsImage = true := by
  rcases field with ⟨fixed,_ | n⟩
  · cases target <;> simp [acceptsImage]
  cases source with
  | none =>
    simp [assign] at success
    simp [← success]
  | some s =>
    cases h : fit fixed n s with
    | none => simp [assign,h] at success
    | some result =>
      simp [assign,h] at success
      have len := fit_length h
      cases fixed <;> simp [← success,acceptsImage,len,Nat.min_le_left]

def rowJson (row : Row) : Json := Json.mkObj (row.map fun (n,v) => (n,v.json))

private def isoDay (s : String) : Bool := Id.run do
  let [y,m,d] := s.splitOn "-" | return false
  return y.length == 4 && m.length == 2 && d.length == 2 &&
    (y ++ m ++ d).toList.all Char.isDigit && LiteralInput.classify .date s == .accepted

private def simpleText (s : String) : Bool :=
  s.length ≤ 1024 && s.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127)

private def cell? (ty : ScalarType) (j : Json) : Option Datum := do
  if let some field := CharacterField.fromType? ty then
    -- Bound padding allocation independently of the incoming value.
    guard (!field.fixed || field.width.all (· ≤ 4096))
    if j == .null then return .character field none
    let s ← j.getStr?.toOption
    guard (s.length ≤ 4096 && s.toList.all (fun c => 32 ≤ c.toNat && c.toNat != 127) &&
      field.acceptsImage s)
    return .character field (some s)
  if ty == .date then
    if j == .null then return .date none
    let s ← j.getStr?.toOption
    guard (isoDay s)
    return .date (some s)
  match ← TriggerBranch.decodeCell ty j with
  | .integer n => return .integer (some n)
  | .text s => guard (simpleText s); return .text (some s)
  | .null => return if ty == .int32 then .integer none else .text none

private def readRow? (cols : List OutputColumn) (present : Bool) (j : Json) : Option Row := do
  let cells ← if present then do
    let values ← j.getArr?.toOption
    guard (values.size == cols.length)
    pure values.toList
  else do
    guard (j == .null)
    pure (List.replicate cols.length Json.null)
  (cols.zip cells).mapM fun (c,x) => do return (c.name,← cell? c.type.base x)

structure Target where
  name : Name
  fields : Row
  rows : List Row
  counts : List Nat := []

def Target.report (t : Target) : Json :=
  Json.mkObj [("schema","public"),("name",toJson t.name),("counts",toJson t.counts),
    ("rows",toJson (t.rows.map rowJson))]

/-- Only a separate, ordinary, unconstrained relation visible under
the referenced name. The closed table values are indexed by its catalog
descriptor. A repeated input row is retained as a repeated row. -/
private def target? (catalog : Catalog) (site : Site) (j : Json) : Option Target := do
  let name ← (j.getObjValAs? String "name").toOption
  let data ← (j.getObjVal? "rows").toOption
  let rows ← data.getArr?.toOption
  guard (j == Json.mkObj [("name",toJson name),("schema","public"),("complete",toJson true),("rows",data)] &&
    name != site.table && !["old","new"].contains name && RoutineContract.exactIdentifier name &&
    !name.startsWith "pg_" && rows.size ≤ 64)
  let [table] := catalog.filter (·.matchesReference name) | none
  guard (table.schema == some "public" && table.keys.isEmpty && table.columnCollations.isEmpty &&
    table.columns.all (fun c => c.nullable != some false && c.defaultValue.isNone))
  let cols ← tableRow? catalog (some "public") name
  guard (!cols.isEmpty && cols.length ≤ 64 && cols.all (fun c =>
    (CharacterField.fromType? c.type.base).isNone &&
    !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains c.name))
  let fields ← readRow? cols false .null
  let values ← rows.toList.mapM (readRow? cols true)
  return {name,fields,rows := values}

structure Frame where
  old : Row
  current : Row
  locals : Row := []
  notices : List String := []
  warnings : List String := []
  target : Option Target := none
  found : Bool := false

structure Environment where
  site : Site
  binding : TriggerSite.Binding
  depth : Nat
  absent : List Name
  callee : Option Name := none

def Environment.available (e : Environment) : Name → Bool
  | "old" => e.site.operation != "insert"
  | "new" => e.site.operation != "delete"
  | _ => false

def Frame.row? (f : Frame) : Name → Option Row
  | "new" => some f.current
  | "old" => some f.old
  | _ => none

private def simpleName (s : String) : Bool :=
  TableNamespace.idOK s && s.toList.head?.any (fun c => c.isLower || c == '_') &&
    s.toList.all (fun c => c.isLower || c.isDigit || c == '_') && (PostgresGrammar.Generated.keyword s).isNone

/-- A complete public registry containing only this installed routine and
a separate check for a same-name type. Absence of tables alone gives no
information about an unqualified procedure or function name. -/
private def closure? (doc : Json) (r : Routine) : Option (Json × Option Name) := do
  let obj ← doc.getObj?.toOption
  let some fact := obj.get? "plpgsqlRoutineAbsence" | return (doc,none)
  let fn ← (fact.getObjValAs? String "name").toOption
  let some reg ← (CallContract.decodeRegistry doc.compress).toOption | none
  guard (r.schema.all (· == "public") && simpleName fn && fn != r.name &&
    !InitialCatalog.routineNames.contains fn && !InitialCatalog.catalogNames.contains fn &&
    reg.searchPath == ["pg_catalog","public"] && reg.dropConditions.isNone &&
    reg.definitions == [{r with schema := some "public"}] &&
    fact == Json.mkObj [("name",toJson fn),("complete",toJson true),("visibleType",toJson false),
      ("publicUsage",toJson true)])
  return (Json.obj ((obj.erase "plpgsqlRoutineAbsence").erase "routineRegistry"),some fn)

private def decode? (catalog : Catalog) (r : Routine) (site : Site) (doc : Json) :
    Option (Environment × Frame) := do
  let (doc,callee) ← closure? doc r
  let tables ← (doc.getObjVal? "tables").toOption
  let invocation ← (doc.getObjVal? "triggerInvocation").toOption
  let base := Json.mkObj [("tables",tables),("triggerInvocation",invocation)]
  guard (tableInput catalog base site)
  let binding ← binding? r site (← (doc.getObjVal? "triggerBinding").toOption)
  let depth ← (doc.getObjValAs? Nat "triggerDepth").toOption
  let input ← (doc.getObjVal? "triggerImages").toOption
  let old ← (input.getObjVal? "old").toOption
  let current ← (input.getObjVal? "new").toOption
  let absent ← (input.getObjValAs? (List Name) "absentTargets").toOption
  let images := Json.mkObj [("old",old),("new",current),("absentTargets",toJson absent)]
  let extra := (doc.getObjVal? "triggerRelation").toOption
  let target ← extra.mapM (target? catalog site)
  guard (doc == Json.mkObj ([("tables",tables),("triggerInvocation",invocation),
    ("triggerBinding",binding.record r site),("triggerImages",images),("triggerDepth",toJson depth)] ++
    extra.toList.map (fun value => ("triggerRelation",value))))
  guard (1 ≤ depth && depth ≤ 128 && absent.eraseDups == absent && absent.all
    (fun n => RoutineContract.exactIdentifier n && !n.startsWith "pg_" && !catalog.any (·.name == n)))
  let cols ← tableRow? catalog (some site.schema) site.table
  guard (cols.length ≤ 64 && (cols.map (·.name)).eraseDups == cols.map (·.name) &&
    cols.all (fun c => !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains c.name))
  let [table] := catalog.filter (·.matchesReference site.table (some site.schema)) | none
  guard (table.columnCollations.isEmpty)
  let e : Environment := ⟨site,binding,depth,absent,callee⟩
  return (e,{old := ← readRow? cols (e.available "old") old,
             current := ← readRow? cols (e.available "new") current, target})

def bounded (n : Int) : Datum :=
  if -2147483648 ≤ n ∧ n ≤ 2147483647 then .integer (some n) else .fault "22003"

theorem overflow (n : Int) : bounded n = .fault "22003" ↔
    n < -2147483648 ∨ 2147483647 < n := by
  unfold bounded
  split <;> simp <;> omega

def arithmetic (op : Int → Int → Int) (x y : Option Int) : Datum :=
  match x,y with
  | some a,some b => bounded (op a b)
  | _,_ => .integer none

theorem strict (op : Int → Int → Int) (x : Option Int) :
    arithmetic op x none = .integer none ∧ arithmetic op none x = .integer none := by
  cases x <;> exact ⟨rfl,rfl⟩

/-- PostgreSQL's record output omits NULL cells. Empty strings and fields
with punctuation require quoting and both backslashes and quotes double. -/
private def escapeCell (d : Datum) : String := Id.run do
  let some s := d.output | return ""
  if s.isEmpty || s.toList.any (fun c => [' ','(',')',',','"','\\'].contains c) then
    return "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\"\"" ++ "\""
  return s

def recordText (row : Row) := "(" ++ String.intercalate "," (row.map (escapeCell ·.2)) ++ ")"

def Environment.variable (e : Environment) (f : Frame) : Name → Option Datum
  | "found" => some (.boolean (some f.found))
  | "tg_name" => some (.text (some e.binding.triggerName))
  | "tg_op" => some (.text (some e.site.operation.toUpper))
  | "tg_when" => some (.text (some e.site.timing.toUpper))
  | "tg_level" => some (.text (some "ROW"))
  | "tg_table_name" | "tg_relname" => some (.text (some e.site.table))
  | "tg_table_schema" => some (.text (some e.site.schema))
  | "tg_nargs" => some (.integer (some e.binding.arguments.length))
  | n => f.locals.lookup n

/-- The permitted format strings have one uniform placeholder and no
positional flags. RAISE prints <NULL> where format('%s',...) prints empty. -/
def fill (hole nullText template : String) (xs : List Datum) : Option String := do
  let first :: rest := template.splitOn hole | none
  guard (rest.length == xs.length && !template.contains "%%" &&
    (first::rest).all (fun s => !s.contains '%') && xs.all (fun x => !(x matches .fault _ | .vector _)))
  return first ++ String.join ((xs.zip rest).map fun (x,s) => x.output.getD nullText ++ s)

private def cmp (op : BinOp) (a b : Option String) : Option Datum := do
  guard ([BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op)
  let value : Option Bool := do
    let x ← a
    let y ← b
    return match op with
      | .eq => x == y | .ne => x != y | .lt => x < y | .le => x ≤ y
      | .gt => y < x | _ => y ≤ x
  return .boolean value

private def binary (op : BinOp) : Datum → Datum → Option Datum
  | .integer a,.integer b =>
    match op with
    | .add => some (arithmetic (· + ·) a b)
    | .sub => some (arithmetic (· - ·) a b)
    | .mul => some (arithmetic (· * ·) a b)
    | .mod => if b == some 2 then some (arithmetic Int.tmod a b) else none
    | .eq | .ne => cmp op (a.map toString) (b.map toString)
    | _ => none
  | .text a,.text b => if op == .eq || op == .ne then cmp op a b else none
  | .date a,.date b => cmp op a b
  | .boolean a,.boolean b =>
    match op with
    | .and => some (.boolean (if a == some false || b == some false then some false else b.bind fun _ => a))
    | .or => some (.boolean (if a == some true || b == some true then some true else b.bind fun _ => a))
    | _ => none
  | _,_ => none

/-- PostgreSQL bpchar comparison ignores trailing blanks, including for
unbounded pg_catalog.bpchar. Preserve the original row for RETURN NEW. -/
def Datum.comparisonValue : Datum → Datum
  | .character field s => .character field (s.map field.asText)
  | x => x

private def comparisonRow (row : Row) := row.map (fun (n,v) => (n,v.comparisonValue))

/-- ROW equality is a conjunction of nullable comparisons, whereas
IS DISTINCT FROM is total on these same typed fields. -/
def rowEq : List (Datum × Datum) → Option Bool
  | [] => some true
  | (a,b)::tail =>
    if a.output.isNone || b.output.isNone then
      if rowEq tail == some false then some false else none
    else if a.comparisonValue == b.comparisonValue then rowEq tail else some false

theorem nullPair : rowEq [(.text none,.text none)] = none := rfl

theorem differenceAfterNull :
    rowEq [(.integer none,.integer none),(.integer (some 1),.integer (some 2))] = some false := rfl

private def interpolate (e : Environment) (f : Frame) (expr : Advanced.Expr)
    (eval : Advanced.Expr → Option Datum) : Option Datum := do
  if let .column none image none := expr then
    if let some record := f.row? image then
      return .text (if e.available image then some (recordText record) else none)
  eval expr

private def textLiteral? : Advanced.Expr → Option String
  | .literal (.text s) => some s
  | _ => none

/-- Only CASE with scalar text arms and no effects is supported here.
Check all arms before selecting one to avoid hiding planning obligations. -/
private def eval (e : Environment) (f : Frame) : Nat → Advanced.Expr → Option Datum
  | 0,_ => none
  | _+1,.literal (.text s) => some (.text (some s))
  | _+1,.literal (.int n) => do
    guard (n ≤ 2147483647)
    return .integer (some n)
  | _+1,.literal (.bool b) => some (.boolean (some b))
  | _+1,.column none n none => e.variable f n
  | _+1,.column (some owner) n none => do
    let row ← f.row? owner
    row.lookup n
  | _+1,.call ["pg_trigger_depth"] [] => some (.integer (some e.depth))
  | _+1,.subscript (.column none "tg_argv" none) [.index (.literal (.int n))] => do
    guard (n ≤ 32767)
    return .text e.binding.arguments[n]?
  | _+1,.cast (.literal (.text s)) ⟨.date,[]⟩ => do
    guard (isoDay s)
    return .date (some s)
  | _+1,.cast (.pgScalar (.recordStar [image]) []) ⟨.text,[]⟩ => do
    guard (e.available image)
    let row ← f.row? image
    return .text (some (recordText row))
  | _+1,.cast (.column none "tg_relid" none) t => do
    guard (isRegclassTarget t && e.site.schema == "public" && simpleName e.site.table)
    return .text (some e.site.table)
  | _+1,.cast (.literal (.text "{}")) ⟨.array .text,[]⟩ => some (.vector (some []))
  | n+1,.call ["array_append"] [a,b] => do
    let .vector data ← eval e f n a | none
    let .text (some x) ← eval e f n b | none
    return .vector (some (data.getD [] ++ [x]))
  | n+1,.call ["array_to_string"] [a,.literal (.text separator)] => do
    let .vector data ← eval e f n a | none
    return .text (data.map (String.intercalate separator))
  | n+1,.cast arg ⟨.text,[]⟩ => do
    let value ← eval e f n arg
    guard (!(value matches .boolean _ | .fault _ | .vector _))
    if let .character field s := value then return .text (s.map field.asText)
    return .text value.output
  | n+1,.unary .not arg => do
    let .boolean b ← eval e f n arg | none
    return .boolean (b.map not)
  | n+1,.isNull arg neg => do
    let value ← eval e f n arg
    guard (!(value matches .fault _ | .vector _))
    return .boolean (some (value.output.isNone != neg))
  | _+1,.binary .eq (.row [.pgScalar (.recordStar [a]) []]) (.row [.pgScalar (.recordStar [b]) []]) => do
    guard (e.available a && e.available b)
    let left ← f.row? a
    let right ← f.row? b
    return .boolean (rowEq ((left.map Prod.snd).zip (right.map Prod.snd)))
  | _+1,.distinctFrom (.row [.pgScalar (.recordStar [a]) []]) (.row [.pgScalar (.recordStar [b]) []]) neg => do
    guard (e.available a && e.available b)
    let left ← f.row? a
    let right ← f.row? b
    return .boolean (some ((comparisonRow left != comparisonRow right) != neg))
  | n+1,.distinctFrom a b neg => do
    let left ← eval e f n a
    let right ← eval e f n b
    guard (left.nul == right.nul && !(left matches .fault _ | .vector _))
    return .boolean (some ((left.comparisonValue != right.comparisonValue) != neg))
  | n+1,.binary op a b => do binary op (← eval e f n a) (← eval e f n b)
  | n+1,.concat a b => do
    concatenate? (← eval e f n a) (← eval e f n b)
  | n+1,.inList a xs => do
    let .text x ← eval e f n a | none
    let items ← xs.mapM textLiteral?
    guard (!items.isEmpty)
    return .boolean (x.map items.contains)
  | n+1,.call ["substr"] [arg,.literal (.int 1),.literal (.int count)] => do
    guard (count ≤ 2147483647)
    let .text s ← eval e f n arg | none
    return .text (s.map (fun v => (v.take count).toString))
  | n+1,.call ["format"] (.literal (.text fmt) :: args) => do
    let xs ← args.mapM (fun x => interpolate e f x (eval e f n))
    return .text (some (← fill "%s" "" fmt xs))
  | n+1,.caseExpr none arms none => do
    let choices ← arms.mapM fun (pred,result) => do
      let .boolean b ← eval e f n pred | none
      let .text value ← eval e f n result | none
      return (b,value)
    return .text ((choices.find? (fun (b,_) => b == some true)).bind Prod.snd)
  | _,_ => none

/-- I/O fallback for assignment to int4. Do not treat a Boolean spelling
as 0 or 1. Values outside the reviewed input language remain open. -/
def intInput? : Option String → Option Datum
  | none => some (.integer none)
  | some s => do
    match LiteralInput.classify .int32 s with
    | .accepted =>
      let x ← s.toInt?
      return bounded x
    | .refused state => return .fault state
    | .outside => none

private def coerce? (target : Datum) (source : Datum) : Option Datum := do
  match target,source with
  | _,.fault state => return .fault state
  | .integer _,.integer _ | .text _,.text _ | .date _,.date _ | .vector _,.vector _ => return source
  -- A direct bpchar assignment keeps the stored blanks when the target
  -- has no typmod. Only a conversion to text or varchar strips padding.
  | .character field _,.character prior value =>
    return field.assign (if field.fixed then value else value.map prior.asText)
  | .character field _,_ => return field.assign (← source.asText?)
  | .text _,.character field s => return .text (s.map field.asText)
  | .integer _,.text s => intInput? s
  | .integer _,.boolean b => return if b.isNone then .integer none else .fault "22P02"
  | .text _,.integer _ => return .text source.output
  | _,_ => none

private def initialize? (e : Environment) (f : Frame) : List PLDeclaration → Option (Except String Frame)
  | [] => some (.ok f)
  | d :: ds => do
    let (name,ty,expr) ← match d with
      | .scalar decl => do
        guard (!decl.constant && !decl.notNull)
        let t ← if decl.type == ⟨.text,[]⟩ then some (Datum.text none)
          else if decl.type == ⟨.int,[]⟩ then some (.integer none)
          else if decl.type == ⟨.array .text,[]⟩ then some (.vector none) else none
        pure (decl.name,t,decl.initializer)
      | _ => none
    guard (localNameValid name && !name.startsWith "tg_" && !name.startsWith "$" &&
      !["old","new","found","sqlstate","sqlerrm"].contains name && (f.locals.lookup name).isNone)
    let v ← match expr with
      | none => some ty
      | some x => do coerce? ty (← eval e f 32 x)
    if let .fault code := v then return .error code
    initialize? e {f with locals := (name,v)::f.locals} ds

def replace (row : Row) (n : Name) (v : Datum) : Row :=
  row.map fun (name,old) => (name,if name == n then v else old)

theorem replaceWidth (row : Row) (n : Name) (v : Datum) :
    (replace row n v).map Prod.fst = row.map Prod.fst := by
  simp [replace,List.map_map,Function.comp_def]

theorem replaces (row : Row) (n : Name) (v old : Datum) (found : row.lookup n = some old) :
    (replace row n v).lookup n = some v := by
  induction row with
  | nil => simp at found
  | cons x xs ih =>
    rcases x with ⟨name,value⟩
    by_cases h : name = n
    · subst name; simp [replace]
    · have different : (n == name) = false := by simp [Ne.symm h]
      simp [List.lookup,different] at found
      simpa [replace,List.lookup,different] using ih found

inductive Signal where
  | returned (image : Option Name)
  | failed (sqlstate : String)
  deriving BEq

structure Outcome where
  frame : Frame
  signal : Signal

structure Config where
  frame : Frame
  queue : List PLProgram

inductive Move where
  | advance (next : Config)
  | halt (outcome : Outcome)

private def failure (f : Frame) (code : String) := Move.halt ⟨f,.failed code⟩

/-- In a WHERE conjunction each strict equality must be true. SQL NULL
on either side filters the row, including when both sides are NULL. -/
structure Comparison where
  column : Name
  image : Datum

def matchesAll (tests : List Comparison) (row : Row) : Bool :=
  tests.all fun t => t.image.output.isSome && row.lookup t.column == some t.image

theorem nullTest (n : Name) (img : Row) (rest : List Comparison) :
    matchesAll (⟨n,.text none⟩::rest) img = false := by simp [matchesAll,Datum.output]

private def imageValue (f : Frame) : Advanced.Expr → Option Datum
  | .column (some image) field none => do (← f.row? image).lookup field
  | _ => none

private def distinctScope (f : Frame) (t : Target) : Bool :=
  t.fields.all fun (name,_) => (f.locals.lookup name).isNone && !name.startsWith "tg_" &&
    !["old","new","found","sqlstate","sqlerrm"].contains name

private def comparisons? (f : Frame) (t : Target) : Advanced.Expr → Option (List Comparison)
  | .binary .and a b => do return (← comparisons? f t a) ++ (← comparisons? f t b)
  | .binary .eq (.column qualifier key none) image => do
    guard (qualifier.isNone || qualifier == some t.name)
    let v ← imageValue f image
    guard (t.fields.lookup key == some v.nul)
    return [⟨key,v⟩]
  | _ => none

inductive Edit where
  | put (datum : Datum)
  | shift (delta : Int)

private def edit? (f : Frame) (t : Target) (a : Advanced.Assignment) : Option Edit := do
  let ty ← t.fields.lookup a.column
  if let some v := imageValue f a.value then
    guard (ty == v.nul)
    return .put v
  let .binary op (.column none col none) (.literal (.int n)) := a.value | none
  guard (ty == .integer none && col == a.column && n ≤ 2147483647 &&
    (op == .add || op == .sub))
  return .shift (if op == .add then Int.ofNat n else -(Int.ofNat n))

def Edit.apply? (n : Name) (row : Row) : Edit → Option Datum
  | .put value => some value
  | .shift delta => do
    let .integer v ← row.lookup n | none
    return arithmetic (· + ·) v (some delta)

/-- The absence of a computed row denotes missing evidence. A signalled
overflow stops the whole modification without returning a partial table. -/
private def updateOne? (tests : List Comparison) (n : Name) (edit : Edit) (row : Row) :
    Option (Except String Row) := do
  if !matchesAll tests row then return .ok row
  let value ← edit.apply? n row
  if let .fault code := value then return .error code
  return .ok (replace row n value)

def update? (tests : List Comparison) (n : Name) (edit : Edit) :
    List Row → Option (Except String (List Row))
  | [] => some (.ok [])
  | row::rest =>
    match updateOne? tests n edit row with
    | none => none
    | some (.error code) => some (.error code)
    | some (.ok changed) =>
      match update? tests n edit rest with
      | none => none
      | some (.error code) => some (.error code)
      | some (.ok tail) => some (.ok (changed::tail))

theorem updateWidth (tests : List Comparison) (n : Name) (edit : Edit)
    (input output : List Row) (ok : update? tests n edit input = some (.ok output)) :
    output.length = input.length := by
  induction input generalizing output with
  | nil => simp [update?] at ok; simp [← ok]
  | cons row rest ih =>
    rw [update?] at ok
    split at ok <;> try (simp at ok; done)
    split at ok <;> try (simp at ok; done)
    simp at ok
    subst output
    simp [ih _ (by assumption)]

def deleted (tests : List Comparison) (rows : List Row) :=
  rows.filter (fun row => !matchesAll tests row)

theorem survivors (tests : List Comparison) (rows : List Row) (row : Row) :
    row ∈ deleted tests rows ↔ row ∈ rows ∧ matchesAll tests row = false := by
  simp [deleted]

private def insertion? (f : Frame) (t : Target) (cmd : Advanced.Insert) : Option Row := do
  let .values [exprs] := cmd.source | none
  guard (cmd == {table := t.name, columns := cmd.columns, source := cmd.source} &&
    (cmd.columns.isEmpty || cmd.columns == t.fields.map Prod.fst))
  let values ← match exprs with
    | [.pgScalar (.recordStar [image]) []] => do pure ((← f.row? image).map Prod.snd)
    | _ => exprs.mapM (imageValue f)
  guard (values.map Datum.nul == t.fields.map Prod.snd)
  return (t.fields.map Prod.fst).zip values

private def changed (f : Frame) (t : Target) (rows : List Row) (count : Nat)
    (rest : List PLProgram) : Move :=
  .advance ⟨{f with target := some {t with rows,counts := t.counts ++ [count]},found := count != 0},rest⟩

private def mutate? (e : Environment) (f : Frame) (cmd : WithBody) (rest : List PLProgram) :
    Option Move := do
  let (schema,name) ← match cmd with
    | .insert q => some (q.schema,q.table)
    | .delete q => some (q.schema,q.table)
    | .update q => some (q.schema,q.table)
    | _ => none
  guard schema.isNone
  if e.absent.contains name then return failure f "42P01"
  let t ← f.target
  guard (t.name == name && distinctScope f t)
  match cmd with
  | .insert q =>
    let value ← insertion? f t q
    return changed f t (t.rows ++ [value]) 1 rest
  | .delete q =>
    let pred ← q.whereClause
    guard (q == {table := name,whereClause := some pred})
    let tests ← comparisons? f t pred
    let remaining := deleted tests t.rows
    return changed f t remaining (t.rows.length - remaining.length) rest
  | .update q =>
    let pred ← q.whereClause
    let [a] := q.assignments | none
    guard (q == {table := name,assignments := [a],whereClause := some pred})
    let tests ← comparisons? f t pred
    let edit ← edit? f t a
    match ← update? tests a.column edit t.rows with
    | .error code => return failure f code
    | .ok rows => return changed f t rows (t.rows.filter (matchesAll tests)).length rest
  | _ => none

private def assign? (e : Environment) (f : Frame) (isField : Bool) (name : Name)
    (expr : Advanced.Expr) (rest : List PLProgram) : Option Move := do
  let row := if isField then f.current else f.locals
  let target ← row.lookup name
  let v ← if expr == .null then some target.nul else do coerce? target (← eval e f 32 expr)
  if let .fault state := v then return failure f state
  let row := replace row name v
  let changed := if isField then {f with current := row} else {f with locals := row}
  return .advance ⟨changed,rest⟩

private def render? (e : Environment) (f : Frame) (fmt : String)
    (args : List Advanced.Expr) : Option String := do
  let xs ← args.mapM fun a => interpolate e f a (eval e f 32)
  fill "%" "<NULL>" fmt xs

private def stateCode (s : String) : Bool :=
  s.length == 5 && s != "00000" && s.toList.all (fun c => c.isUpper || c.isDigit)

/-- The integer FOR variable ranges over zero-based TG_ARGV indices.
Only the literal delimiter and the matching indexed read are accepted. -/
private def args? (e : Environment) (f : Frame) (index : Name) (last : Advanced.Expr)
    (block : PLProgram) : Option Frame := do
  let arg := fun n => Advanced.Expr.column none n none
  let zero := Advanced.Expr.literal (.int 0)
  let .branch _ _ _ (.assign dest _ _) := block | none
  let .text prior ← f.locals.lookup dest | none
  let append := fun x => PLProgram.assign dest (.concat (arg dest) x) .done
  let next := append (.subscript (arg "tg_argv") [.index (arg index)])
  guard (last == .binary .sub (arg "tg_nargs") (.literal (.int 1)) &&
    localNameValid index && !index.startsWith "tg_" && !index.startsWith "$" &&
    !["new","old","found"].contains index && (f.locals.lookup index).isNone &&
    block == .branch (.binary .gt (arg index) zero) (append (.literal (.text ", "))) .done next)
  let data := String.intercalate ", " e.binding.arguments
  return {f with
    locals := replace f.locals dest (.text (prior.map (· ++ data)))
    found := !e.binding.arguments.isEmpty}

/-- A lawful scalar projection at a non-strict SELECT INTO returns the
first row or typed NULLs. Reject multirow evidence since there is no
specified order here. Both destinations are assigned before FOUND. -/
private def selectPair? (e : Environment) (f : Frame) (q : Advanced.Query)
    (localName field : Name) (rest : List PLProgram) : Option Move := do
  let .select s := q.body | none
  let [.expression (.column none a none) none,.expression (.column none b none) none] := s.items | none
  let some (.table table none [] none) := s.source | none
  let some pred := s.whereClause | none
  guard (q == {body := .select {items := s.items, source := s.source, whereClause := some pred}} &&
    e.available "new" && (f.locals.lookup localName).isSome && (f.current.lookup field).isSome)
  if e.absent.contains table then return failure f "42P01"
  let target ← f.target
  guard (target.name == table && distinctScope f target)
  let test ← comparisons? f target pred
  let rows := target.rows.filter (matchesAll test)
  guard (rows.length ≤ 1)
  let first := rows.head?.getD target.fields
  let x ← first.lookup a
  let y ← first.lookup b
  guard ((f.locals.lookup localName).map Datum.nul == some x.nul &&
    (f.current.lookup field).map Datum.nul == some y.nul)
  return .advance ⟨{f with
    locals := replace f.locals localName x
    current := replace f.current field y
    found := !rows.isEmpty},rest⟩

/-- Dynamic INSERT text is restricted to a single bare target and one
signed decimal rendered by int4out. Parse the *entire* resulting statement,
including the grammar's post-reduction checks, before binding the target. -/
private def integerInsert? (e : Environment) (f : Frame) (cmd : Advanced.Expr)
    (rest : List PLProgram) : Option Move := do
  let .concat (.concat (.literal (.text lead)) (.cast expr ⟨.text,[]⟩)) (.literal (.text ")")) := cmd | none
  let ["insert","into",name,"values","("] := lead.splitOn " " | none
  guard (simpleName name)
  let .integer datum ← imageValue f expr | none
  let some n := datum | return failure f "22004"
  let sql := lead ++ toString n ++ ")"
  let tree ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  let .insert query ← (Advanced.parse sql).toOption | none
  let lit := Advanced.Expr.literal (.int n.natAbs)
  let value := if n < 0 then Advanced.Expr.unary .neg lit else lit
  guard (query == {table := name,source := .values [[value]]})
  if e.absent.contains name then return failure f "42P01"
  let t ← f.target
  let [(field,.integer none)] := t.fields | none
  guard (t.name == name)
  -- EXECUTE leaves FOUND unchanged, even on a successful insertion.
  let t := {t with rows := t.rows ++ [[(field,.integer (some n))]],counts := t.counts ++ [1]}
  return .advance ⟨{f with target := some t},rest⟩

/-- A one-command protected block either succeeds or fails before any
write. A matching handler starts with the original relation. -/
private def protectedInsert? (e : Environment) (f : Frame) (cmd : Advanced.Expr) (state : String)
    (action : PLProgram) (rest : List PLProgram) : Option Move := do
  guard (stateCode state && !state.endsWith "000" && state != "57014" && state != "P0004")
  let m ← integerInsert? e f cmd rest
  if let .halt ⟨_,.failed raised⟩ := m then
    if state == raised then return .advance ⟨f,action::rest⟩
  return m

private def missingCall (e : Environment) (f : Frame) (name : Name) (fn : Name)
    (values : List Advanced.Expr) : Bool :=
  e.callee == some fn && (f.locals.lookup name).isSome && 2 ≤ values.length && values.length ≤ 8 &&
  values.all fun arg =>
    match arg with
    | .literal (.int n) => n ≤ 2147483647
    | _ => (imageValue f arg).isSome

/-- The first argument fixes a text array. A whole NEW row has a
composite type even if every field in its supplied image is NULL.
Stock array_append has no compatible element type for this pair. Only
a reached assignment checks this, after the IF has selected its arm. -/
def newRowAppendMismatch (e : Environment) (f : Frame) (dest : Name) : Advanced.Expr → Bool
  | .call ["array_append"] [.column none src none, .column none "new" none] =>
    e.callee.isNone && e.site.operation == "insert" && src == dest &&
      ((f.locals.lookup src) matches some (.vector _))
  | _ => false

/-- A queue retains the enclosing continuation while an IF arm executes.
RETURN and exceptions discard the continuation. A skipped statement never
requests catalog evidence from an unreachable arm. -/
def step (e : Environment) (cfg : Config) : Option Move := do
  let f := cfg.frame
  let command :: rest := cfg.queue | return failure f "2F005"
  match command with
  | .done => return .advance ⟨f,rest⟩
  | .skip next => return .advance ⟨f,next::rest⟩
  | .declared [.recordVar unused] block .done =>
    guard (f.locals.isEmpty && rest.isEmpty && localNameValid unused &&
      !unused.startsWith "tg_" && !unused.startsWith "$" && !["new","old","found"].contains unused &&
      f.target.isNone)
    return .advance ⟨f,[block]⟩
  | .declared ds block .done =>
    guard (f.locals.isEmpty && rest.isEmpty)
    match ← initialize? e f ds with
    | .error state => return failure f state
    | .ok frame => return .advance ⟨frame,[block]⟩
  | .forRange none index false (.literal (.int 0)) last none body next =>
    return .advance ⟨← args? e f index last body,next::rest⟩
  | .selectInto [x] false [name] none next =>
    match ← assign? e f false name x (next::rest) with
    | .advance next => return .advance {next with frame := {next.frame with found := true}}
    | other => return other
  | .fieldInto (.query q) false [(n,none),("new",some field)] next =>
    selectPair? e f q n field (next::rest)
  | .fieldInto (.insert cmd) false [("new",some field)] _ =>
    guard (cmd.schema.isNone && e.absent.contains cmd.table && (f.current.lookup field).isSome)
    return failure f "42P01"
  | .executeSQL (.runtime cmd) [] .discard next =>
    integerInsert? e f cmd (next::rest)
  | .handled [] (.executeSQL (.runtime cmd) [] .discard .done)
      (.last [.sqlstate state] action) next =>
    protectedInsert? e f cmd state action (next::rest)
  | .assign name x next =>
    if newRowAppendMismatch e f name x then return failure f "42883"
    if let .call [fn] args := x then
      if missingCall e f name fn args then return failure f "42883"
    assign? e f false name x (next::rest)
  | .assignField "new" field x next =>
    guard (e.available "new")
    assign? e f true field x (next::rest)
  | .branch cond yes no next =>
    let .boolean b ← eval e f 32 cond | none
    return .advance ⟨f,(if b == some true then yes else no)::next::rest⟩
  | .raiseMessage .notice msg args next =>
    let line ← render? e f msg args
    return .advance ⟨{f with notices := f.notices ++ [line]}, next::rest⟩
  | .raiseMessage .warning msg args next =>
    let line ← render? e f msg args
    return .advance ⟨{f with warnings := f.warnings ++ [line]}, next::rest⟩
  | .raiseMessage .exception msg args _ =>
    let _ ← render? e f msg args
    return failure f "P0001"
  | .raiseStructured .exception (.sqlstate state) [] _ =>
    guard (stateCode state)
    return failure f state
  | .mutation cmd none next => mutate? e f cmd (next::rest)
  | .returnValue .null _ => return .halt ⟨f,.returned none⟩
  | .returnValue (.column none image none) _ =>
    guard (["old","new"].contains image)
    return .halt ⟨f,.returned (if e.available image then some image else none)⟩
  | _ => none

/-- Finite derivations have no fuel parameter. Exhausting the checking
budget fails to construct a proof, and cannot prove a firing failure. -/
inductive Runs (e : Environment) : Config → Outcome → Prop where
  | final (stop : step e cfg = some (.halt answer)) : Runs e cfg answer
  | advance (move : step e cfg = some (.advance next)) (rest : Runs e next answer) :
      Runs e cfg answer

theorem deterministic {e cfg a b} (one : Runs e cfg a) (two : Runs e cfg b) : a = b := by
  induction one with
  | final stop =>
    cases two with
    | final other => rw [stop] at other; exact (by simpa using other)
    | advance move _ => rw [stop] at move; cases move
  | advance move _ ih =>
    cases two with
    | final stop => rw [move] at stop; cases stop
    | advance other rest =>
      rw [move] at other
      cases other
      exact ih rest

def run? (e : Environment) : Nat → (cfg : Config) → Option {out // Runs e cfg out}
  | 0,_ => none
  | n+1,cfg => do
    match h : step e cfg with
    | none => none
    | some (.halt answer) => return ⟨answer,.final h⟩
    | some (.advance next) =>
      let tail ← run? e n next
      return ⟨tail.val,.advance h tail.property⟩

theorem fallthrough (e : Environment) (f : Frame) :
    Runs e ⟨f,[]⟩ ⟨f,.failed "2F005"⟩ := .final rfl

theorem emptyFails (e : Environment) (f : Frame) :
    Runs e ⟨f,[.done]⟩ ⟨f,.failed "2F005"⟩ := .advance rfl (fallthrough e f)

theorem returnNull (e : Environment) (f : Frame) (tail : PLProgram) (rest : List PLProgram) :
    Runs e ⟨f,.returnValue .null tail::rest⟩ ⟨f,.returned none⟩ := .final rfl

theorem skippedBranch (e : Environment) (f : Frame) (yes no next : PLProgram)
    (rest : List PLProgram) (pred : Advanced.Expr)
    (evaluates : eval e f 32 pred = some (.boolean b)) (notTrue : b ≠ some true)
    (ran : Runs e ⟨f,no::next::rest⟩ result) :
    Runs e ⟨f,.branch pred yes no next::rest⟩ result := by
  refine .advance ?_ ran
  simp [step,evaluates,notTrue]

/-- A failed lookup precedes the assignment and discards the pending
continuation. In particular the local vector and row are unchanged. -/
theorem failedNewAppend (e : Environment) (f : Frame) (name : Name) (expr : Advanced.Expr)
    (next : PLProgram) (rest : List PLProgram)
    (bad : newRowAppendMismatch e f name expr = true) :
    Runs e ⟨f,.assign name expr next :: rest⟩ ⟨f,.failed "42883"⟩ := by
  apply Runs.final
  simp [step,bad,failure]

theorem abortBeforeWrite (e : Environment) (f : Frame) (command : Advanced.Expr) (action : PLProgram)
    (rest : List PLProgram) (raised : integerInsert? e f command rest = some (failure f state))
    (catchable : stateCode state = true ∧ state.endsWith "000" = false ∧
      state ≠ "57014" ∧ state ≠ "P0004") :
    protectedInsert? e f command state action rest = some (.advance ⟨f,action::rest⟩) := by
  rcases catchable with ⟨code,category,regular,normal⟩
  simp [protectedInsert?,raised,code,category,regular,normal,failure,guard]

theorem noSecondOutcome {e cfg out} (verified : Runs e cfg out)
    (failure : out.signal = .failed code) (success : Runs e cfg another) :
    another.signal ≠ .returned image := by
  rw [← deterministic verified success,failure]
  simp

/-- The return value and its effect on the caller are distinct. AFTER
ignores the returned tuple, and BEFORE DELETE can suppress deletion but
cannot replace the old row with different data. -/
def returned? (out : Outcome) : Option Row := do
  let .returned (some n) := out.signal | none
  out.frame.row? n

def effective? (site : Site) (input : Frame) (out : Outcome) : Option Row := do
  let .returned result := out.signal | none
  if site.timing == "after" then
    return if site.operation == "delete" then input.old else input.current
  let _ ← result
  if site.operation == "delete" then return input.old
  returned? out

theorem afterIgnoresReturn (site : Site) (input : Frame) (out : Outcome)
    (after : site.timing = "after") (done : out.signal = .returned result) :
    effective? site input out = some (if site.operation == "delete" then input.old else input.current) := by
  simp [effective?,done,after]

theorem beforeSuppresses (site : Site) (input : Frame) (out : Outcome)
    (before : site.timing = "before") (done : out.signal = .returned none) :
    effective? site input out = none := by
  simp [effective?,done,before]

private def eligible (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.properties.isEmpty && RoutineContract.triggerKind? r == some .data

/-- Unvalued evidence describes the control operations. It makes no claim
that all scalar expressions or all paths admit an evaluation. -/
private def shape? : Nat → PLProgram → Option (List String)
  | 0,_ => none
  | _+1,.done => some []
  | n+1,.skip next => shape? n next
  | n+1,.declared _ block .done => do return "declare" :: (← shape? n block)
  | n+1,.forRange none _ false (.literal (.int 0)) _ none _ next =>
    do return "integer-for" :: (← shape? n next)
  | n+1,.selectInto [_] false [_] none next => do return "select-into" :: (← shape? n next)
  | n+1,.fieldInto (.query _) false [(_,none),("new",some _)] next =>
    do return "select-pair" :: (← shape? n next)
  | n+1,.fieldInto (.insert _) false [("new",some _)] next =>
    do return "insert-returning" :: (← shape? n next)
  | n+1,.executeSQL (.runtime (.concat (.concat (.literal (.text _)) (.cast _ ⟨.text,[]⟩))
      (.literal (.text ")")))) [] .discard next =>
    do return "execute" :: (← shape? n next)
  | n+1,.handled [] (.executeSQL (.runtime _) [] .discard .done) (.last [.sqlstate state] action) next =>
    do return ["protected-execute","when-" ++ state] ++ (← shape? n action) ++ ["end-handler"] ++ (← shape? n next)
  | n+1,.assign _ _ next => do return "assignment" :: (← shape? n next)
  | n+1,.assignField "new" _ _ next => do return "new-field" :: (← shape? n next)
  | n+1,.branch _ yes no next => do
    return ["if"] ++ (← shape? n yes) ++ ["else"] ++ (← shape? n no) ++ ["end-if"] ++ (← shape? n next)
  | n+1,.raiseMessage .warning _ _ next => do return "warning" :: (← shape? n next)
  | n+1,.raiseMessage .notice _ _ next => do return "notice" :: (← shape? n next)
  | _+1,.raiseMessage .exception _ _ _ | _+1,.raiseStructured .exception (.sqlstate _) [] _ => some ["raise"]
  | n+1,.mutation (.delete cmd) none next => do
    guard cmd.schema.isNone
    return ("delete:" ++ cmd.table) :: (← shape? n next)
  | n+1,.mutation (.update cmd) none next => do
    guard cmd.schema.isNone
    return ("update:" ++ cmd.table) :: (← shape? n next)
  | n+1,.mutation (.insert cmd) none next => do
    guard cmd.schema.isNone
    return ("insert:" ++ cmd.table) :: (← shape? n next)
  | _+1,.returnValue .null _ => some ["return-null"]
  | _+1,.returnValue (.column none image none) _ => do
    guard (["new","old"].contains image)
    return ["return-" ++ image]
  | _,_ => none

structure Open (r : Routine) where
  block : PLProgram
  operations : List String
  header : eligible r = true
  source : r.body = .plpgsql block
  control : shape? 128 block = some operations

def certify (r : Routine) : Option (Open r) := do
  if h : eligible r = true then
    match source : r.body with
    | .plpgsql block =>
      match steps : shape? 128 block with
      | some ops => return ⟨block,ops,h,source,steps⟩
      | _ => none
    | _ => none
  none

structure Certificate (catalog : Catalog) (r : Routine) (site : Site) (j : Json) where
  program : Open r
  context : Context
  runtime : Environment
  initial : Frame
  outcome : Outcome
  bound : TriggerBranch.eligible r site = true
  wellFormed : WellFormedEnvironment catalog (RoutineContract.parameters r)
  collations : CollationEnvironment .basicV37 catalog
  supported : SupportedEnvironment catalog (RoutineContract.parameters r)
  firing : RoutineContract.triggerContext? r catalog site = some context
  inputs : decode? catalog r site j = some (runtime,initial)
  path : Runs runtime ⟨initial,[program.block]⟩ outcome

/-- Evidence for the same declaration, site and supplied observation
cannot select another branch, emit a different notice or change other
rows, even if constructed with a different checking budget. -/
theorem Certificate.unique (a b : Certificate catalog r site j) : a.outcome = b.outcome := by
  have source := a.program.source.symm.trans b.program.source
  have body : a.program.block = b.program.block := by simpa using source
  have input := a.inputs.symm.trans b.inputs
  have same : a.runtime = b.runtime ∧ a.initial = b.initial := by simpa using input
  have ran := a.path
  rw [same.1,same.2,body] at ran
  exact deterministic ran b.path

def instantiate? (program : Open r) (catalog : Catalog) (site : Site) (j : Json) :
    Option (Certificate catalog r site j) := do
  let env ← (checkEnvironment .basicV37 catalog (RoutineContract.parameters r)).toOption
  if h : TriggerBranch.eligible r site = true then
    match located : RoutineContract.triggerContext? r catalog site, values : decode? catalog r site j with
    | some ctx,some (e,f) =>
      let result ← run? e 256 ⟨f,[program.block]⟩
      return ⟨program,ctx,e,f,result.val,h,env.down.wellFormed,env.down.collations,
        env.down.supported,located,values,result.property⟩
    | _,_ => none
  none

def conditions := [
  "The supplied pg_trigger entry is installed and fires once at the supplied depth. Its ordinary table has exactly the listed live, writable attributes, with no dropped, generated or system fields in the images.",
  "OLD and NEW are the images at entry. Assume PostgreSQL 16.15 stock built-ins, operators and output settings, deterministic bytewise text comparison, ISO date output, the firing relation visible under its unqualified name for regclass output, regular trigger execution and no shadowing or intervening changes.",
  "The optional target is a separate, fully visible ordinary public heap. Its rows are complete, with no policies, checks, triggers, rules or other dependencies. The caller may read and write it. The row sequence is compared as a multiset. Absent targets are missing from every visible schema. A missing function needs the closed routine registry and a separate absence observation. The result stops at the trigger boundary, before any subsequent triggers, checks, rules, routing or transaction outcome."]

def Open.report (w : Open r) : Json :=
  let empty : List (String × Json) := match w.block with
    | .done => [("conditionalSqlstate",toJson "2F005")]
    | _ => []
  Json.mkObj (empty ++ [("kind",toJson "trigger-transfer"),("stage",toJson "trigger-firing"),("conditions",toJson conditions),
    ("control",toJson w.operations),
    ("obligations",toJson ["Supply the trigger site, binding, depth and exact OLD and NEW images.",
      "Establish types and values of each reached expression. Supply complete rows for a reached secondary heap or attest to a missing target. Function absence requires its own witness."])])

def Certificate.issue (c : Certificate catalog r site j) : Option Diagnostic :=
  match c.outcome.signal with
  | .returned _ => none
  | .failed state => some ⟨"postgresql." ++ state,"The supplied row trigger firing fails on its reached path"⟩

def Certificate.firingConditions (c : Certificate catalog r site j) : List String :=
  if c.outcome.signal == .failed "42883" && c.runtime.callee.isNone then
    conditions ++ ["The reached array_append uses stock overloads. No additional overload or implicit cast makes a whole NEW row compatible with a text array."]
  else conditions

def Certificate.report (c : Certificate catalog r site j) (descriptor : String)
    (diagnostic : Option String) : Json :=
  let e := c.runtime
  let out := c.outcome
  let result := match out.signal with
    | .failed state => [("sqlstate",toJson state)]
    | .returned image =>
      [("sqlstate",toJson "00000"), ("returnedImage",toJson image),
       ("returnedRow",toJson ((returned? out).map rowJson)),
       ("effectiveRow",toJson ((effective? site c.initial out).map rowJson))] ++
        out.frame.target.toList.map (fun target => ("outputRelation",target.report))
  Json.mkObj ([("stage",toJson "trigger-firing"),("descriptorStatus",toJson descriptor),
    ("descriptorDiagnostic",toJson diagnostic),("depth",toJson e.depth),("triggerOid",toJson e.binding.triggerOid),
    ("notices",toJson out.frame.notices),("warnings",toJson out.frame.warnings)] ++ result)

end SQLean.PLpgSQL.TriggerTransfer
