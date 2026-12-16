import SQLean.PLpgSQL.TriggerSite

/-! Static validation of the first reached command of an installed row trigger.
Unreached SQL is retained in the typed tree. A skipped arm makes no assertion
about binding or running that SQL on a different firing. -/
namespace SQLean.PLpgSQL.TriggerBranch
open Advanced SelectContract TriggerSite
open Lean (Json toJson)

inductive Cell where
  | integer (value : Int)
  | text (value : String)
  | null
  deriving BEq

abbrev Image := List (Name × ScalarType × Cell)

def decodeCell (t : ScalarType) (x : Json) : Option Cell := do
  guard (t == .int32 || t == .text)
  if x == .null then return .null
  if t == .int32 then
    let n ← x.getInt?.toOption
    guard (-2147483648 ≤ n && n ≤ 2147483647 && x == toJson n)
    return .integer n
  let s ← x.getStr?.toOption
  guard (!s.toList.contains '\u0000')
  return .text s

def image? (cols : List OutputColumn) (exists_ : Bool) (j : Json) : Option Image := do
  if !exists_ then
    guard (j == .null)
    return []
  let xs ← j.getArr?.toOption
  guard (xs.size == cols.length)
  (cols.zip xs.toList).mapM fun (col,x) => do
    return (col.name,col.type.base,← decodeCell col.type.base x)

structure Images where
  oldRow : Image
  newRow : Image
  absent : List String

def inputs? (catalog : Catalog) (site : Site) (j : Json) : Option Images := do
  let cols ← tableRow? catalog (some site.schema) site.table
  let old ← (j.getObjVal? "old").toOption
  let new ← (j.getObjVal? "new").toOption
  let missing ← (j.getObjValAs? (List String) "absentTargets").toOption
  guard (j == Json.mkObj [("old",old),("new",new),("absentTargets",toJson missing)])
  guard (missing.eraseDups == missing && missing.all (fun n =>
    RoutineContract.exactIdentifier n && !n.startsWith "pg_" && !catalog.any (·.name == n)))
  return ⟨← image? cols (site.operation != "insert") old, ← image? cols (site.operation != "delete") new, missing⟩

def Images.read? (input : Images) : Advanced.Expr → Option (ScalarType × Cell)
  | .column (some "new") n none => input.newRow.lookup n
  | .column (some "old") n none => input.oldRow.lookup n
  | _ => none

/-- The outer Option represents missing evidence. The inner Option is SQL
UNKNOWN, which does not enter a PL/pgSQL IF arm. -/
def truth? (input : Images) : Advanced.Expr → Option (Option Bool)
  | .binary .ne lhs rhs => do
    let (lt,l) ← input.read? lhs
    let (rt,r) ← input.read? rhs
    guard (lt == rt)
    return if l == .null || r == .null then none else some (l != r)
  | .isNull e neg => do
    let (_,v) ← input.read? e
    return some ((v == .null) != neg)
  | .binary .or l r => do
    let a ← truth? input l
    let b ← truth? input r
    return if a == some true || b == some true then some true
      else if a == some false && b == some false then some false else none
  | _ => none

def missingMutation? (input : Images) : PLProgram → Option Name
  | .mutation (.update u) none _ => do
    guard (u.schema.isNone && input.absent.contains u.table)
    return u.table
  | .mutation (.delete d) none _ => do
    guard (d.schema.isNone && input.absent.contains d.table)
    return d.table
  | _ => none

/-- A direct field copy between matching unmodified scalar attributes
succeeds before the next command is planned. -/
def missingTarget? (input : Images) : PLProgram → Option Name
  | .assignField "new" field value next => do
    let (target,_) ← input.newRow.lookup field
    let (source,_) ← input.read? value
    guard (source == target)
    missingMutation? input next
  | stmt => missingMutation? input stmt

inductive Result where
  | returned (image : Name) (condition : Option Bool)
  | failed (relation : Name)

def available (input : Images) (image : Name) : Bool :=
  (image == "new" && !input.newRow.isEmpty) || (image == "old" && !input.oldRow.isEmpty)

inductive Reaches (input : Images) : PLProgram → Result → Prop where
  | skipped (guardValue : truth? input test = some v) (skip : v ≠ some true)
      (row : available input image = true) :
      Reaches input (.branch test yes .done (.returnValue (.column none image none) .done))
        (.returned image v)
  | taken (guardValue : truth? input test = some (some true))
      (failed : missingTarget? input yes = some relation) :
      Reaches input (.branch test yes no next) (.failed relation)

def reach? (input : Images) (block : PLProgram) : Option {r // Reaches input block r} := do
  match shape : block with
  | .branch test yes no next =>
    match h : truth? input test with
    | some v =>
      if t : v = some true then
        match missing : missingTarget? input yes with
        | some _ => return ⟨_,by rw [shape]; exact .taken (by rw [h,t]) missing⟩
        | none => none
      else
        match other : no, finish : next with
        | .done,.returnValue (.column none image none) .done =>
          if row : available input image = true then return ⟨.returned image v,by rw [shape,other,finish]; exact .skipped h t row⟩
          none
        | _,_ => none
    | none => none
  | _ => none

def eligible (r : Routine) (site : Site) : Bool :=
  r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty &&
  RoutineContract.headerSupported r && (r.result matches .scalar _) &&
  site.rowLevel && site.oldTable.isNone && site.newTable.isNone &&
  ["insert","update","delete"].contains site.operation

structure Certificate (catalog : Catalog) (r : Routine) (site : Site) (j : Json) where
  base : Json
  data : Json
  binding : TriggerSite.Binding
  context : Context
  block : PLProgram
  images : Images
  result : Result
  metadata : tableInput catalog base site = true
  installed : binding.valid = true
  inputs : (j == (base.setObjVal! "triggerBinding" (binding.record r site)).setObjVal! "triggerImages" data) = true
  shape : eligible r site = true
  environment : WellFormedEnvironment catalog (RoutineContract.parameters r)
  collations : CollationEnvironment .basicV37 catalog
  supported : SupportedEnvironment catalog (RoutineContract.parameters r)
  firing : RoutineContract.triggerContext? r catalog site = some context
  source : r.body = .plpgsql block
  values : inputs? catalog site data = some images
  path : Reaches images block result

def check? (catalog : Catalog) (r : Routine) (site : Site) (j : Json) :
    Option (Certificate catalog r site j) := do
  let base := Json.mkObj [("tables",← (j.getObjVal? "tables").toOption),
    ("triggerInvocation",← (j.getObjVal? "triggerInvocation").toOption)]
  let b ← binding? r site (← (j.getObjVal? "triggerBinding").toOption)
  let data ← (j.getObjVal? "triggerImages").toOption
  let env ← (checkEnvironment .basicV37 catalog (RoutineContract.parameters r)).toOption
  if h : tableInput catalog base site = true ∧ b.valid = true ∧
      (j == (base.setObjVal! "triggerBinding" (b.record r site)).setObjVal! "triggerImages" data) = true ∧
      eligible r site = true then
    match source : r.body, firing : RoutineContract.triggerContext? r catalog site,
        decoded : inputs? catalog site data with
    | .plpgsql block, some ctx, some rows =>
      let path ← reach? rows block
      return ⟨base,data,b,ctx,block,rows,path.val,h.1,h.2.1,h.2.2.1,h.2.2.2,env.down.wellFormed,
        env.down.collations,env.down.supported,firing,source,decoded,path.property⟩
    | _,_,_ => none
  else none

end SQLean.PLpgSQL.TriggerBranch
