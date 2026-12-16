import SQLean.InitialCatalog.Operators
import SQLean.OperatorFamilyDefinitionContract.Spec

/-! Operator classes on the empty application catalog. Project the slots
reachable by a command and apply the written operator-family judgment. A
successful definition records all new catalog rows and dependency bindings.
PostgreSQL permits incomplete operator classes at definition time. This
contract makes no claim about using the resulting class to build an index. -/
namespace SQLean.InitialCatalog.OperatorDDL
open Advanced OperatorFamilyDefinitionContract

def profileName := "sqlean-pg16-initial-operator-ddl-v0.1"

def conditions := Operators.conditions ++
  ["Stock PostgreSQL 16.15 btree, hash, GiST, GIN and BRIN handler descriptors and dependency policies. The integer family entries, their slots and the int4 classes are pinned.",
   "pg_temp denotes the backend-local temporary schema. New operator OIDs are symbolic allocation slots."]

-- BEGIN operator inventory
private def stockTypes : List ConversionContract.TypeEntry := [
    ⟨16,"pg_catalog","bool","b",true,true,true,true,some 1000,false,1,true,"c"⟩,
    ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
    ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
    ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
    ⟨26,"pg_catalog","oid","b",true,true,true,true,some 1028,false,4,true,"i"⟩,
    ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1082,"pg_catalog","date","b",true,true,true,true,some 1182,false,4,true,"i"⟩]

private def stockFunctions : List ConversionContract.Proc := [
    ⟨351,"pg_catalog","btint4cmp",[23, 23],23,"f",false,"i",true,true,true⟩,
    ⟨450,"pg_catalog","hashint4",[23],23,"f",false,"i",true,true,true⟩,
    ⟨842,"pg_catalog","btint8cmp",[20, 20],23,"f",false,"i",true,true,true⟩,
    ⟨5051,"pg_catalog","btequalimage",[26],16,"f",false,"i",true,true,true⟩]

private def stockOperators : List Operator := [
    ⟨96,"pg_catalog","=",23,23,16⟩,
    ⟨97,"pg_catalog","<",23,23,16⟩,
    ⟨514,"pg_catalog","*",23,23,23⟩,
    ⟨518,"pg_catalog","<>",23,23,16⟩,
    ⟨521,"pg_catalog",">",23,23,16⟩,
    ⟨523,"pg_catalog","<=",23,23,16⟩,
    ⟨525,"pg_catalog",">=",23,23,16⟩,
    ⟨528,"pg_catalog","/",23,23,23⟩,
    ⟨530,"pg_catalog","%",23,23,23⟩,
    ⟨551,"pg_catalog","+",23,23,23⟩,
    ⟨555,"pg_catalog","-",23,23,23⟩,
    ⟨558,"pg_catalog","-",0,23,23⟩,
    ⟨773,"pg_catalog","@",0,23,23⟩,
    ⟨1095,"pg_catalog","<",1082,1082,16⟩,
    ⟨1880,"pg_catalog","&",23,23,23⟩,
    ⟨1881,"pg_catalog","|",23,23,23⟩,
    ⟨1882,"pg_catalog","#",23,23,23⟩,
    ⟨1883,"pg_catalog","~",0,23,23⟩,
    ⟨1884,"pg_catalog","<<",23,23,23⟩,
    ⟨1885,"pg_catalog",">>",23,23,23⟩,
    ⟨1918,"pg_catalog","+",0,23,23⟩]
-- END operator inventory

private def methods : List Method :=
  [⟨"btree",403,"i",5,5,5,false,false,"btree"⟩,
   ⟨"hash",405,"i",1,3,3,false,false,"hash"⟩,
   ⟨"gist",783,"i",0,11,10,true,true,"gist"⟩,
   ⟨"gin",2742,"i",0,7,7,false,true,"gin"⟩,
   ⟨"brin",3580,"i",0,15,5,false,true,"unmodeled"⟩]

private def types : Types :=
  {superuser := true, searchPath := ["pg_catalog","public"], usableSchemas := schemas
   closedTypes := stockTypes.map (·.name), closedFunctions := stockFunctions.map (·.name)
   types := stockTypes, functions := stockFunctions, languages := [], casts := [], transforms := []}

private def owner := "sqlean_test"

private def family (m : Name) : Key := ⟨"pg_catalog","integer_ops",m⟩
private def opclass (m : Name) : Key := ⟨"pg_catalog","int4_ops",m⟩
private def indexed := ["btree","hash"]

/-- Only int4/int4 operator slots in these two stock families are
accessible to ALTER in this projection. Pinned entries have no explicit
internal dependency records in pg_depend. -/
private def slots (method : Name) : List Member :=
  let oids := if method == "hash" then [96] else OpFamilyContract.stockOperators 23 23
  oids.zipIdx.map fun (oid,i) =>
    ⟨family method,⟨false,i+1,23,23⟩,oid,none,none,false,true,false⟩

private def snapshot (names ops : List Name) : State :=
  { actor := owner, database := "postgres", schemas := schemas ++ ["pg_temp"]
    ownedRoles := [owner], ownedSchemas := ["public","pg_temp"], createSchemas := ["public","pg_temp"]
    creationSchema := some "public", methods
    closedNames := ("integer_ops" :: "int4_ops" :: names).eraseDups
    closedOperators := ops.eraseDups, operators := stockOperators
    defaults := indexed.map (·,23)
    families := indexed.map (fun m => ⟨family m,owner⟩)
    classes := indexed.map (fun m => ⟨opclass m,family m,owner,23,0,true⟩)
    members := indexed.flatMap slots ++
      [⟨family "hash",⟨true,1,23,23⟩,450,none,none,false,true,false⟩]
    protectedObjects := indexed.flatMap (fun m => [(true,opclass m),(false,family m)])
    restrictedObjects := [] }

private def intColumn (t : RoutineTargetType) : Bool :=
  match t with
  | .named ⟨⟨.int,[]⟩,_,false,[]⟩ => true
  | .named ⟨⟨.named ns "int4",[]⟩,_,false,[]⟩ => ns.all (· == "pg_catalog")
  | _ => false

private def resolvedInput (t : RoutineTargetType) : Option Nat := do
  let .named x := t | none
  guard (x.bounds.length ≤ 6 && x.base.modifiers.isEmpty)
  let .ok row := ConversionContract.resolveType types t | none
  return row.oid

private def narrow (p : List Name) : Option Name := do
  let n ← match p with
    | [n] | ["pg_catalog",n] => some n
    | _ => none
  guard (TableNamespace.idOK n)
  return n

private def supportedArg (a : RoutineTargetArg) : Bool :=
  a.mode == .unspecified && a.name.isNone && (resolvedInput a.type).isSome

/-- The stock integer operator projection contains every int4/int4
and prefix-int4 signature. An explicitly public operator cannot bind.
Normalize the scanner's != spelling before catalog resolution. -/
private def normalize (method : Name) (item : OperatorFamilyMember) :
    Option OperatorFamilyMember := do
  match item with
  | .storage t =>
    guard (resolvedInput t).isSome
    return item
  | .support n assoc fn =>
    guard (indexed.contains method && n > 0 && n ≤ 4 && fn.indirection.isEmpty &&
      fn.arguments.all (fun args => args.length ≤ 2 && args.all supportedArg) &&
      assoc.all (fun ts => ts.length ≤ 2 && ts.all (fun t => (resolvedInput t).isSome)))
    let name ← narrow fn.path
    guard (stockFunctions.any (·.name == name))
    return item
  | .operator n name args sort =>
    guard (args.all (fun (a,b) => a.all intColumn && b.all intColumn && (a.isSome || b.isSome)))
    let ns ← match name with
      | [_] => some []
      | [s,_] => if s == "pg_catalog" || s == "public" then some [s] else none
      | _ => none
    let op ← name.getLast?
    guard (TableNamespace.idOK op)
    if let some s := sort then
      let f ← narrow s
      guard (f == "integer_ops" || !(Operators.families "btree").contains f)
    return .operator n (ns ++ [if op == "!=" then "<>" else op]) args sort

private def isIntSlot (t : DropFamilyItem RoutineTargetType) : Bool :=
  [1,2].contains t.types.length && t.types.all intColumn

private def prepare (cmd : OperatorFamilyDefinition) : Option (State × OperatorFamilyDefinition) := do
  let method := cmd.method
  guard (methods.any (·.name == method) && cmd.name.all TableNamespace.idOK)
  let key ← cmd.name.getLast?
  let mut closed := [key]
  let mut ops := []
  let change ← match cmd.change with
    | .createFamily => do
      guard (cmd.name == ["pg_temp",key])
      pure .createFamily
    | .createClass false t f items => do
      guard ((cmd.name == [key] || cmd.name == ["public",key]) && !items.isEmpty && items.length ≤ 8)
      let id ← resolvedInput t
      -- Restrict date to the projected date/date signature, and GIN to
      -- storage directives. BRIN is only needed for family creation.
      guard (method != "brin")
      if method == "gin" then guard (items.all (fun x => x matches .storage _))
      if id == 1082 then
        guard (method == "gist" && items.all (fun x => x matches .operator _ ["<"] none none))
      else guard (id == 23 || (id == 1007 && items.all (fun x => x matches .storage _)))
      if let some target := f then
        guard (indexed.contains method && (← narrow target) == "integer_ops" &&
          items.all (fun x => x matches .storage _))
      let members ← items.mapM (normalize method)
      pure (.createClass false t f members)
    | .add [member] => do
      guard (indexed.contains method && (← narrow cmd.name) == "integer_ops")
      let normalized ← normalize method member
      let .operator _ _ (some (some _,some _)) none := normalized | none
      pure (.add [normalized])
    | .remove [slot] => do
      guard (indexed.contains method && (← narrow cmd.name) == "integer_ops" && isIntSlot slot)
      if slot.isFunction then guard (method == "hash" && slot.number == 1)
      pure (.remove [slot])
    | _ => none
  let entries := match change with
    | .add es | .createClass _ _ _ es => es
    | _ => []
  for member in entries do
    if let .operator _ op _ sort := member then
      ops := (← op.getLast?) :: ops
      if let some path := sort then closed := (← narrow path) :: closed
  return (snapshot closed ops,{cmd with change})

structure Added where
  families : List Family
  classes : List ClassRow
  members : List Member
  deriving Repr, BEq

private def extension (before after : State) : Added :=
  ⟨after.families.filter (!before.families.contains ·),
   after.classes.filter (!before.classes.contains ·),
   after.members.filter (!before.members.contains ·)⟩

/-- The general snapshot defers protected objects since an extension
dependency can behave differently. These catalog OIDs are individually
known to be pinned before deletion, even with IF EXISTS or CASCADE. -/
def evaluate (stmt : Advanced.Statement) : Option (Except String Added) := do
  let cmd ← match stmt with
    | .opFamily c => ofLegacy c
    | .writtenOpFamily c => some c
    | _ => none
  if let .drop cls _ _ := cmd.change then
    let key ← narrow cmd.name
    guard (indexed.contains cmd.method && key == (if cls then "int4_ops" else "integer_ops"))
    return .error "2BP01"
  let (s,normalized) ← prepare cmd
  guard (legal s types)
  match OperatorFamilyDefinitionContract.apply s types normalized with
  | .error .outside => none
  | .error (.sql code) => return .error code
  | .ok after =>
    guard (legal after types && s.families.all after.families.contains &&
      s.classes.all after.classes.contains && s.members.all after.members.contains)
    return .ok (extension s after)

theorem rejection_excludes_success {stmt : Advanced.Statement} {code : String}
    (h : evaluate stmt = some (.error code)) (out : Added) :
    evaluate stmt ≠ some (.ok out) := by
  rw [h]
  simp
end SQLean.InitialCatalog.OperatorDDL
