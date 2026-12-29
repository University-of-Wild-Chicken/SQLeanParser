import SQLean.OperatorFamilyDefinitionContract.Checker
import SQLean.InitialCatalog.Operators

/-! Conditional transitions for operator families and classes. The catalog
is a projection by signature, including user objects numbered by stable
logical identities. The native replay independently projects pg_catalog. -/
namespace SQLean.OperatorFamilyDefinitionContract.Transitions
open Advanced
open Lean (Json toJson)

private def schemas := ["pg_catalog","public","alt_nsp6","alter1"]
private def actor := "sqlean_test"

/-- Handler bounds and callbacks, including a second GiST method with a
distinct method identity. -/
private def methods : List Method := [
  ⟨"brin",3580,"i",0,15,5,false,true,"none"⟩,
  ⟨"btree",403,"i",5,5,5,false,false,"btree"⟩,
  ⟨"gin",2742,"i",0,7,7,false,true,"gin"⟩,
  ⟨"gist",783,"i",0,11,10,true,true,"gist"⟩,
  ⟨"gist2",20000,"i",0,11,10,true,true,"gist"⟩,
  ⟨"hash",405,"i",1,3,3,false,false,"hash"⟩,
  ⟨"heap",2,"t",0,0,0,false,false,"none"⟩,
  ⟨"spgist",4000,"i",0,7,7,true,true,"spgist"⟩]

private def types : List ConversionContract.TypeEntry := [
  ⟨1009,"pg_catalog","_text","b",true,true,true,true,none,true,-1,false,"i"⟩,
  ⟨16,"pg_catalog","bool","b",true,true,true,true,some 1000,false,1,true,"c"⟩,
  ⟨603,"pg_catalog","box","b",true,true,true,true,some 1020,false,32,false,"d"⟩,
  ⟨20001,"alter1","ctype","e",true,true,true,false,some 20100,false,4,true,"i"⟩,
  ⟨20002,"public","ctype","e",true,true,true,false,some 20101,false,4,true,"i"⟩,
  ⟨21,"pg_catalog","int2","b",true,true,true,true,some 1005,false,2,true,"s"⟩,
  ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
  ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
  ⟨20003,"public","int8alias1","b",true,true,true,false,some 20102,false,8,true,"d"⟩,
  ⟨20004,"public","int8alias2","b",true,true,true,false,some 20103,false,8,true,"d"⟩,
  ⟨2281,"pg_catalog","internal","p",true,true,true,true,none,false,8,true,"d"⟩,
  ⟨829,"pg_catalog","macaddr","b",true,true,true,true,some 1040,false,6,false,"i"⟩,
  ⟨20005,"public","myint","e",true,true,true,false,some 20104,false,4,true,"i"⟩,
  ⟨26,"pg_catalog","oid","b",true,true,true,true,some 1028,false,4,true,"i"⟩,
  ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
  ⟨2950,"pg_catalog","uuid","b",true,true,true,true,some 2951,false,16,false,"c"⟩,
  ⟨2278,"pg_catalog","void","p",true,true,true,true,none,false,4,true,"i"⟩]

private def procs : List ConversionContract.Proc := [
  ⟨20006,"public","at_test_sql_partop",[23,23],23,"f",false,"i",true,true,false⟩,
  ⟨5051,"pg_catalog","btequalimage",[26],16,"f",false,"i",true,true,true⟩,
  ⟨2191,"pg_catalog","btint42cmp",[23,21],23,"f",false,"i",true,true,true⟩,
  ⟨351,"pg_catalog","btint4cmp",[23,23],23,"f",false,"i",true,true,true⟩,
  ⟨3130,"pg_catalog","btint4sortsupport",[2281],2278,"f",false,"i",true,true,true⟩,
  ⟨20007,"public","dummy_hashint4",[23,20],20,"f",false,"i",true,true,false⟩,
  ⟨20008,"public","fn_opf12",[23,21],20,"f",false,"i",true,true,false⟩,
  ⟨20009,"public","fn_opf13",[23],20,"f",false,"i",true,true,false⟩,
  ⟨20010,"public","fn_opf14",[23],20,"f",false,"i",true,true,false⟩,
  ⟨20011,"public","fn_opf15",[23,21],20,"f",false,"i",true,true,false⟩,
  ⟨2578,"pg_catalog","gist_box_consistent",[2281,603,21,26,2281],16,"f",false,"i",true,true,true⟩,
  ⟨2581,"pg_catalog","gist_box_penalty",[2281,2281,2281],2281,"f",false,"i",true,true,true⟩,
  ⟨2582,"pg_catalog","gist_box_picksplit",[2281,2281],2281,"f",false,"i",true,true,true⟩,
  ⟨2584,"pg_catalog","gist_box_same",[603,603,2281],2281,"f",false,"i",true,true,true⟩,
  ⟨2583,"pg_catalog","gist_box_union",[2281,2281],603,"f",false,"i",true,true,true⟩,
  ⟨20012,"public","int8alias1cmp",[20,20003],23,"f",false,"i",true,true,false⟩,
  ⟨20013,"public","my_cmp",[23,23],23,"f",false,"i",true,true,false⟩,
  ⟨20014,"public","my_int4_sort",[23,23],23,"f",false,"i",true,true,false⟩,
  ⟨20015,"public","my_op_cmp",[23,23],23,"f",false,"i",true,true,false⟩,
  ⟨20016,"public","myinthash",[20005],23,"f",false,"i",true,true,false⟩,
  ⟨20017,"public","part_hashint4_noop",[23,20],20,"f",false,"i",true,true,false⟩,
  ⟨20018,"public","part_hashtext_length",[25,20],20,"f",false,"i",true,true,false⟩,
  ⟨20019,"public","test_opclass_options_func",[2281],2278,"f",false,"i",true,true,false⟩]

private def operators : List Operator := [
  ⟨500,"pg_catalog","&&",603,603,16⟩,
  ⟨494,"pg_catalog","&<",603,603,16⟩,
  ⟨2571,"pg_catalog","&<|",603,603,16⟩,
  ⟨495,"pg_catalog","&>",603,603,16⟩,
  ⟨58,"pg_catalog","<",16,16,16⟩,
  ⟨412,"pg_catalog","<",20,20,16⟩,
  ⟨1870,"pg_catalog","<",20,21,16⟩,
  ⟨418,"pg_catalog","<",20,23,16⟩,
  ⟨1864,"pg_catalog","<",21,20,16⟩,
  ⟨95,"pg_catalog","<",21,21,16⟩,
  ⟨534,"pg_catalog","<",21,23,16⟩,
  ⟨37,"pg_catalog","<",23,20,16⟩,
  ⟨535,"pg_catalog","<",23,21,16⟩,
  ⟨97,"pg_catalog","<",23,23,16⟩,
  ⟨664,"pg_catalog","<",25,25,16⟩,
  ⟨609,"pg_catalog","<",26,26,16⟩,
  ⟨504,"pg_catalog","<",603,603,16⟩,
  ⟨1222,"pg_catalog","<",829,829,16⟩,
  ⟨2974,"pg_catalog","<",2950,2950,16⟩,
  ⟨20020,"public","<",20003,20003,16⟩,
  ⟨1890,"pg_catalog","<<",20,23,20⟩,
  ⟨1878,"pg_catalog","<<",21,23,21⟩,
  ⟨1884,"pg_catalog","<<",23,23,23⟩,
  ⟨493,"pg_catalog","<<",603,603,16⟩,
  ⟨2570,"pg_catalog","<<|",603,603,16⟩,
  ⟨1694,"pg_catalog","<=",16,16,16⟩,
  ⟨414,"pg_catalog","<=",20,20,16⟩,
  ⟨1872,"pg_catalog","<=",20,21,16⟩,
  ⟨420,"pg_catalog","<=",20,23,16⟩,
  ⟨1866,"pg_catalog","<=",21,20,16⟩,
  ⟨522,"pg_catalog","<=",21,21,16⟩,
  ⟨540,"pg_catalog","<=",21,23,16⟩,
  ⟨80,"pg_catalog","<=",23,20,16⟩,
  ⟨541,"pg_catalog","<=",23,21,16⟩,
  ⟨523,"pg_catalog","<=",23,23,16⟩,
  ⟨665,"pg_catalog","<=",25,25,16⟩,
  ⟨611,"pg_catalog","<=",26,26,16⟩,
  ⟨505,"pg_catalog","<=",603,603,16⟩,
  ⟨1223,"pg_catalog","<=",829,829,16⟩,
  ⟨2976,"pg_catalog","<=",2950,2950,16⟩,
  ⟨497,"pg_catalog","<@",603,603,16⟩,
  ⟨20021,"public","<^",23,23,16⟩,
  ⟨801,"pg_catalog","<^",603,603,16⟩,
  ⟨91,"pg_catalog","=",16,16,16⟩,
  ⟨410,"pg_catalog","=",20,20,16⟩,
  ⟨1868,"pg_catalog","=",20,21,16⟩,
  ⟨416,"pg_catalog","=",20,23,16⟩,
  ⟨20022,"public","=",20,20003,16⟩,
  ⟨1862,"pg_catalog","=",21,20,16⟩,
  ⟨94,"pg_catalog","=",21,21,16⟩,
  ⟨532,"pg_catalog","=",21,23,16⟩,
  ⟨15,"pg_catalog","=",23,20,16⟩,
  ⟨533,"pg_catalog","=",23,21,16⟩,
  ⟨96,"pg_catalog","=",23,23,16⟩,
  ⟨98,"pg_catalog","=",25,25,16⟩,
  ⟨607,"pg_catalog","=",26,26,16⟩,
  ⟨503,"pg_catalog","=",603,603,16⟩,
  ⟨1220,"pg_catalog","=",829,829,16⟩,
  ⟨2972,"pg_catalog","=",2950,2950,16⟩,
  ⟨20023,"public","=",20005,20005,16⟩,
  ⟨20024,"public","=",20002,20002,16⟩,
  ⟨20025,"alter1","=",20001,20001,16⟩,
  ⟨20026,"public","=",20003,20003,16⟩,
  ⟨20027,"public","=",20003,20004,16⟩,
  ⟨20028,"public","=",20004,20004,16⟩,
  ⟨20029,"public","===",23,23,16⟩,
  ⟨20030,"public","=^",23,23,16⟩,
  ⟨59,"pg_catalog",">",16,16,16⟩,
  ⟨413,"pg_catalog",">",20,20,16⟩,
  ⟨1871,"pg_catalog",">",20,21,16⟩,
  ⟨419,"pg_catalog",">",20,23,16⟩,
  ⟨1865,"pg_catalog",">",21,20,16⟩,
  ⟨520,"pg_catalog",">",21,21,16⟩,
  ⟨536,"pg_catalog",">",21,23,16⟩,
  ⟨76,"pg_catalog",">",23,20,16⟩,
  ⟨537,"pg_catalog",">",23,21,16⟩,
  ⟨521,"pg_catalog",">",23,23,16⟩,
  ⟨666,"pg_catalog",">",25,25,16⟩,
  ⟨610,"pg_catalog",">",26,26,16⟩,
  ⟨502,"pg_catalog",">",603,603,16⟩,
  ⟨1224,"pg_catalog",">",829,829,16⟩,
  ⟨2975,"pg_catalog",">",2950,2950,16⟩,
  ⟨1695,"pg_catalog",">=",16,16,16⟩,
  ⟨415,"pg_catalog",">=",20,20,16⟩,
  ⟨1873,"pg_catalog",">=",20,21,16⟩,
  ⟨430,"pg_catalog",">=",20,23,16⟩,
  ⟨1867,"pg_catalog",">=",21,20,16⟩,
  ⟨524,"pg_catalog",">=",21,21,16⟩,
  ⟨542,"pg_catalog",">=",21,23,16⟩,
  ⟨82,"pg_catalog",">=",23,20,16⟩,
  ⟨543,"pg_catalog",">=",23,21,16⟩,
  ⟨525,"pg_catalog",">=",23,23,16⟩,
  ⟨667,"pg_catalog",">=",25,25,16⟩,
  ⟨612,"pg_catalog",">=",26,26,16⟩,
  ⟨501,"pg_catalog",">=",603,603,16⟩,
  ⟨1225,"pg_catalog",">=",829,829,16⟩,
  ⟨2977,"pg_catalog",">=",2950,2950,16⟩,
  ⟨1891,"pg_catalog",">>",20,23,20⟩,
  ⟨1879,"pg_catalog",">>",21,23,21⟩,
  ⟨1885,"pg_catalog",">>",23,23,23⟩,
  ⟨496,"pg_catalog",">>",603,603,16⟩,
  ⟨20031,"public",">^",23,23,16⟩,
  ⟨800,"pg_catalog",">^",603,603,16⟩,
  ⟨498,"pg_catalog","@>",603,603,16⟩,
  ⟨2572,"pg_catalog","|&>",603,603,16⟩,
  ⟨2573,"pg_catalog","|>>",603,603,16⟩,
  ⟨499,"pg_catalog","~=",603,603,16⟩]

private def defaults : List (Name × Nat) := [
  ⟨"brin",20⟩,
  ⟨"brin",21⟩,
  ⟨"brin",23⟩,
  ⟨"brin",25⟩,
  ⟨"brin",26⟩,
  ⟨"brin",603⟩,
  ⟨"brin",829⟩,
  ⟨"brin",2950⟩,
  ⟨"btree",16⟩,
  ⟨"btree",20⟩,
  ⟨"btree",21⟩,
  ⟨"btree",23⟩,
  ⟨"btree",25⟩,
  ⟨"btree",26⟩,
  ⟨"btree",829⟩,
  ⟨"btree",2950⟩,
  ⟨"gist",603⟩,
  ⟨"hash",16⟩,
  ⟨"hash",20⟩,
  ⟨"hash",21⟩,
  ⟨"hash",23⟩,
  ⟨"hash",25⟩,
  ⟨"hash",26⟩,
  ⟨"hash",829⟩,
  ⟨"hash",2950⟩,
  ⟨"spgist",25⟩,
  ⟨"spgist",603⟩]

def catalog : Types :=
  ⟨true,["pg_catalog","public"],schemas,(types.map (·.name)).eraseDups,
    (procs.map (·.name)).eraseDups,types,procs,[],[],[],some ⟨"postgres",[]⟩⟩

private def stock : List Family :=
  ["integer_ops","float_ops"].map fun n => ⟨⟨"pg_catalog",n,"btree"⟩,actor⟩

private def base (names : List Name) : State :=
  ⟨actor,"postgres",schemas,[actor],schemas,schemas,some "public",methods,
   (names ++ stock.map (·.key.name)).eraseDups,(operators.map (·.name)).eraseDups,
   operators,defaults,stock,[],[],stock.map (false,·.key),[]⟩

private def userTarget (path : List Name) : Option OpMemberRef := do
  guard (path.all ConversionContract.nameOk)
  match path with
  | [n] => return ⟨none,n⟩
  | [ns,n] =>
    guard (!ns.startsWith "pg_" && ns != "information_schema")
    return ⟨some ns,n⟩
  | _ => none

private def ty (n : Name) : RoutineTargetType :=
  .named ⟨⟨.named (some "pg_catalog") n,[]⟩,false,false,[]⟩

private def support (i : Nat) (associated : Option (List RoutineTargetType)) (n : Name)
    (args : List Name) : OperatorFamilyMember :=
  .support i associated ⟨[n],some (args.map (fun a => ⟨none,.unspecified,ty a⟩)),[]⟩

/-- A populated family for removing one member or an entire cross-type group. -/
private def members (method : Name) : List OperatorFamilyMember :=
  let arg := some (ty "int4")
  let intPair := some (arg,arg)
  if method == "btree" then
    (["<","<=","=",">=",">"].zipIdx 1).map (fun (op,i) =>
        .operator i [op] (some (arg,some (ty "int2"))) none) ++
      [.operator 1 ["<"] intPair none,
       support 1 none "btint42cmp" ["int4","int2"],
       support 2 (some [ty "int4"]) "btint4sortsupport" ["internal"],
       support 5 (some [ty "int4"]) "test_opclass_options_func" ["internal"]]
  else if method == "gist" then [.operator 1 ["<"] intPair (some ["float_ops"])]
  else []

private def stockAddition (cmd : OperatorFamilyDefinition) : Bool :=
  cmd.name == ["integer_ops"] && cmd.method == "btree" && (cmd.change matches .add _)

-- Avoid interpreting an unprojected system or temporary schema as absent.
private def scopedPath : List Name → Bool
  | [_] => true
  | [ns,_] => schemas.contains ns
  | _ => false

private def scopedMember : OperatorFamilyMember → Bool
  | .operator _ path _ sort => scopedPath path && sort.all scopedPath
  | _ => true

/-- Build prerequisite objects via the same typed transition rules as the
requested command. No assumptions about the order of a regression script. -/
def prepare (cmd : OperatorFamilyDefinition) : Option State := do
  let ref ← userTarget cmd.name
  let am := cmd.method
  guard (ConversionContract.nameOk am)
  match cmd.change with
  | .createClass _ _ _ items | .add items => guard (items.all scopedMember)
  | _ => pure ()
  let s := base [ref.name]
  if !methods.any (fun m => m.name == am && m.kind == "i") ||
      ref.schema.any (!schemas.contains ·) || stockAddition cmd then return s
  -- A same-named btree family could also be selected by FOR ORDER BY.
  let available := fun (r : OpMemberRef) =>
    !InitialCatalog.Operators.present false am r && !InitialCatalog.Operators.present true am r &&
      (!InitialCatalog.Operators.present false "btree" ⟨none,r.name⟩ ||
        stock.any (·.key.name == r.name))
  guard (available ref)
  let step := fun (st : State) (path : List Name) (change : OperatorFamilyChange) =>
    (apply st catalog ⟨path,am,change⟩).toOption
  match cmd.change with
  | .createClass _ _ (some f) _ =>
    let other ← userTarget f
    guard (available other)
    step (base [ref.name,other.name]) f .createFamily
  | .createFamily | .createClass .. => return s
  | .drop true .. =>
    let rows := if am == "btree" || am == "hash" then
      [OperatorFamilyMember.operator 1 [if am == "btree" then "<" else "="] none none]
      else [.storage (ty "int4")]
    step s cmd.name (.createClass false (ty "int4") none rows)
  | .add .. => step s cmd.name .createFamily
  | .remove .. | .drop false .. =>
    let ready ← step s cmd.name .createFamily
    if (members am).isEmpty then return ready
    step ready cmd.name (.add (members am))

/-- Existing stock members and classes cannot occupy a slot involving a
new type, or refer to a new operator. Reject inconclusive stock probes. -/
private def fresh (m : Member) :=
  (m.slot.left ≥ 20000 || m.slot.right ≥ 20000) && m.object ≥ 20000

def compact (source : String) : Bool := Id.run do
  let .ok obj := Lean.Json.parse source >>= Lean.Json.getObj? | return false
  return obj.get? "tables" == some (.arr #[]) && obj.toList.all fun (key,v) =>
    key == "tables" || (key == "rawModeVariables" && v == .arr #[])

structure Receipt (source : String) (cmd : OperatorFamilyDefinition) where
  context : compact source = true
  before : State
  prepared : prepare cmd = some before
  input : legal before catalog = true
  after : State
  issue : Option String
  evidence : match issue with
    | none => apply before catalog cmd = .ok after ∧ legal after catalog = true
    | some code => apply before catalog cmd = .error (.sql code) ∧ after = before
  disjoint : stockAddition cmd = true → issue = none ∧ after.members.all fresh = true

variable {source : String} {cmd : OperatorFamilyDefinition}

def Receipt.certificate (r : Receipt source cmd) (ok : r.issue = none) :
    Certificate (some r.before) (some catalog) cmd := by
  have h := r.evidence
  rw [ok] at h
  exact ⟨r.before,catalog,⟨rfl,rfl⟩,r.input,r.after,h.1,h.2⟩

theorem Receipt.excludes (r : Receipt source cmd) (err : r.issue = some code)
    (cert : Certificate (some r.before) (some catalog) cmd) : False := by
  have h := r.evidence
  rw [err] at h
  exact sqlstate_excludes_certificate _ _ _ code h.1 cert

def Receipt.unchanged (r : Receipt source cmd) : Bool := r.before == r.after

private def projection (s : State) : Json :=
  Json.mkObj [("families",toJson (s.families.filter (·.key.schema != "pg_catalog"))),
    ("classes",toJson s.classes),("members",toJson s.members),("defaults",toJson s.defaults)]

/-- Expose the type and callable identities of actual catalog rows,
including dependencies that disappear on DROP. -/
private def references (s t : State) : Json :=
  let rows := s.members ++ t.members
  let classes := s.classes ++ t.classes
  let op := operators.filter fun o => rows.any (fun m => !m.slot.isFunction && m.object == o.oid)
  let fn := procs.filter fun p => rows.any (fun m => m.slot.isFunction && m.object == p.oid)
  let ty := types.filter fun a =>
    classes.any (fun c => c.input == a.oid || c.storage == a.oid) ||
    rows.any (fun m => m.slot.left == a.oid || m.slot.right == a.oid) ||
    fn.any (fun p => p.args.contains a.oid || p.result == a.oid) || op.any (·.result == a.oid)
  Json.mkObj [("types",toJson ty),("functions",toJson fn),("operators",toJson op)]

def Receipt.json (r : Receipt source cmd) : Json :=
  Json.mkObj [("method",toJson (methods.find? (·.name == cmd.method))),
    ("references",references r.before r.after),("before",projection r.before),
    ("after",projection r.after),("sqlstate",toJson r.issue)]

def conditions := [
  "PostgreSQL 16.15 postgres, sqlean_test superuser, default path, projected methods, types, operators, support functions and defaults from docs/family-transitions.md.",
  "The indicated user classes, families and members exist exactly as shown before the statement. No outside dependencies, extensions, temporary objects or event triggers affect them.",
  "Stock integer_ops additions use new types and routines or operators, disjoint from existing member slots."]

def check? (source : String) (cmd : OperatorFamilyDefinition) : Option (Receipt source cmd) := do
  if context : compact source = true then
    match prep : prepare cmd with
    | none => none
    | some s =>
      if wf : legal s catalog = true then
        match step : apply s catalog cmd with
        | .error .outside => none
        | .error (.sql code) =>
          if outside : stockAddition cmd = true then none
          else return ⟨context,s,prep,wf,s,some code,⟨step,rfl⟩,fun h => False.elim (outside h)⟩
        | .ok out =>
          if disjoint : stockAddition cmd = true → out.members.all fresh = true then
            if valid : legal out catalog = true then
              return ⟨context,s,prep,wf,out,none,⟨step,valid⟩,fun h => ⟨rfl,disjoint h⟩⟩
            else none
          else none
      else none
  else none

end SQLean.OperatorFamilyDefinitionContract.Transitions

namespace SQLean.OpFamilyContract.Transitions
abbrev conditions := OperatorFamilyDefinitionContract.Transitions.conditions
abbrev check? := OperatorFamilyDefinitionContract.Transitions.check?
end SQLean.OpFamilyContract.Transitions
