import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.OperatorDDL
import SQLean.InitialCatalog.Objects
import SQLean.OperatorFamilyDefinitionContract.PrerequisiteJson
import SQLean.OperatorObjectContract.Spec

/-! Conditional operator DDL on the stock PostgreSQL 16.15 catalog.
All commands are independent. A compact table list alone does not close
the operator, function, method or dependency inventories. -/
namespace SQLean.InitialCatalog.StandaloneOperators
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .opFamily _ | .writtenOpFamily _ | .operatorObject _ => true
  | _ => false

private def path := ["pg_catalog","public"]

private def int4 : ConversionContract.TypeEntry :=
  ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩

namespace Restriction
open OperatorObjectContract

private def eqsel : ConversionContract.Proc :=
  ⟨101,"pg_catalog","eqsel",[2281,26,2281,23],701,"f",false,"s",true,true,true⟩

/-- The exact keys reachable by the three operand types, including
reciprocal negators. The protection against DROP is retained. This is
a projection for changing an estimator, never a removal inventory. -/
private def stock : State :=
  let types : List ConversionContract.TypeEntry := [int4,
    ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
    ⟨2277,"pg_catalog","anyarray","p",true,true,true,true,none,false,-1,false,"d"⟩]
  let ops : List Row := [
    ⟨96,"pg_catalog","=",23,23,16,65,96,518,101,105,true,true,true,true,false⟩,
    ⟨98,"pg_catalog","=",25,25,16,67,98,531,101,105,true,true,true,true,false⟩,
    ⟨518,"pg_catalog","<>",23,23,16,144,518,96,102,106,false,false,true,true,false⟩,
    ⟨531,"pg_catalog","<>",25,25,16,157,531,98,102,106,false,false,true,true,false⟩,
    ⟨2750,"pg_catalog","&&",2277,2277,16,2747,2750,0,3817,3818,false,false,true,true,false⟩]
  ⟨⟨true,path,path,types.map (·.name),["eqsel"],types,[eqsel],[],[],[],none⟩,
    ["public"],["=","&&"],ops,[],some path⟩

private def settings : List EstimatorSetting := [⟨"restrict",some ⟨none,"eqsel"⟩⟩]

/-- The owner may change the selectivity estimator of these built-ins.
This separate judgment does not relax the general protection rule. -/
structure Edit (cmd : Cmd) where
  id : OperatorIdentity DataType
  parsed : cmd = .alter id settings
  args : Nat × Nat
  typed : operandIds stock id = some args
  row : Row
  found : operatorRow stock id.ref args = some row
  permitted : (id.ref.schema.all (· == "pg_catalog") && stock.closedOperators.contains id.ref.name &&
    row.owned && row.protectedObject && row.implementation > 0 && row.result == 16) = true
  selected : Estimator stock false row.restriction (setting "restrict" settings) 101
  kept : Estimator stock true row.joinEstimator (setting "join" settings) row.joinEstimator
  valid : legal stock = true
  validAfter : legal (updateEstimators stock row.oid 101 row.joinEstimator) = true

def check? (cmd : Cmd) : Option (Edit cmd) := do
  match parsed : cmd with
  | .alter id [⟨"restrict",some ⟨none,"eqsel"⟩⟩] =>
    let ⟨args,typed⟩ ← (operandIds stock id).attach
    let ⟨row,found⟩ ← (operatorRow stock id.ref args).attach
    if ok : (id.ref.schema.all (· == "pg_catalog") && stock.closedOperators.contains id.ref.name &&
        row.owned && row.protectedObject && row.implementation > 0 && row.result == 16) = true then
      if wf : legal stock = true ∧ legal (updateEstimators stock row.oid 101 row.joinEstimator) = true then
        have selected : Estimator stock false row.restriction (some (some ⟨none,"eqsel"⟩)) 101 :=
          .apply (proc := eqsel) rfl rfl rfl rfl ⟨rfl,by decide,rfl,rfl,rfl⟩ rfl
        return ⟨id,parsed,args,typed,row,found,ok,selected,.keep,wf.1,wf.2⟩
    none
  | _ => none

/-- Every other key retains all of its attributes. -/
theorem Edit.preserved (e : Edit cmd) (other : Row) (member : other ∈ stock.operators)
    (different : other.oid ≠ e.row.oid) :
    other ∈ (updateEstimators stock e.row.oid 101 e.row.joinEstimator).operators := by
  apply List.mem_map.mpr
  exact ⟨other,member,by simp [different]⟩

def Edit.json (e : Edit cmd) : Json :=
  Json.mkObj [("oid",toJson e.row.oid),("operator",toJson e.row.name),
    ("operandOids",toJson [e.row.left,e.row.right]),("before",toJson e.row.restriction),
    ("after",toJson 101),("join",toJson e.row.joinEstimator),("implementation",toJson e.row.implementation)]

end Restriction

namespace Gin
open OperatorFamilyDefinitionContract

private def catalog : Types :=
  ⟨true,path,path,["int4"],["abs"],[int4],
    [⟨1397,"pg_catalog","abs",[23],23,"f",false,"i",true,true,true⟩],[],[],[],none⟩

private def arrayKey : Key := ⟨"pg_catalog","array_ops","gin"⟩

/-- Include the visible array family and all four pg_amop keys, which
are for anyarray/anyarray, never int4/int4. Only the latter pair can be
requested by the deletion rule. -/
private def stock (names : List Name) : State :=
  { actor := "sqlean_test", database := "postgres", schemas := path
    ownedRoles := ["sqlean_test"], ownedSchemas := ["public"], createSchemas := ["public"]
    creationSchema := some "public"
    methods := [⟨"gin",2742,"i",0,7,7,false,true,"gin"⟩]
    closedNames := ("array_ops" :: names).eraseDups, closedOperators := ["<"]
    operators := [⟨97,"pg_catalog","<",23,23,16⟩], defaults := []
    families := [⟨arrayKey,"sqlean_test"⟩], classes := []
    members := [2750,2751,2752,1070].zipIdx.map fun (oid,i) =>
      ⟨arrayKey,⟨false,i+1,2277,2277⟩,oid,none,none,false,true,false⟩
    protectedObjects := [(false,arrayKey)], restrictedObjects := [] }

private def intArg (t : RoutineTargetType) : Bool :=
  match t with
  | .named ⟨ty,false,false,[]⟩ => ConversionContract.bindType catalog ty == some int4
  | _ => false

private def less (p : List Name) := p == ["<"] || p == ["pg_catalog","<"]

/-- Resolve sort families before rejecting an unsupported ordering.
A duplicate operator slot precedes resolution of later support functions.
Only an explicitly typed abs(int4) can read the projected pg_proc row. -/
private def scope (cmd : OperatorFamilyDefinition) : Option State := do
  guard (cmd.method == "gin")
  match cmd.change with
  | .remove [⟨false,n,[l,r]⟩] =>
    guard ((cmd.name == ["array_ops"] || cmd.name == ["pg_catalog","array_ops"]) &&
      n > 0 && n ≤ 32767 && intArg l && intArg r)
    return stock []
  | .createClass false t none items =>
    let name ← cmd.name.getLast?
    guard ((cmd.name == [name] || cmd.name == ["public",name]) &&
      TableNamespace.idOK name && intArg t)
    match items with
    | [.operator 1 op none (some order)] =>
      let sort ← order.getLast?
      guard (less op && TableNamespace.idOK sort && !((Operators.families "btree").contains sort) &&
        (order == [sort] || order == ["pg_catalog",sort]))
      return stock [name,sort]
    | [.operator 1 op none none,.support 1 none fn] =>
      guard (less op && (fn.path == ["abs"] || fn.path == ["pg_catalog","abs"]) &&
        fn.indirection.isEmpty)
      let some [⟨none,.unspecified,arg⟩] := fn.arguments | none
      guard (intArg arg)
      return stock [name]
    | .operator 1 op none none :: .operator 1 op' none none :: _ =>
      guard (less op && less op')
      return stock [name]
    | _ => none
  | _ => none

inductive Outcome (s : State) (cmd : OperatorFamilyDefinition) where
  | accept (after : State) (step : OperatorFamilyDefinitionContract.apply s catalog cmd = .ok after)
      (valid : legal after catalog = true)
  | reject (code : String) (error : OperatorFamilyDefinitionContract.apply s catalog cmd = .error (.sql code))

structure Proof (stmt : Advanced.Statement) where
  cmd : OperatorFamilyDefinition
  parsed : Prerequisites.command? stmt = some cmd
  before : State
  restricted : scope cmd = some before
  valid : legal before catalog = true
  outcome : Outcome before cmd

theorem accepted {s cmd after} (input : legal s catalog = true)
    (step : OperatorFamilyDefinitionContract.apply s catalog cmd = .ok after)
    (output : legal after catalog = true) :
    Nonempty (Certificate (some s) (some catalog) cmd) :=
  ⟨⟨s,catalog,⟨rfl,rfl⟩,input,after,step,output⟩⟩

def check? (stmt : Advanced.Statement) : Option (Proof stmt) := do
  let ⟨cmd,parsed⟩ ← (Prerequisites.command? stmt).attach
  let ⟨s,h⟩ ← (scope cmd).attach
  if valid : legal s catalog then
    match step : OperatorFamilyDefinitionContract.apply s catalog cmd with
    | .ok after =>
      if wf : legal after catalog then return ⟨cmd,parsed,s,h,valid,.accept after step wf⟩
      none
    | .error (.sql code) => return ⟨cmd,parsed,s,h,valid,.reject code step⟩
    | _ => none
  else none

def added (s after : State) : OperatorDDL.Added :=
  ⟨after.families.filter (!s.families.contains ·),after.classes.filter (!s.classes.contains ·),
    after.members.filter (!s.members.contains ·)⟩

end Gin

inductive Rule : Advanced.Statement → Type where
  | legacy (cmd : OpFamilyContract.Cmd)
      (valid : Definitions.Decision (Operators.evaluate cmd)) : Rule (.opFamily cmd)
  | family (valid : Definitions.Decision (OperatorDDL.evaluate stmt)) : Rule stmt
  | gin (valid : Gin.Proof stmt) : Rule stmt
  | skipped (row : Objects.Row) (lookup : Objects.evaluate stmt = some (.ok row))
      (absent : row.skipped = true) : Rule stmt
  | estimate (cmd : OperatorObjectContract.Cmd) (edit : Restriction.Edit cmd) : Rule (.operatorObject cmd)

private def family? (stmt : Advanced.Statement) : Option (Rule stmt) := do
  if let some valid := Definitions.decide? (OperatorDDL.evaluate stmt) then return .family valid
  return .gin (← Gin.check? stmt)

private def selectRule (stmt : Advanced.Statement) : Option (Rule stmt) :=
  match stmt with
  | .opFamily cmd => do
    if let some valid := Definitions.decide? (Operators.evaluate cmd) then return .legacy cmd valid
    family? (.opFamily cmd)
  | .writtenOpFamily cmd => family? (.writtenOpFamily cmd)
  | .operatorObject cmd => do
    if let some edit := Restriction.check? cmd then return .estimate cmd edit
    guard (cmd matches .dropOperators true _ (_ :: _ :: _) | .dropOperatorDefinitions true _ (_ :: _ :: _))
    let .accept row h ← Definitions.decide? (Objects.evaluate (.operatorObject cmd)) | none
    if absent : row.skipped then return .skipped row h absent
    none
  | _ => none

structure Certificate (source : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts source = true
  rule : Rule stmt
  checked : selectRule stmt = some rule

def check? (source reason : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  guard (relevant stmt && reason == (if stmt matches .operatorObject _ then "operator_object.catalog" else "opfamily.catalog"))
  if ok : StandaloneUtility.accepts source then
    let ⟨rule,h⟩ ← (selectRule stmt).attach
    return ⟨ok,rule,h⟩
  none

def Certificate.profile (c : Certificate source stmt) : String :=
  match c.rule with
  | .legacy .. => OpFamilyContract.profileName
  | .family .. | .gin .. => OperatorDDL.profileName
  | .skipped .. => Objects.profileName
  | .estimate .. => OperatorObjectContract.profileName

def Certificate.issue (c : Certificate source stmt) : Option SelectContract.Diagnostic :=
  let error := fun (code message : String) => some (SelectContract.Diagnostic.mk ("postgresql." ++ code) message)
  match c.rule with
  | .legacy _ (.reject code _) => error code "Object lookup or definition failed in the initial catalog"
  | .family (.reject code _) => error code "Operator family or class definition failed"
  | .gin g => match g.outcome with
    | .reject code _ => error code "Operator family or class definition failed"
    | _ => none
  | _ => none

def Certificate.unchanged (c : Certificate source stmt) : Bool :=
  match c.rule with
  | .legacy _ (.accept row _) => row.skipped
  | .skipped .. => true
  | .estimate _ e => e.row.restriction == 101
  | _ => false

def Certificate.conditions (c : Certificate source stmt) : List String :=
  match c.rule with
  | .legacy .. => Operators.conditions
  | .family .. => OperatorDDL.conditions
  | .gin .. => Operators.conditions ++ [
    "Stock GIN array_ops search slots are declared on anyarray. The int4 comparison and abs(int4) resolve exactly. Creation describes catalog rows only and does not validate index usability."]
  | .skipped .. => Objects.conditionsFor stmt
  | .estimate .. => Operators.conditions ++ [
    "The bootstrap owner may alter the selectivity estimator on these pinned built-ins. Only projected pg_operator values are compared. Planner estimates, locks, caches and physical tuple writes are external."]

def Certificate.fields [Lean.ToJson Operators.Output] [Lean.ToJson OperatorDDL.Added] [Lean.ToJson Objects.Row]
    (c : Certificate source stmt) : List (String × Json) :=
  let detail := fun (rule : String) => ("standaloneOperator", Json.mkObj [
    ("rule",toJson rule),("sqlstate",toJson (c.issue.map fun d => (d.code.dropPrefix "postgresql.").toString))])
  match c.rule with
  | .legacy _ (.accept row _) => [detail "lookup",("outputOperatorObject",toJson row)]
  | .legacy .. => [detail "lookup"]
  | .family (.accept rows _) => [detail "definition",("addedOperatorFamilyRows",toJson rows)]
  | .family .. => [detail "definition"]
  | .gin g => match g.outcome with
    | .accept after .. => [detail "gin",("addedOperatorFamilyRows",toJson (Gin.added g.before after))]
    | _ => [detail "gin"]
  | .skipped row .. => [detail "guarded-drop",("outputInitialObject",toJson row)]
  | .estimate _ e => [detail "restriction",("operatorEstimator",e.json)]

end SQLean.InitialCatalog.StandaloneOperators
