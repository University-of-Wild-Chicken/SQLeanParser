import SQLean.InitialCatalog.StandaloneDefinition
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.Objects
import SQLean.WrittenDomainContract.Checker
import SQLean.WrittenDomainContract.Json
import SQLean.SuppliedUtility

/-!
Independent, conditional definition checks under the stock 16.15 catalog.
Keep the target lookup before expression analysis, and separate guarded
absence from a resolved pg_proc entry of the wrong kind. Fresh OIDs used
inside a transition are local names, never physical allocation promises.
-/
namespace SQLean.InitialCatalog.ControlDefinitions
open Advanced
open Lean (Json toJson)

private def reason? : Advanced.Statement → Option String
  | .typeDefinition _ => some "type_definition.catalog"
  | .writtenDomain _ => some "domain.catalog"
  | .baseType _ => some "base_type.coverage"
  | .structuredType _ => some "structured_type.coverage"
  | .searchDefinition _ => some "create_text_search.catalog"
  | .operatorObject _ => some "operator_object.catalog"
  | _ => none

def relevant (stmt : Advanced.Statement) := (reason? stmt).isSome

structure Result where
  rule : String
  state : Option String
  effect : Json := .null
  skipped : Bool := false

private def reject (rule code : String) : Result := {rule, state := some code}

private def plainName : List Name → Option Name
  | [n] | ["public",n] => if TableNamespace.idOK n then some n else none
  | _ => none

private def composite (cmd : TypeDefinition) : Option Result := do
  match cmd.action with
  | .storage _ | .alterComposite .. =>
    let .reject code _ ← Definitions.decide? (Definitions.composite cmd) | none
    return reject "type-lookup" code
  | .createComposite [(a,t),(b,u)] =>
    -- Both fields bind to known stock types. Attribute names share
    -- a single namespace even across scalar and array declarations.
    guard (a == b && cmd.schema.all (· == "public"))
    for ty in [t,u] do
      guard (ty.modifiers.isEmpty && (ty.name matches .int | .array .int |
        .declaredArray .int true [] | .declaredArray .int false [none]))
      let .accept .. ← Definitions.decide? (Definitions.composite
        {cmd with action := .createComposite [(a,ty)]}) | none
    return reject "duplicate-attribute" "42701"
  | _ => none

/-- Reuse the closed scalar inventory, not the target spelling, for an
ALTER lookup. WrittenDomainContract checks the original qualification,
including database and object kind, before examining DEFAULT. -/
private def alterDomain (d : WrittenDomain) : Option Result := do
  guard (d.edit matches .setDefault .setToDefault |
    .add (.rule ⟨none,.check .setToDefault,[]⟩))
  let n ← d.path.getLast?
  guard (d.path.all TableNamespace.idOK &&
    (d.path matches ["public",_] | ["pg_catalog",_] | [_,"public",_] | [_,"pg_catalog",_]) &&
    (!catalogNames.contains n || Definitions.stockScalars.contains n))
  let basis : WrittenDomain := ⟨[n],.create (.named ⟨⟨.int,[]⟩,false,false,[]⟩) []⟩
  let s ← Definitions.domainState basis
  let .rejected code .. := WrittenDomainContract.decideDomain s d | none
  guard (["0A000","42704","42809"].contains code)
  return reject "domain-lookup" code

private def arrayDomain (d : WrittenDomain) : Option Result := do
  let n ← plainName d.path
  let .create (.named t) [.rule ⟨none,.check
    (.binary .lt (.call ["cardinality"] [.column none "value" none]) (.literal (.int _))),[]⟩] :=
    d.edit | none
  guard (n != "cardinality" && n.utf8ByteSize ≤ 57 && t.base.name == .int &&
    t.base.modifiers.isEmpty && !t.setOf && t.bounds == [none] && !t.arrayKeyword)
  let base ← Definitions.domainState d
  let s := {base with closedRoutines := ["cardinality"], routines := [⟨"pg_catalog","cardinality"⟩],
                      closedNames := ("cardinality" :: base.closedNames).eraseDups}
  let .accepted c := WrittenDomainContract.decideDomain s d | none
  let [row] := c.after.domains | none
  guard (row.base == ⟨"pg_catalog","_int4"⟩ && row.dimensions == 1 && row.expressionChecks.length == 1)
  return ⟨"domain-expression",none,Json.mkObj [("domain",toJson row),("array",toJson ("_" ++ n)),
    ("functionOid",toJson 3179),("baseOid",toJson 1007)],false⟩

/-- int2vector is an array type for IsBinaryCoercible to anyarray. It
has no exact btree default. Preserve the full competing class inventory. -/
private def vectorState (n m : Name) : StructuredTypeContract.State :=
  let s := TypeCreation.structured [n,"_" ++ n,m,"_" ++ m] [] []
  let vector : BaseTypeContract.TypeRow :=
    {oid := 22, name := "int2vector", schema := "pg_catalog", owner := "sqlean_test",
     category := "A", element := 21, arrayOid := 1006, subscript := 6179,
     input := 40, output := 41, receive := 2410, send := 2411}
  let catalog := {s.catalog with
    types := vector :: s.catalog.types,
    pinnedTypes := 22 :: s.catalog.pinnedTypes, closedTypes := vector.name :: s.catalog.closedTypes}
  {s with catalog, typeUsage := 22 :: s.typeUsage, closedOpclassTypes := 22 :: s.closedOpclassTypes,
          binaryCoercions := (22,2277) :: s.binaryCoercions}

private def rangeType (cmd : StructuredTypeDDL) : Option Result := do
  let .range path [opt] := cmd | none
  let n ← plainName path
  guard (!catalogNames.contains n)
  if !StructuredTypeContract.rangeKeys.contains opt.name && opt.value.isNone &&
      TableNamespace.idOK opt.name then
    let .error (.sql code) := StructuredTypeContract.options (TypeCreation.structured [n] [] []) [opt] | none
    return reject "range-option" code
  let some (.name p) := opt.value | none
  guard (opt.name == "subtype" && (p == ["int2vector"] || p == ["pg_catalog","int2vector"]))
  let m ← (StructuredTypeContract.multiName n).toOption
  guard ([n,m,"_" ++ n,"_" ++ m].all (fun x => TableNamespace.idOK x &&
    !catalogNames.contains x && !routineNames.contains x))
  let .ok c := StructuredTypeContract.check (some (vectorState n m)) cmd | none
  let after := c.after
  let [row] := after.ranges | none
  guard (row.subtype == 22 && row.opclass == 10000 && row.collation == 0 && row.difference == 0 &&
    row.canonical == 0 && after.constructors.length == 5 && after.casts.length == 1)
  return ⟨"range-subtype",none,Json.mkObj [
    ("name",toJson n),("array",toJson ("_" ++ n)),("multirange",toJson m),
    ("multiArray",toJson ("_" ++ m)),("subtype",toJson row.subtype),("opclass",toJson row.opclass),
    ("constructors",toJson (after.constructors.map (·.source)))],false⟩

private def search (schema : String) (d : SearchDefinition) : Option Result := do
  if let some c := SuppliedUtility.check? schema (.searchDefinition d) then
    let .reject problem := c.outcome | none
    return reject "search-options" problem.state
  let .configuration := d.kind | none
  let [⟨"parser",some (.name [ns,_])⟩] := d.options | none
  guard (unknownSchema ns && (plainName d.name).isSome)
  let .reject code _ ← Definitions.decide? (Objects.evaluate (.searchDefinition d)) | none
  return reject "parser-namespace" code

/-- Only exact input OIDs count for DROP. FunctionInventory contains
ordinary functions, so a matching key refutes the aggregate kind even
under IF EXISTS. An absent key here proves nothing. -/
private def inputs (id : AggregateIdentity DataType) : Option (List Nat) := do
  guard (id.ref.schema.all (· == "pg_catalog") && id.ordered.isNone && id.direct.length ≤ 100)
  id.direct.mapM fun t =>
    (RoutineLookup.inputOid ⟨none,.unspecified,.named ⟨t,false,false,[]⟩⟩).toOption

structure Ordinary (id : AggregateIdentity DataType) where
  row : FunctionInventory.Signature
  member : row ∈ FunctionInventory.signatures
  name : row.name = id.ref.name
  exact : inputs id = some row.inputs

def ordinary? (id : AggregateIdentity DataType) : Option (Ordinary id) := do
  let ⟨ids,bound⟩ ← (inputs id).attach
  let ⟨row,found⟩ ← (FunctionInventory.signatures.find? fun (f : FunctionInventory.Signature) =>
    f.name == id.ref.name && f.inputs == ids).attach
  have same := List.find?_some found
  have both := Bool.and_eq_true_iff.mp same
  have h : row.inputs = ids := eq_of_beq both.2
  return ⟨row,List.mem_of_find?_eq_some found,eq_of_beq both.1,h.symm ▸ bound⟩

private def removal (cmd : WrittenOperatorObjectDDL) : Option Result := do
  if let .dropAggregates true _ [a] := cmd then
    if let some c := ordinary? a then
      let row := c.row
      return ⟨"aggregate-kind",some "42809",Json.mkObj [("functionOid",toJson row.oid),
        ("inputOids",toJson row.inputs)],false⟩
  guard (cmd matches .dropAggregates true .. | .dropAggregateDefinitions true .. |
    .dropOperators true .. | .dropOperatorDefinitions true ..)
  match ← Definitions.decide? (Objects.evaluate (.operatorObject cmd)) with
  | .accept row _ =>
    guard (row.skipped && (cmd matches .dropAggregates .. | .dropAggregateDefinitions ..))
    return ⟨"guarded-aggregate",none,.null,true⟩
  | .reject code _ =>
    guard ((cmd matches .dropOperators .. | .dropOperatorDefinitions ..) && ["2BP01","22023"].contains code)
    return reject "operator-lookup" code

private def derive (schema : String) (stmt : Advanced.Statement) : Option Result := do
  match stmt with
  | .typeDefinition d => composite d
  | .writtenDomain d => alterDomain d <|> arrayDomain d
  | .structuredType c => rangeType c
  | .operatorObject c => removal c
  | .searchDefinition c => search schema c
  | .baseType cmd =>
    guard (cmd.target.length ≥ 3 && cmd.target.all TableNamespace.idOK)
    let c ← StandaloneDefinition.check? schema stmt
    return ⟨"base-qualification",c.issue,c.json,false⟩
  | _ => none

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  pending : reason? stmt = some reason
  result : Result
  selected : derive schema stmt = some result

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Certificate schema reason stmt) := do
  if pending : reason? stmt = some reason then
    if compact : StandaloneUtility.accepts schema then
      let ⟨result,selected⟩ ← (derive schema stmt).attach
      return ⟨compact,pending,result,selected⟩
  none

theorem Certificate.unique (c d : Certificate schema reason stmt) : c.result = d.result :=
  Option.some.inj (c.selected.symm.trans d.selected)

def Certificate.profile (_ : Certificate schema reason stmt) := "sqlean-pg16-control-definitions-v0.1"

def Certificate.unchanged (c : Certificate schema reason stmt) := c.result.skipped

def Certificate.issue (c : Certificate schema reason stmt) : Option SelectContract.Diagnostic :=
  c.result.state.map fun code =>
    ⟨"postgresql." ++ code,"Definition lookup or analysis failed under the stated stock catalog assumptions"⟩

def Certificate.conditions (_ : Certificate schema reason stmt) :=
  Definitions.conditionsFor stmt ++ match stmt with
  | .operatorObject _ | .searchDefinition _ => Objects.conditionsFor stmt ++
    ["IF EXISTS suppresses absence only. Exact function signatures and operand modifiers use stock OIDs."]
  | .writtenDomain _ =>
    ["The stock cardinality(anyarray) returns int4 (OID 3179 for the function). No competing overloads or user types exist. CHECK is stored without testing future values."]
  | .structuredType _ =>
    ["Stock int2vector (OID 22), complete btree class inventory, and array_ops (OID 10000) on anyarray. Allocated type, cast and routine OIDs are symbolic."]
  | _ => ["The requested public names are initially unoccupied. Namespace privileges and type lookups use the bootstrap role."]

def Certificate.fields (c : Certificate schema reason stmt) : List (String × Json) :=
  [("controlDefinition",Json.mkObj [("rule",toJson c.result.rule),
    ("sqlstate",toJson c.result.state),("effect",c.result.effect)])]

end SQLean.InitialCatalog.ControlDefinitions
