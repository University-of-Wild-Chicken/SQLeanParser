import SQLean.BaseTypeContract.Spec
import SQLean.CollationVersionContract.Spec
import SQLean.ConversionContract.Spec
import SQLean.TypeModifierContract.Spec
import SQLean.WrittenDomainContract.Spec

namespace SQLean.StructuredTypeContract
open Advanced
abbrev Issue := BaseTypeContract.Issue
abbrev Result := BaseTypeContract.Result
abbrev Ty := BaseTypeContract.TypeRow
abbrev Proc := BaseTypeContract.Routine
abbrev need := BaseTypeContract.need
abbrev covered := BaseTypeContract.covered

def profileName := "sqlean-pg16-range-composite-types-v0.1"

structure Opclass where
  oid : Nat
  schema : Name
  name : Name
  input : Nat
  defaultClass : Bool
  deriving Repr, BEq, Inhabited

structure RangeRow where
  oid : Nat
  subtype : Nat
  multi : Nat
  collation : Nat
  opclass : Nat
  canonical : Nat
  difference : Nat
  deriving Repr, BEq, Inhabited

structure Constructor where
  oid : Nat
  source : Name
  strict : Bool
  variadic : Nat
  /-- Internal dependency on the type whose constructor this is. -/
  parent : Nat
  owner : Nat := 10
  volatility : String := "i"
  parallel : String := "s"
  deriving Repr, BEq, Inhabited

structure Cast where
  oid : Nat
  source : Nat
  target : Nat
  function : Nat
  context : String := "e"
  method : String := "f"
  deriving Repr, BEq, Inhabited

structure Attribute where
  name : Name
  oid : Nat
  modifier : Int
  collation : Nat
  deriving Repr, BEq, Inhabited

structure Composite where
  relation : Nat
  type : Nat
  attributes : List Attribute
  deriving Repr, BEq, Inhabited

/-- The layout preserves pg_attribute.attnum through dropped slots. A populated layout identifies
a stand-alone composite. Independence excludes stored dependent values, rewrite objects and typed tables. -/
structure AlterRelation where
  schema : Name
  name : Name
  owner : Name
  layout : Option (List (Option Attribute))
  independent : Bool
  deriving Repr, BEq, Inhabited

structure State where
  catalog : BaseTypeContract.State
  collations : CollationVersionContract.State
  createSchemas : List Name
  closedCollations : List Name
  typeUsage : List Nat
  /-- Complete pg_opclass entries for btree and binary-coercibility of each subject type. -/
  classes : List Opclass
  closedOpclassTypes : List Nat
  binaryCoercions : List (Nat × Nat)
  executable : List Nat
  immutable : List Nat
  ranges : List RangeRow
  constructors : List Constructor
  casts : List Cast
  composites : List Composite
  /-- Complete pg_class name inventory for the subject composite names. -/
  closedRelations : List Name
  existingRelations : List (Name × Name)
  freshObjects : List Nat
  alterRelations? : Option (List AlterRelation) := none
  deriving Repr, BEq, Inhabited

def legal (s : State) : Bool :=
  BaseTypeContract.legal s.catalog && CollationVersionContract.legal s.collations &&
  s.collations.database == s.catalog.database && s.collations.searchPath == s.catalog.searchPath &&
  s.createSchemas.all (fun n => s.catalog.namespaces.any (·.name == n)) &&
  (s.classes.map (·.oid)).Nodup && (s.classes.map fun c => (c.schema,c.name)).Nodup &&
  s.classes.all (fun c => c.oid > 0 && s.catalog.namespaces.any (·.name == c.schema)) &&
  (s.ranges.map (·.oid)).Nodup && (s.constructors.map (·.oid)).Nodup &&
  (s.casts.map (·.oid)).Nodup && (s.composites.map (·.type)).Nodup &&
  s.alterRelations?.all (fun rs => (rs.map fun r => (r.schema,r.name)).Nodup && rs.all fun r =>
    s.existingRelations.contains (r.schema,r.name) && BaseTypeContract.exact r.owner &&
    r.layout.all fun slots => slots.length ≤ 1600 && ((slots.filterMap id).map (·.name)).Nodup &&
      s.catalog.types.any fun t => t.schema == r.schema && t.name == r.name && t.owner == r.owner && t.kind == "c" &&
        s.composites.any (fun c => c.type == t.oid && slots.filterMap id == c.attributes)) &&
  s.freshObjects.Nodup && s.freshObjects.all (fun oid => 16384 ≤ oid && oid < 2^32 &&
    !s.catalog.routines.any (·.oid == oid) && !s.composites.any (·.relation == oid) && !s.casts.any (·.oid == oid))

def qualified (s : State) : List Name → Result (Option Name × Name)
  | [n] => pure (none,n)
  | [ns,n] => pure (some ns,n)
  | [db,ns,n] => do need (db == s.catalog.database) "0A000"; return (some ns,n)
  | _ => throw (.sql "42601")

def creation (s : State) (path : List Name) : Result (Name × Name) := do
  let (schema,n) ← qualified s path
  let some ns := schema <|> s.catalog.creationSchema | throw (.sql "3F000")
  let _ ← BaseTypeContract.resolveSpace s.catalog ns false
  need (s.catalog.superuser || s.createSchemas.contains ns) "42501"
  covered (s.catalog.closedTypes.contains n) "complete target type namespace"
  return (ns,n)

def lookupPath (s : State) (names : List Name) : Result (List Name × Name) := do
  let (schema,n) ← qualified s names
  if let some ns := schema then
    let _ ← BaseTypeContract.resolveSpace s.catalog ns true
    return ([ns],n)
  return (s.catalog.searchPath,n)

def collation (s : State) (path : List Name) : Result Nat := do
  let (_,n) ← lookupPath s path
  let (ns,_) ← qualified s path
  covered (s.closedCollations.contains n) "collation encodings and namespace"
  let some row := CollationVersionContract.resolve s.collations ⟨n,ns,none⟩ | throw (.sql "42704")
  return row.oid

def support (s : State) (path : List Name) (args : List Nat) (ret : Nat) : Result Nat := do
  let (spaces,n) ← lookupPath s path
  covered (s.catalog.closedRoutines.contains n) "complete support-function overloads"
  let some f := spaces.findSome? fun ns => s.catalog.routines.find? fun f => f.schema == ns && f.name == n && f.args == args
    | throw (.sql "42883")
  covered (f.kind == "f") "ordinary support function"
  need (f.result == ret && s.immutable.contains f.oid) "42P17"
  need (s.executable.contains f.oid) "42501"
  return f.oid

def opclass (s : State) (t : Ty) (path : Option (List Name)) : Result Nat := do
  covered (s.closedOpclassTypes.contains t.oid) "complete btree operator classes and binary coercions"
  if let some p := path then
    let (spaces,n) ← lookupPath s p
    let some cls := spaces.findSome? fun ns => s.classes.find? fun c => c.schema == ns && c.name == n
      | throw (.sql "42704")
    need (cls.input == t.oid || s.binaryCoercions.contains (t.oid,cls.input)) "42804"
    return cls.oid
  covered (t.kind != "d") "underlying btree default of a domain subtype"
  let defaults := s.classes.filter (·.defaultClass)
  match defaults.filter (·.input == t.oid) with
  | [c] => return c.oid
  | _ :: _ => throw (.sql "42710")
  | [] =>
    let compatible := defaults.filter fun c => s.binaryCoercions.contains (t.oid,c.input)
    let preferred := compatible.filter fun c => s.catalog.types.any fun u =>
      u.oid == c.input && u.preferred && u.category == t.category
    match preferred,compatible with
    | [c],_ | [],[c] => return c.oid
    | _,_ => throw (.sql "42704")

structure RangeOptions where
  subtype : Option Ty := none
  opclass : Option (List Name) := none
  collation : Option (List Name) := none
  canonical : Option (List Name) := none
  difference : Option (List Name) := none
  multi : Option (Name × Name) := none
  deriving Inhabited

def typeArg (s : State) (o : DefinitionOption) : Result Ty := do
  if let some (.typed _) := o.value then throw (.outside "modified or column-anchored range subtype")
  BaseTypeContract.lookupType s.catalog (← BaseTypeContract.qnames o)

def options (s : State) (opts : List DefinitionOption) : Result RangeOptions := do
  let mut out : RangeOptions := {}
  let mut seen := #[]
  for o in opts do
    need (!seen.contains o.name) "42601"
    seen := seen.push o.name
    match o.name with
    | "subtype" => out := {out with subtype := some (← typeArg s o)}
    | "subtype_opclass" => out := {out with opclass := some (← BaseTypeContract.qnames o)}
    | "collation" => out := {out with collation := some (← BaseTypeContract.qnames o)}
    | "canonical" => out := {out with canonical := some (← BaseTypeContract.qnames o)}
    | "subtype_diff" => out := {out with difference := some (← BaseTypeContract.qnames o)}
    | "multirange_type_name" => out := {out with multi := some (← creation s (← BaseTypeContract.qnames o))}
    | _ => throw (.sql "42601")
  return out

def multiName (n : Name) : Result Name := do
  let pieces := n.splitOn "range"
  let name := match pieces with
    | first :: second :: rest => first ++ "multirange" ++ String.intercalate "range" (second :: rest)
    | _ => n ++ "_multirange"
  covered (BaseTypeContract.exact name) "untruncated multirange name"
  return name

def reserve (s : State) : Result (Nat × State) := do
  let oid :: rest := s.freshObjects | throw (.outside "fresh relation, routine or cast OID")
  return (oid,{s with freshObjects := rest})

def typeOid (s : State) : Result (Nat × State) := do
  let (oid,catalog) ← BaseTypeContract.allocate s.catalog
  return (oid,{s with catalog})

def insertType (s : State) (t : Ty) := {s with catalog := {s.catalog with
    types := (s.catalog.types.filter (fun (u : Ty) => u.oid != t.oid)) ++ [t]}}

def newArray (s : State) (t : Ty) : Result State := do
  let n ← BaseTypeContract.arrayName s.catalog t.schema t.name
  return insertType s (BaseTypeContract.companion t t.arrayOid n)

def register (s : State) (t : Ty) (args : List Nat) (src : String) (strict : Bool) (variadic := 0) : Result (Nat × State) := do
  covered (s.catalog.closedRoutines.contains t.name) "complete constructor name and input signatures"
  need (!s.catalog.routines.any (fun f => f.schema == t.schema && f.name == t.name && f.args == args)) "42723"
  let (oid,st) ← reserve s
  let f : Proc := ⟨oid,t.schema,t.name,args,t.oid,"f"⟩
  return (oid,{st with
    catalog := {st.catalog with routines := st.catalog.routines ++ [f]}
    constructors := st.constructors ++ [{oid,source := src,strict,variadic,parent := t.oid}]})

def rangeRow (s : State) (ns n : Name) (oid arr : Nat) (sub : Ty) (multi : Bool) : Ty :=
  {oid, schema := ns, name := n, owner := s.catalog.actor, kind := if multi then "m" else "r",
   category := "R", storage := "x", alignment := if sub.alignment == "d" then "d" else "i",
   input := if multi then 4231 else 3834, output := if multi then 4232 else 3835,
   receive := if multi then 4233 else 3836, send := if multi then 4234 else 3837,
   analyze := if multi then 4242 else 3916, arrayOid := arr}

def range (s : State) (path : List Name) (opts : List DefinitionOption) : Result State := do
  let (ns,n) ← creation s path
  let prior := BaseTypeContract.existing s.catalog ns n
  if let some t := prior then
    covered (!s.catalog.types.any (·.arrayOid == t.oid)) "preexisting implicit array relocation"
    need (!t.defined) "42710"
  let options ← options s opts
  let some sub := options.subtype | throw (.sql "42601")
  need (sub.kind != "p") "42804"
  need (s.typeUsage.contains sub.oid) "42501"
  let cls ← opclass s sub options.opclass
  need (sub.collation != 0 || options.collation.isNone) "42809"
  let coll := (← options.collation.mapM (collation s)).getD sub.collation
  let canon ← options.canonical.mapM fun name => do
    let some t := prior | throw (.sql "42P17")
    support s name [t.oid] t.oid
  let diff ← options.difference.mapM fun name => support s name [sub.oid,sub.oid] 701
  let (arr,s1) ← typeOid s
  let (multi,s2) ← typeOid s1
  let (ma,s3) ← typeOid s2
  let (oid,s4) ← if let some t := prior then do
    need (t.owner == s.catalog.actor) "42501"; pure (t.oid,s3)
    else typeOid s3
  let r := rangeRow s ns n oid arr sub false
  let s5 := insertType s4 r
  let (mns,mname) ← match options.multi with | some x => pure x | none => do pure (ns,← multiName n)
  covered (s.catalog.closedTypes.contains mname) "multirange type namespace"
  -- Names reserved within one command are invisible to its initial
  -- catalog lookup. A collision among the fresh pair and their implicit
  -- arrays reaches pg_type's unique index rather than the duplicate
  -- object check for a type that existed before this command.
  if prior.isNone && ns == mns && (BaseTypeContract.existing s.catalog ns mname).isNone then
    need (n != mname && "_" ++ n != mname && "_" ++ mname != n) "23505"
  if let some old := BaseTypeContract.existing s5.catalog mns mname then
    covered (options.multi.isNone || (old.defined && !s.catalog.types.any (·.arrayOid == old.oid))) "multirange shell or implicit array collision"
    throw (.sql "42710")
  let m := rangeRow s mns mname multi ma sub true
  let s6 ← newArray (insertType s5 m) r
  -- PostgreSQL chooses the multirange array name in the range namespace,
  -- then creates that type in the multirange namespace.
  let maName ← BaseTypeContract.arrayName s6.catalog ns mname
  covered ((BaseTypeContract.existing s6.catalog mns maName).isNone) "fresh multirange array in its target schema"
  let s7 := insertType s6 (BaseTypeContract.companion m ma maName)
  -- Its constructor functions also live in the namespace of the range.
  let mCtor := {m with schema := ns}
  let (_,s8) ← register s7 r [sub.oid,sub.oid] "range_constructor2" false
  let (_,s9) ← register s8 r [sub.oid,sub.oid,25] "range_constructor3" false
  let (_,s10) ← register s9 mCtor [] "multirange_constructor0" true
  let (castFn,s11) ← register s10 mCtor [oid] "multirange_constructor1" true
  let (_,s12) ← register s11 mCtor [arr] "multirange_constructor2" true oid
  let (castOid,after) ← reserve s12
  return {after with
    ranges := after.ranges ++ [⟨oid,sub.oid,multi,coll,cls,canon.getD 0,diff.getD 0⟩]
    casts := after.casts ++ [{oid := castOid,source := oid,target := multi,function := castFn}]}

def resolveAttribute (s : State) (a : CompositeAttributeDefinition) (parent : Option Nat := none) : Result Attribute := do
  let t ← match a.type with
    | .named t => pure t
    | .modified t args [] => do
      covered (!t.setOf && t.bounds.isEmpty && !t.arrayKeyword &&
        !(t.base.name matches .named none _)) "schema-resolved scalar attribute type"
      match TypeModifierContract.declaration none t args with
      | .ok base => pure {t with base}
      | .error (.sql code) => throw (.sql code)
      | .error .outside => throw (.outside "attribute type modifier input function")
    | _ => throw (.outside "column-anchored or qualified type modifier")
  -- ALTER TYPE resolves the declared type even for a SETOF spelling.
  -- Array bounds select the companion type, not a new type per dimension.
  let array := t.lookupType.name.isArray
  covered (parent.isSome || (!t.setOf && !array)) "ordinary scalar composite attribute"
  let some (ns,n) := ConversionContract.typeName t.base.name | throw (.outside "composite field type")
  let element ← BaseTypeContract.lookupType s.catalog (ns.toList ++ [n])
  let ty ← if array then do
      covered (["b","e"].contains element.kind && element.element == 0) "nonrecursive array element"
      let some row := s.catalog.types.find? (·.oid == element.arrayOid) |
        throw (.outside "registered companion array")
      covered (row.defined && row.kind == "b" && row.element == element.oid) "consistent companion array"
      pure row
    else pure element
  let modifier ← match t.base.name,t.base.modifiers with
    | .negativeScaleNumeric ..,_ | _,_ :: _ =>
      match WrittenDomainContract.readModifier t.base.name t.base.modifiers with
      | .ok v => pure v
      | .error _ => throw (.outside "attribute type modifier input")
    | _,[] => pure (-1)
  need (s.typeUsage.contains ty.oid) "42501"
  let c := (← a.collation.mapM (collation s)).getD ty.collation
  need (a.collation.isNone || ty.collation != 0) "42804"
  need (ty.kind != "p" && parent != some ty.oid) "42P16"
  if parent.isSome && !array then
    covered (["b","e"].contains ty.kind && ty.element == 0) "nonrecursive attribute type dependencies"
  return ⟨a.name,ty.oid,modifier,c⟩

def composite (s : State) (path : List Name) (fields : List CompositeAttributeDefinition) : Result State := do
  let (ns,n) ← creation s path
  covered (s.closedRelations.contains n && !s.existingRelations.contains (ns,n) &&
    (BaseTypeContract.existing s.catalog ns n).isNone) "fresh composite relation/type names"
  need (fields.length ≤ 1600) "54011"
  need (fields.map (·.name)).Nodup "42701"
  let attrs ← fields.mapM (fun a => resolveAttribute s a)
  let (rel,s1) ← reserve s
  let (arr,s2) ← typeOid s1
  let (oid,s3) ← typeOid s2
  let t : Ty := {
    oid, schema := ns, name := n, owner := s.catalog.actor, kind := "c", category := "C",
    alignment := "d", storage := "x", input := 2290, output := 2291, receive := 2402, send := 2403, arrayOid := arr}
  let next ← newArray (insertType s3 t) t
  return {next with composites := next.composites ++ [⟨rel,oid,attrs⟩], existingRelations := next.existingRelations ++ [(ns,n)]}

def active (slots : List (Option Attribute)) (name : Name) :=
  (slots.filterMap id).find? (·.name == name)

def editSlots (slots : List (Option Attribute)) (name : Name) (value : Option Attribute) :=
  slots.map fun slot => if slot.any (·.name == name) then value else slot

/-- ATController prepares every type change against the input tuple descriptor. It then runs
the DROP, ALTER TYPE, and ADD COLUMN passes, preserving source order inside each pass. -/
def alterLayout (s : State) (parent : Nat) (initial : List (Option Attribute))
    (cmds : List CompositeAttributeCommand) : Result (List (Option Attribute)) := do
  let mut changes := #[]
  for cmd in cmds do
    if let .change field := cmd.edit then
      let some old := active initial field.name | throw (.sql "42703")
      changes := changes.push (old, ← resolveAttribute s field (some parent))
  let mut slots := initial
  for cmd in cmds do
    if let .drop n guarded := cmd.edit then
      need (guarded || (active slots n).isSome) "42703"
      slots := editSlots slots n none
  for (old,field) in changes do
    let some current := active slots field.name | throw (.sql "42703")
    need (old.oid == current.oid && old.modifier == current.modifier) "0A000"
    slots := editSlots slots field.name (some field)
  for cmd in cmds do
    if let .add field := cmd.edit then
      let collision := slots.zipIdx.any fun (slot,i) => match slot with
        | some a => a.name == field.name
        | none => field.name == "........pg.dropped." ++ toString (i+1) ++ "........"
      need (!collision) "42701"
      need (slots.length < 1600) "54011"
      slots := slots ++ [some (← resolveAttribute s field (some parent))]
  return slots

def alterComposite (s : State) (path : List Name) (cmds : List CompositeAttributeCommand) : Result State := do
  let (spaces,n) ← lookupPath s path
  covered (s.closedRelations.contains n) "complete target relation namespaces"
  let some ns := spaces.find? (fun ns => s.existingRelations.contains (ns,n)) | throw (.sql "42P01")
  let some rs := s.alterRelations? | throw (.outside "relation owners, kinds, attribute slots and dependencies")
  let some r := rs.find? (fun r => r.schema == ns && r.name == n) | throw (.outside "target relation metadata")
  need (s.catalog.superuser || s.catalog.owned.contains r.owner || s.catalog.actor == r.owner) "42501"
  let some slots := r.layout | throw (.sql "42809")
  covered r.independent "no dependent stored values, typed tables, views or attribute dependencies"
  let some ty := BaseTypeContract.existing s.catalog ns n | throw (.outside "registered composite type")
  let after ← alterLayout s ty.oid slots cmds
  return {s with
    alterRelations? := some (rs.map fun row => if row.schema == ns && row.name == n then {row with layout := some after} else row)
    composites := s.composites.map fun c => if c.type == ty.oid then {c with attributes := after.filterMap id} else c}

inductive Transition (s : State) : StructuredTypeDDL → State → Prop where
  | range (defined : range s ns opts = .ok after) : Transition s (.range ns opts) after
  | composite (defined : composite s ns fields = .ok after) : Transition s (.composite ns fields) after

  | alterComposite (defined : alterComposite s ns cmds = .ok after) : Transition s (.alterComposite ns cmds) after

theorem alter_error_excludes_transition (failed : alterComposite s ns cmds = .error err) :
    ¬ Transition s (.alterComposite ns cmds) after := by
  intro step
  cases step with | alterComposite success => simp [failed] at success

/-- Range definitions require one subtype and distinct, recognized keys.
Composite alterations run all drops before changes and all additions last.
A later guarded drop may skip an already removed name. -/
def dropEdits (cmds : List CompositeAttributeCommand) : List (Name × Bool) :=
  cmds.filterMap fun c => match c.edit with
  | .drop n g => some (n,g)
  | _ => none

def compatibleDrops (first second : Name × Bool) : Prop :=
  first.1 ≠ second.1 ∨ second.2 = true

instance (a b) : Decidable (compatibleDrops a b) := by unfold compatibleDrops; infer_instance

def fieldAllowed (a : CompositeAttributeDefinition) : Bool :=
  match a.type with
  | .named t => t.base.name != .int || a.collation.isNone
  | _ => true

def compatibleEdit (drops : List Name) (c : CompositeAttributeCommand) : Bool :=
  match c.edit with
  | .drop .. => true
  | .change a => !drops.contains a.name && fieldAllowed a
  | .add a => fieldAllowed a

def rangeKeys : List Name :=
  ["subtype", "subtype_opclass", "collation", "canonical", "subtype_diff", "multirange_type_name"]

def WellShaped : StructuredTypeDDL → Prop
  | .range _ opts =>
    let keys := opts.map (·.name)
    "subtype" ∈ keys ∧ keys.Nodup ∧ keys.all rangeKeys.contains = true
  | .alterComposite _ cmds =>
    let drops := dropEdits cmds
    drops.Pairwise compatibleDrops ∧ cmds.all (compatibleEdit (drops.map Prod.fst)) = true
  | .composite .. => True

instance (cmd) : Decidable (WellShaped cmd) := by cases cmd <;> unfold WellShaped <;> infer_instance

structure Certificate (input : Option State) (cmd : StructuredTypeDDL) where
  before : State
  supplied : input = some before
  inputValid : legal before = true
  after : State
  shape : WellShaped cmd
  step : Transition before cmd after
  outputValid : legal after = true

end SQLean.StructuredTypeContract
