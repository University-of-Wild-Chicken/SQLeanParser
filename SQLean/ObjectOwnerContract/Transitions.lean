import SQLean.RenameContract.Checker
import SQLean.InitialCatalog.Objects
import SQLean.IndexContract.Lookup

/-! Object transitions with a declared application address. A compact
table inventory cannot establish object or recipient existence. Expose
the assumed catalog slice together with the transition on that slice. -/
namespace SQLean.ObjectOwnerContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 UTF8 database postgres, bootstrap superuser sqlean_test, pg_catalog before public. No temporary objects, active event triggers, hooks or concurrent DDL.",
  "The indicated object and member exist as shown. Input signatures, owners, array names and access methods are exact, with default ACLs, no shadowing, competing overloads or occupied destinations. The standalone composite has no typed dependents. The server uses transition_wrapper. Subscriptions are disconnected.",
  "A named recipient is provisioned as a nonsuperuser unless it names the actor. PUBLIC is not a recipient role. No extended statistics exist. Protection of pg_description follows the stock catalog.",
  "The before and after fields project the same object address. A null address denotes a missing statistics object or a protected catalog check. The projection omits dependency rows, support routines and physical OID allocation."]

private def actor : Name := "sqlean_test"
private def app (n : Name) := TableNamespace.idOK n && !n.startsWith "pg_"

private def roles (recipient : SchemaRole) : Option (List Role) := do
  let root : Role := ⟨actor,true,true,true,true,["public","pg_catalog"],["transition_wrapper"]⟩
  if let .named n := recipient then
    if n != actor then
      guard ((app n || n == "pg_signal_backend") && n != "none" && n != "public")
      return [root,⟨n,false,true,true,false,[],[]⟩]
  return [root]

/-- Application OIDs here are local witnesses, distinct within a catalog.
Only their identity across the transition is significant. -/
private def row (cat n : Name) (inSchema : Bool) : Object :=
  ⟨cat,16384,if inSchema then some "public" else none,n,actor,"",[],none,none,none,
    false,false,none,false,true⟩

private def state (rs : List Role) (rows : List Object) : State :=
  ⟨"postgres",actor,actor,rs,["pg_catalog","public"],["pg_catalog","public"],rows,none⟩

private def typeRow (pair : Name × Nat) : Object :=
  {row "pg_type" pair.1 true with
    oid := pair.2, schema := some "pg_catalog",
    kind := if pair.2 ≥ 2200 then "p" else "b"}

private def types : List Object :=
  [("int2",21),("int4",23),("text",25),("float8",701),("any",2276),("anyelement",2283)].map typeRow

private def inputs (rs : List Role) (args : List DataType) : Option (List Nat) := do
  guard (args.all (fun t => t.modifiers.isEmpty && !t.name.isArray))
  args.mapM (bindType (state rs types))

private def routine (rs : List Role) (k : LabelRoutineKind) (n : Name)
    (args : List DataType) (ordered := false) : Option State := do
  guard (app n && !InitialCatalog.routineNames.contains n)
  let ids ← inputs rs args
  let kind ← match k with
    | .aggregate => do
      guard (if ordered then ids == [701,2283] || ids == [2276] else ids == [23] || ids == [21])
      pure "a"
    | .function | .routine | .procedure => do
      guard (!ordered && ids.length ≤ 100 && ids.all (fun i => i < 2200))
      pure (if k == .procedure then "p" else "f")
  let o := {row "pg_proc" n true with kind, args := ids}
  return state rs (o :: types.filter (fun t => ids.contains t.oid))

private def domain (n : Name) (composite := false) : Option (List Object) := do
  let a := "_" ++ n
  guard (app n && TableNamespace.idOK a && !n.startsWith "_" &&
    !InitialCatalog.catalogNames.contains n && !InitialCatalog.catalogNames.contains a &&
    (!composite || !InitialCatalog.relationNames.contains n))
  return [{row "pg_type" n true with kind := if composite then "c" else "d", arrayOid := some 16385},
          {row "pg_type" a true with kind := "b", oid := 16385, implicitArray := true}]

private def named (rs : List Role) (k : LabelNamedKind) (n : Name) : Option State := do
  guard (app n && InitialCatalog.Objects.freshName k n)
  let cat := SecurityLabelContract.catalogOf k
  if k == .statistics then
    return {state rs [] with closedNames? := some [(cat,n)]}
  let inSchema := [.tsTemplate,.tsParser,.tsDictionary,.tsConfig,.conversion,.collation].contains k
  guard (inSchema || [.schema,.eventTrigger,.fdw,.server,.publication,.subscription,.language].contains k)
  let wrapper := if k == .server then some "transition_wrapper" else none
  return state rs [{row cat n inSchema with wrapper}]

private def target (rs : List Role) : OwnerTarget → Option State
  | .named k [n] => named rs k n
  | .operatorGroup cls r m => do
    guard (r.schema.isNone && app r.name && m == "hash" &&
      !InitialCatalog.Operators.present cls m r)
    let cat := if cls then "pg_opclass" else "pg_opfamily"
    return state rs [{row cat r.name true with method := some m}]
  | .routine k ident => do
    guard (ident.schema.isNone && k != .aggregate)
    routine rs k ident.name (ident.arguments.getD [])
  | .aggregate a => do
    guard (a.ref.schema.isNone && a.ordered.isNone)
    routine rs .aggregate a.ref.name a.direct
  | .operator op => do
    let some a := op.left | none
    let some b := op.right | none
    let ids ← inputs rs [a,b]
    let n := op.ref.name
    guard (op.ref.schema.isNone && ids == [23,23] && TableNamespace.idOK n &&
      n.toList.all (fun c => "@+-#%&|^~".toList.contains c) &&
      n.toList.contains '@' && !n.contains "--" && !InitialCatalog.Operators.integerOperators.contains n)
    return state rs ({row "pg_operator" n true with args := ids} :: types.filter (·.oid == 23))
  | .largeObject id => do
    guard (id > 0 && id < 4294967296)
    return state rs [{row "pg_largeobject" (toString id) false with oid := id}]
  | _ => none

def ownerState (cmd : AlterOwner) : Option State := do
  target (← roles cmd.recipient) cmd.target

private def procTarget (rs : List Role) (k : LabelRoutineKind) (n : Name)
    (args ordered : Option (List RenameArgument)) : Option State := do
  let ds := args.getD []
  let os := ordered.getD []
  let normal := fun (a : RenameArgument) => a.mode == .unspecified || a.mode == .input
  if ordered.isSome then
    guard (k == .aggregate && ds.length == 1 && os.length == 1)
    if (ds ++ os).all (·.mode == .variadic) then
      let ts := ds.map (·.type)
      guard ((← inputs rs ts) == [2276] && (ds.map (·.type)) == (os.map (·.type)))
      return ← routine rs k n ts true
    guard ((← inputs rs ((ds ++ os).map (·.type))) == [701,2283])
  guard ((ds ++ os).all normal)
  routine rs k n ((ds ++ os).map (·.type)) ordered.isSome

private def member (rs : List Role) (dom : Bool) (n old fresh : Name) : Option RenameContract.State := do
  guard (TableNamespace.idOK old && TableNamespace.idOK fresh)
  let rows ← domain n (!dom)
  if dom then
    let m : RenameContract.Member := ⟨"pg_constraint",16386,0,"pg_type",16384,old,0,false,none⟩
    return ⟨state rs rows,[],[m],[]⟩
  let backing := {row "pg_class" n true with kind := "c"}
  let rel : RenameContract.Relation := ⟨16384,some 16384,false,[],false,false⟩
  let m : RenameContract.Member := ⟨"pg_class",16384,1,"pg_class",16384,old,0,false,none⟩
  return ⟨state rs (rows ++ [backing]),[rel],[m],[]⟩

def renameState (cmd : RenameCommand) : Option RenameContract.State := do
  let .rename t fresh := cmd | none
  let rs ← roles .currentUser
  guard (app fresh)
  if let .typeMember dom [n] old _ := t then return ← member rs dom n old fresh
  let s ← match t with
    | .routine k [n] args ordered => procTarget rs k n args ordered
    | .catalog (.typeName _ [n]) => do
      guard (TableNamespace.idOK ("_" ++ fresh) && fresh != "_" ++ n)
      pure (state rs (← domain n))
    | .catalog a@(.named k _) => do
      guard (k != .schema || InitialCatalog.Objects.freshName k fresh)
      target rs a
    | .catalog a@(.operatorGroup ..) => target rs a
    | _ => none
  return ⟨s,[],[],[]⟩

/-- A stable physical address distinguishes a rename from deletion and
creation of another object with the requested name. -/
def addresses (out : RenameContract.Output) :=
  (out.objects.map (fun o => (o.catalog,o.oid)),
   out.members.map (fun m => (m.catalog,m.oid,m.subId,m.parentCatalog,m.parent)))

structure Change where
  before : RenameContract.Output
  after : RenameContract.Output
  error : Option String
  stable : addresses before = addresses after
  atomic : error.isSome = true → after = before

private def success (before after : RenameContract.Output) : Option Change :=
  if h : addresses before = addresses after then some ⟨before,after,none,h,by simp⟩ else none

private def refusal (before : RenameContract.Output) (code : String) : Change :=
  ⟨before,before,some code,rfl,fun _ => rfl⟩

private def projectOwner (xs : List Object) : RenameContract.Output := ⟨xs,[]⟩

def errorCode : Error → Option String
  | .sql s => some s | .privilege => some "42501" | .role => some "42704" | _ => none

inductive Transfer (cmd : AlterOwner) (edit : Change) : Prop where
  | installed {s : State} (built : ownerState cmd = some s)
      (cert : Certificate (some s) cmd)
      (projected : success (projectOwner s.objects) (projectOwner cert.after) = some edit)
  | denied {s : State} {e : Error} {code : String} (built : ownerState cmd = some s)
      (input : legal s = true) (step : applyOwner s cmd = .error e)
      (known : errorCode e = some code)
      (projected : refusal (projectOwner s.objects) code = edit)

inductive Relabel (cmd : RenameCommand) (edit : Change) : Prop where
  | installed {s : RenameContract.State} (built : renameState cmd = some s)
      (cert : RenameContract.Certificate (some s) cmd)
      (projected : success (RenameContract.project s) cert.after = some edit)
  | denied {s : RenameContract.State} {code : String} (built : renameState cmd = some s)
      (input : RenameContract.legal s = true)
      (step : RenameContract.transition s cmd = .error (.sql code))
      (projected : refusal (RenameContract.project s) code = edit)
  | protectedCatalog (disjoint : renameState cmd = none)
      (stock : InitialCatalog.Objects.evaluate (.objectRename cmd) = some (.error "42501"))
      (projected : refusal ⟨[],[]⟩ "42501" = edit)

structure Report (source : String) (judgment : Change → Prop) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  edit : Change
  checked : judgment edit

/-- Failure excludes a certificate on exactly the indicated slice. A
different role inventory or different statistics can change the outcome. -/
theorem noTransfer {cmd : AlterOwner} {edit : Change} (r : Transfer cmd edit)
    (bad : edit.error.isSome = true) {s : State} (built : ownerState cmd = some s) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  cases r with
  | installed found cert projected =>
    unfold success at projected
    split at projected
    · subst_vars
      rw [← Option.some.inj projected] at bad
      contradiction
    · contradiction
  | denied found _ step _ _ =>
    rw [← Option.some.inj (found.symm.trans built)]
    exact noCertificate step

theorem noRename {cmd : RenameCommand} {edit : Change} (r : Relabel cmd edit)
    (bad : edit.error.isSome = true) {s : RenameContract.State} (built : renameState cmd = some s) :
    ¬ Nonempty (RenameContract.Certificate (some s) cmd) := by
  cases r with
  | installed found cert projected =>
    unfold success at projected
    split at projected
    · rw [← Option.some.inj projected] at bad
      contradiction
    · contradiction
  | denied found _ step _ =>
    rw [← Option.some.inj (found.symm.trans built)]
    exact RenameContract.noCertificate step
  | protectedCatalog disjoint _ _ => rw [disjoint] at built; contradiction

def owner? (source : String) (cmd : AlterOwner) : Option (Report source (Transfer cmd)) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match built : ownerState cmd with
      | some s =>
        guard (validKeys s.objects)
        if wf : legal s then
          match step : applyOwner s cmd with
          | .ok (address,after) =>
            if out : legal {s with objects := after} then
              let cert : Certificate (some s) cmd := ⟨s,address,after,rfl,wf,step,out⟩
              match h : success (projectOwner s.objects) (projectOwner cert.after) with
              | some edit => return ⟨compact,empty,edit,.installed built cert h⟩
              | none => none
            else none
          | .error e =>
            match known : errorCode e with
            | some _code => return ⟨compact,empty,_,.denied built wf step known rfl⟩
            | none => none
        else none
      | none => none
    | _ => none
  else none

def rename? (source : String) (cmd : RenameCommand) : Option (Report source (Relabel cmd)) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      if cmd matches .rename (.attached _ false ["pg_description"] _) _ then
        match disjoint : renameState cmd, stock : InitialCatalog.Objects.evaluate (.objectRename cmd) with
        | none,some (.error "42501") => return ⟨compact,empty,_,.protectedCatalog disjoint stock rfl⟩
        | _,_ => none
      match built : renameState cmd with
      | some s =>
        guard (validKeys s.owners.objects)
        if wf : RenameContract.legal s then
          match step : RenameContract.transition s cmd with
          | .ok after =>
            guard (validKeys after.objects)
            if clear : RenameContract.collision cmd = false then
              let cert : RenameContract.Certificate (some s) cmd :=
                ⟨s,after,rfl,wf,step,RenameContract.slots_of_no_collision clear⟩
              match h : success (RenameContract.project s) cert.after with
              | some edit => return ⟨compact,empty,edit,.installed built cert h⟩
              | none => none
            else none
          | .error (.sql _code) => return ⟨compact,empty,_,.denied built wf step rfl⟩
          | .error .outside => none
        else none
      | none => none
    | _ => none
  else none

def Report.issue (r : Report source judgment) : Option SelectContract.Diagnostic :=
  r.edit.error.map (fun code => ⟨"postgresql." ++ code,"The indicated object or recipient fails a catalog check."⟩)

private def image (out : RenameContract.Output) : Json := Id.run do
  let some o := out.objects.head? | return .null
  let ar := out.objects.find? (fun a => a.catalog == "pg_type" && o.arrayOid == some a.oid)
  let owner := if ["pg_ts_parser","pg_ts_template"].contains o.catalog then none else some o.owner
  return Json.mkObj [("catalog",toJson o.catalog),("schema",toJson o.schema),("name",toJson o.name),
    ("kind",toJson o.kind),("args",toJson o.args),("method",toJson o.method),("owner",toJson owner),
    ("wrapper",toJson o.wrapper),("arrayName",toJson (ar.map (·.name))),
    ("memberName",toJson (out.members.head?.map (·.name)))]

def Report.json (r : Report source judgment) : Json :=
  Json.mkObj [("kind",toJson "stable-object-address"),("before",image r.edit.before),
    ("after",image r.edit.after),("sqlstate",toJson r.edit.error)]

end SQLean.ObjectOwnerContract.Transitions
