import SQLean.CatalogObjectContract.Checker
import SQLean.InitialCatalog.Objects
import SQLean.IndexContract.Lookup
import SQLean.SecurityLabelContract.Checker

/-! Independent, conditional DDL checks. The table component never
supplies object names, extension membership or label providers. The
projected catalog, including any existing description, is part of the
result. OIDs for application objects are local address witnesses. -/
namespace SQLean.CatalogObjectContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 UTF8 database postgres as bootstrap superuser sqlean_test. Search path pg_catalog, public. The indicated application objects and signatures exist without shadowing. Application OIDs represent identities within this statement.",
  "The target has the displayed prior description, or the named extension is installed with the displayed initial membership. No other relevant extension dependencies, grants, initial privileges, event triggers or concurrent DDL. Statistics are absent and subscriptions are disconnected.",
  "Domain constraints are local. The transform uses a public hstore type and a plperl language identity. Operator classes and families use btree. The result covers the addressed object and its own ACL, excluding implicit companion objects."]

def labelConditions := [
  "PostgreSQL 16.15 as bootstrap superuser in postgres with pg_catalog before public. Only the stock test provider dummy is loaded. The displayed targets exist, have no earlier labels and have no competing overloads or concurrent changes.",
  "A label under this provider states only the test policy result. Other providers can reject or store different labels."]

private def actor := "sqlean_test"
private def path := ["pg_catalog","public"]
private def app (n : Name) := TableNamespace.idOK n && !n.startsWith "pg_" &&
  n != "information_schema" && n != actor && n != "public"

private def row (catalog name : Name) (localSchema : Bool) : Object :=
  ⟨catalog,16384,if localSchema then some "public" else none,name,actor,"",[],none,none,
    none,false,false,none,false,true⟩

private def owner (objects : List Object) : ObjectOwnerContract.State :=
  ⟨"postgres",actor,actor,[⟨actor,true,true,true,true,path,["transition_wrapper"]⟩],path,path,objects,none⟩

private def types : List Object :=
  [("int4",23),("text",25),("int8",20),("bpchar",1042),("any",2276),
   ("anyelement",2283),("anyarray",2277)].map fun (name,oid) =>
    {row "pg_type" name true with schema := some "pg_catalog",oid,kind := if oid ≥ 2200 then "p" else "b"}

private def args (ts : List DataType) : Option (List Nat) := do
  guard (ts.length ≤ 100 && ts.all (fun t => t.modifiers.isEmpty && !t.name.isArray))
  ts.mapM (ObjectOwnerContract.bindType (owner types))

private def localType (d : Bool) (t : DataType) : Option Object := do
  let .named ns name := t.name | none
  guard (t.modifiers.isEmpty && ns.all (· == "public") && app name &&
    !InitialCatalog.catalogNames.contains name && !name.startsWith "_" && TableNamespace.idOK ("_" ++ name))
  return {row "pg_type" name true with kind := if d then "d" else "e"}

private def declaredType (d : Bool) : RoutineTargetType → Option Object
  | .named ref => do
    guard (!ref.setOf && ref.base.modifierValues.isEmpty)
    localType d ref.lookupType
  | _ => none

private def routine (kind : LabelRoutineKind) (n : Name) (ts : List DataType) : Option (List Object) := do
  guard (app n && !InitialCatalog.routineNames.contains n)
  let ids ← args ts
  guard ((kind == .function && (ids.all (· < 2200) || ids == [2283,2277])) ||
    (kind == .aggregate && [[],[23],[2276],[2277]].contains ids))
  let r := {row "pg_proc" n true with args := ids,kind := if kind == .aggregate then "a" else "f"}
  return r :: types.filter fun t => ids.contains t.oid

private def named (k : LabelNamedKind) (ids : List Name) : Option Object := do
  let localSchema := [.collation,.conversion,.tsConfig].contains k
  let some n := ids.getLast? | none
  guard ((ids == [n] || (localSchema && ids == ["public",n])) && app n &&
    InitialCatalog.Objects.freshName k n)
  guard (localSchema || [.accessMethod,.eventTrigger,.fdw,.publication,.subscription,.server].contains k)
  return {row (SecurityLabelContract.catalogOf k) n localSchema with
    wrapper := if k == .server then some "transition_wrapper" else none}

private def seed (objects : List Object) (members : List RenameContract.Member := []) : State :=
  ⟨⟨owner objects,[],members,[]⟩,(objects.map fun o => (o.catalog,o.name)).eraseDups,[],[],false,[],[],none,none⟩

private def witness : ObjectReference → Option State
  | .named .statistics [name] => do
    guard (app name)
    return {seed [] with closedNames := [("pg_statistic_ext",name)]}
  | .named k ids => do return seed [← named k ids]
  | .routine kind [n] (some ds) none => do
    guard (ds.all (fun a => [.input,.unspecified,.variadic].contains a.mode))
    let rows ← routine kind n (ds.map (·.type))
    let some proc := rows.head? | none
    guard (ds.zip proc.args |>.all (fun (a,i) => (a.mode == .variadic) == (i == 2277)))
    return seed rows
  | .typeName dom t => do return seed [← declaredType dom t]
  | .largeObject v => do
    let .ok id := largeObjectOid v | none
    guard (id > 0)
    return seed [{row "pg_largeobject" (toString id) false with oid := id}]
  | .constraint true [parent] name => do
    guard (TableNamespace.idOK name)
    let ty ← localType true ⟨.named none parent,[]⟩
    return seed [ty] [⟨"pg_constraint",16385,0,"pg_type",ty.oid,name,0,false,none⟩]
  | .operator id => do
    let name := id.ref.name
    guard (id.ref.schema.all (· == "public") && TableNamespace.idOK name &&
      !InitialCatalog.Operators.integerOperators.contains name)
    let some r := id.right | none
    let ids ← args (id.left.toList ++ [r])
    guard (ids == [23,23] || ids == [23,20] || ids == [23])
    let op := {row "pg_operator" name true with args := if id.left.isNone then [0,23] else ids}
    return seed (op :: types.filter fun t => ids.contains t.oid)
  | .operatorGroup cls r "btree" => do
    guard (r.schema.all (· == "public") && app r.name && !InitialCatalog.Operators.present cls "btree" r)
    let cat := if cls then "pg_opclass" else "pg_opfamily"
    return seed [{row cat r.name true with method := some "btree"}]
  | .cast (.named a) b => do
    guard (a.lookupType == ⟨.text,[]⟩ && !a.setOf)
    let ty ← declaredType false b
    let st := seed (ty :: types.filter (·.oid == 25))
    return {st with casts := [⟨16385,25,ty.oid⟩]}
  | .transform (.named t) "plperl" => do
    guard (t.lookupType == ⟨.named none "hstore",[]⟩ && !t.setOf)
    let st := seed [{row "pg_type" "hstore" true with kind := "b"}, row "pg_language" "plperl" false]
    return {st with transforms := [⟨16385,16384,16384⟩]}
  | _ => none

/-- Membership is resolved against the target's physical identity before
installing an initial membership edge. A comment starts with a value so
that deleting a description is distinguishable from a no-op. -/
def inventory (cmd : CatalogObjectCommand) : Option State := do
  let s ← witness (target cmd)
  match cmd with
  | .comment t _ =>
    match resolve s t with
    | .ok b => return {s with descriptions := [⟨b.address,"prior"⟩]}
    | .error (.sql _) => return s
    | _ => none
  | .extensionMember n add t =>
    guard (app n && n != "plpgsql")
    let .ok b := resolve s t | none
    let ext := row "pg_extension" n false
    let members : List Membership := [⟨b.address,if add then none else some ext.oid,[],[]⟩]
    return {s with inventory := {s.inventory with owners := owner (ext :: s.inventory.owners.objects)}
                   closedNames := (ext.catalog,n) :: s.closedNames, membership := members}

structure Report where
  issue : Option String
  json : Json
  unchanged : Bool

private def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return IndexContract.Lookup.compact source && obj.get? "tables" == some (.arr #[])

private def report (s : State) (addr : Option Address) (after : Output) (issue : Option String) : Report :=
  ⟨issue,Json.mkObj [("sqlstate",toJson issue),("address",toJson addr),("inventory",toJson s.inventory),
    ("casts",toJson s.casts),("transforms",toJson s.transforms),
    ("before",toJson (project s)),("after",toJson after)],project s == after⟩

theorem determined {s cmd addr out addr' out'}
    (h : Transition s cmd addr out) (h' : Transition s cmd addr' out') :
    addr = addr' ∧ out = out' := by
  have eq := h.evaluates.symm.trans h'.evaluates
  simpa using eq

def check? (source : String) (cmd : CatalogObjectCommand) : Option Report := do
  guard (compact source)
  if let .comment (.operator id) _ := cmd then
    if id.right.isNone then
      guard (id.left.isSome && id.ref.schema.isNone && (args id.left.toList).isSome)
      return report (seed []) none ⟨[],[]⟩ (some "42601")
  let s ← inventory cmd
  match check (some s) cmd with
  | .ok cert => return report s (some cert.address) cert.after none
  | .error (.invalid d) =>
    guard (d.code.startsWith "postgresql.")
    return report s none (project s) (some (d.code.dropPrefix "postgresql.").toString)
  | _ => none

private def labelRows : LabelTarget → Option (List Object)
  | .typeName true t => do return [← localType true t]
  | .routine .function id => do
    guard (id.schema.isNone)
    let some ts := id.arguments | none
    let rows ← routine .function id.name ts
    guard (rows.head!.args.all (· < 2200))
    return rows
  | .named k [n] => do
    guard (app n && [.role,.schema,.publication,.subscription].contains k)
    return [row (SecurityLabelContract.catalogOf k) n false]
  | _ => none

def label? (source : String) (cmd : SecurityLabel) : Option Report := do
  guard (compact source)
  let rows ← labelRows cmd.target
  let objects : List SecurityLabelContract.Object := rows.map fun o =>
    ⟨o.catalog,o.oid,o.schema,o.name,o.kind,true,o.args,none,[]⟩
  let s : SecurityLabelContract.State := ⟨"postgres",true,path,path,["dummy"],true,objects,[]⟩
  let (issue,addr,after) ← match SecurityLabelContract.check (some s) cmd 1024 with
    | .ok c => some (none,some c.address,c.after)
    | .error (.invalid d) => do
      guard (d.code.startsWith "postgresql.")
      pure (some (d.code.dropPrefix "postgresql.").toString,none,s.labels)
    | _ => none
  return ⟨issue,Json.mkObj [("sqlstate",toJson issue),("address",toJson addr),
    ("inventory",toJson s),("before",toJson s.labels),("after",toJson after)],s.labels == after⟩

end SQLean.CatalogObjectContract.Transitions
