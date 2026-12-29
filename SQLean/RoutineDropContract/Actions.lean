import SQLean.RoutineDropContract.Checker
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types
import SQLean.IndexContract.Lookup

/-! A conditional DROP needs a real overload, ownership and dependency
projection. Omitted arguments require a unique visible routine of the right
kind. Explicit inputs use pg_proc.proargtypes, filtering OUT but retaining
INOUT. The same lookup and dependency traversal check supplied graphs. -/
namespace SQLean.RoutineDropContract.Actions
open Advanced
open ObjectOwnerContract (Object)
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with the bootstrap actor sqlean_test, stock pg_catalog then public. The only visible overload of each target name has the indicated kind and input signature. An omitted signature is witnessed by a nullary overload.",
  "The actor owns these ordinary unpinned routines, with no extensions, internal ownership, dependents or other deletion edges. Include normal dependencies on public and any displayed application domains over int4. Application OIDs are private to the projection.",
  "The result removes the named routines together. Other objects, hooks, execution locks and concurrent DDL are outside this projection."]

abbrev actor := "sqlean_test"

private def object (catalog : String) (oid : Nat) (schema : Option Name)
    (name kind : Name) : Object :=
  ⟨catalog,oid,schema,name,actor,kind,[],none,none,none,false,false,none,false,false⟩

def stock : List (Name × Nat) :=
  [("int4",23),("text",25),("int8",20),("float8",701),("_int4",1007),
   ("anyarray",2277),("internal",2281),("anyelement",2283),("anyrange",3831),
   ("anycompatiblemultirange",4538),("anycompatible",5077),("anycompatiblearray",5078),
   ("anycompatiblerange",5080)]

private def identifier (n : Name) :=
  !n.isEmpty && n.utf8ByteSize ≤ 63 && !n.toList.contains '\u0000'

private def key? (a : RoutineTargetArg) : Option Name := do
  let .named t := a.type | none
  guard (!t.setOf && t.base.modifiers.isEmpty)
  let d := t.lookupType.name
  let (ns,n) ← ConversionContract.typeName d.scalarBase
  guard (ns.all (· == "pg_catalog") && identifier n)
  if d.isArray then
    guard (n == "int4")
    return "_int4"
  if (stock.lookup n).isSome then return n
  guard (ns.isNone && !InitialCatalog.catalogNames.contains n && !n.startsWith "_")
  return n

structure Identity where
  name : Name
  input : List Name
  omitted : Bool

private def identity? (t : RoutineTarget) : Option Identity := do
  let [n] := t.path | none
  guard (t.indirection.isEmpty && identifier n && !InitialCatalog.routineNames.contains n)
  let args := (t.arguments.getD []).filter (·.mode != .output)
  guard (args.length ≤ 100)
  let inputs ← args.mapM key?
  guard (!inputs.contains "internal" || inputs == ["internal"])
  return ⟨n,inputs,t.arguments.isNone⟩

def identities? (cmd : RoutineRemoval) : Option (List Identity) := do
  let requests ← (cmd.first :: cmd.rest).mapM identity?
  guard ((requests.map (·.name)).Nodup && requests.length ≤ 128)
  return requests

def domains (ts : List Identity) :=
  ((ts.flatMap (·.input)).filter fun n => (stock.lookup n).isNone).eraseDups

def kind (cmd : RoutineRemoval) := if cmd.kind == .procedure then "p" else "f"

private def stockObject (n : Name) (oid : Nat) : Object :=
  let o := object "pg_type" oid (some "pg_catalog") n (if oid ≥ 2200 then "p" else "b")
  {o with arrayOid := if oid == 23 then some 1007 else none, implicitArray := oid == 1007}

/-- Only projected pg_proc addresses are closed for dependency traversal.
System type names and the namespace are closed for lookup. The application
domains and procedures get separate symbolic identifiers. -/
def seed (cmd : RoutineRemoval) (ts : List Identity) : State :=
  let ns := {(object "pg_namespace" 2200 none "public" "") with owner := "pg_database_owner"}
  let pg := object "pg_namespace" 11 none "pg_catalog" ""
  let types := (domains ts).zipIdx.map fun (n,i) => object "pg_type" (16384+i) (some "public") n "d"
  let typeId := fun n => (stock.lookup n).getD (((types.find? (·.name == n)).map (·.oid)).getD 0)
  let routines := ts.zipIdx.map fun (r,i) =>
    {(object "pg_proc" (32768+i) (some "public") r.name (kind cmd)) with args := r.input.map typeId}
  let objects := [ns,pg] ++ stock.map (fun (n,i) => stockObject n i) ++ types ++ routines
  let roles := [ObjectOwnerContract.Role.mk actor true true true true ["public"] [],
    ObjectOwnerContract.Role.mk "pg_database_owner" false false false false [] []]
  let path := ["pg_catalog","public"]
  let owners : ObjectOwnerContract.State := ⟨"postgres",actor,actor,roles,path,path,objects,
    some (objects.map fun o => (o.catalog,o.name))⟩
  let names : RenameContract.State := ⟨owners,[],[],routines.map fun o => ⟨o.oid,o.args⟩⟩
  let deps := routines.flatMap fun r =>
    (ns :: types.filter (fun t => r.args.contains t.oid)).map fun o =>
      Dependency.mk (objAddr r) (objAddr o) "n"
  ⟨names,[],none,[],deps,routines.map objAddr,[]⟩

structure Checked (source : String) (cmd : RoutineRemoval) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  targets : List Identity
  syntaxOK : identities? cmd = some targets
  transitionProof : Certificate (seed cmd targets) cmd
  exactTargets : transitionProof.output.targets =
    (seed cmd targets).closed.map (fun a => some a.oid)
  exactRemoval : transitionProof.output.removed = (seed cmd targets).closed
  deletion : deleteAddresses (seed cmd targets) (seed cmd targets).closed cmd.cascade =
    .ok (transitionProof.output.after,transitionProof.output.removed)

theorem Checked.survives (c : Checked source cmd) (o : Object) :
    o ∈ c.transitionProof.output.after.names.owners.objects ↔
    o ∈ (seed cmd c.targets).names.owners.objects ∧
      ¬ Covered (seed cmd c.targets).closed (objAddr o) := by
  have surv := (removal_survivors c.deletion).object_iff (o := o)
  rw [c.exactRemoval] at surv
  exact surv

theorem Checked.unique (c : Checked source cmd)
    (other : Certificate (seed cmd c.targets) cmd) :
    other.output = c.transitionProof.output :=
  Except.ok.inj (other.step.symm.trans c.transitionProof.step)

private def addressesOf (ids : List (Option Nat)) :=
  ids.filterMap fun x => x.map fun oid => SecurityLabelContract.Address.mk "pg_proc" oid 0

private theorem execute {s : State} {cmd : RoutineRemoval}
    (found : lookupTargets (nameSlice s cmd) cmd = .ok ids)
    (hit : ids.reduceOption.isEmpty = false) (roots : addressesOf ids = s.closed)
    (done : deleteAddresses s s.closed cmd.cascade = .ok (after,deleted)) :
    transition s cmd = .ok ⟨after,ids,deleted⟩ := by
  unfold addressesOf at roots
  simp [transition,found,hit,roots,done,bind,Except.bind,pure,Except.pure]

def check? (source : String) (cmd : RoutineRemoval) : Option (Checked source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match h : identities? cmd with
      | none => none
      | some ts =>
        let s := seed cmd ts
        if wf : legal s = true then
          match found : lookupTargets (nameSlice s cmd) cmd with
          | .ok ids =>
            if hit : ids.reduceOption.isEmpty = false then
              if roots : addressesOf ids = s.closed then
                if selected : ids = s.closed.map (fun a => some a.oid) then
                  match done : deleteAddresses s s.closed cmd.cascade with
                  | .ok (after,deleted) =>
                    if ok : legal after = true then
                      if removed : deleted = s.closed then
                        let c : Certificate s cmd :=
                          ⟨_,wf,execute found hit roots done,ok⟩
                        return ⟨compact,empty,ts,h,c,selected,removed,done⟩
                      else none
                    else none
                  | _ => none
                else none
              else none
            else none
          | _ => none
        else none
    | _ => none
  else none

def Checked.json (c : Checked source cmd) : Json :=
  let rows := c.targets.map fun t => Json.mkObj [
    ("name",t.name),("kind",kind cmd),("inputTypes",toJson t.input),("signatureOmitted",toJson t.omitted)]
  Json.mkObj [("schema","public"),("domainsOverInt4",toJson (domains c.targets)),
    ("remove",Json.arr rows.toArray),("routineDropState",toJson (seed cmd c.targets))]

end SQLean.RoutineDropContract.Actions
