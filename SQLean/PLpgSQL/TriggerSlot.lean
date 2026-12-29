import SQLean.PLpgSQL.TriggerCommand

/-! BEFORE INSERT OR UPDATE on a slot table. The unused %TYPE local
still has to resolve. Evaluate the checked control flow from the
projected rows, preserving NULL handling and bpchar comparison. -/
namespace SQLean.PLpgSQL.TriggerSlot
open Advanced SelectContract TriggerCommand
open Lean (Json toJson FromJson ToJson)

structure Plan where
  table : Name
  hubs : Name
  target : Name
  anchor : Name
  record : Name

def ref (name : Name) := Advanced.Expr.column none name none
def field (name col : Name) := Advanced.Expr.column (some name) col none
def text (s : String) := Advanced.Expr.literal (.text s)
def num (n : Nat) := Advanced.Expr.literal (.int n)

def lookup (p : Plan) (old : Bool) : Advanced.Query :=
  let item : Advanced.SelectItem := if old then .expression (.binary .gt .countAll (num 0)) else .all
  {body := .select {
    items := [item],source := some (.table p.hubs),
    whereClause := some (.binary .eq (ref "name") (field (if old then "old" else "new") "hubname"))}}

def manual := PLProgram.raiseMessage .exception "no manual manipulation of HSlot" [] .done

def Plan.body (p : Plan) : PLProgram :=
  let x := ref p.target
  let hub := field "new" "hubname"
  let n := field "new" "slotno"
  let over := Advanced.Expr.binary .gt (.call ["length"] [x]) (num 20)
  let long := PLProgram.raiseMessage .exception "HSlot slotname \"%\" too long (20 char max)" [x] .done
  let tail := PLProgram.branch over long .done (.assignField "new" "slotname" x (.returnValue (ref "new") .done))
  let compose := PLProgram.assign p.target (.concat (text "HS.") (.call ["pg_catalog","btrim"] [hub]))
    (.assign p.target (.concat x (text "."))
      (.assign p.target (.concat x (.cast n ⟨.text,[]⟩)) tail))
  let moved := Advanced.Expr.binary .and (.binary .eq (ref "tg_op") (text "UPDATE"))
    (.binary .ne hub (field "old" "hubname"))
  let old := PLProgram.branch moved (.branchQuery (lookup p true) manual .done .done) .done compose
  let outside := Advanced.Expr.binary .or (.binary .lt n (num 1)) (.binary .gt n (field p.record "nslots"))
  let checks := PLProgram.branch (.unary .not (ref "found")) manual .done (.branch outside manual .done old)
  .declared [.scalar {name := p.target,type := ⟨.text,[]⟩},
    .typeRef p.anchor [p.table,"slotname"] false false none,.recordVar p.record]
    (.intoRows (lookup p false) false [p.record] checks) .done

def project? (r : Routine) : Option Plan := do
  guard (header r)
  let .plpgsql (.declared [.scalar d,.typeRef anchor [table,_] ..,.recordVar recName]
      (.intoRows q ..) .done) := r.body | none
  let .select sel := q.body | none
  let some (.table hubs ..) := sel.source | none
  let names := [table,hubs,d.name,anchor,recName]
  guard (names.Nodup && names.all fun n => TemporaryPlan.nameOK n && !n.startsWith "tg_" &&
    !["name","new","old","slotname","hubname","slotno","nslots",r.name].contains n)
  return ⟨table,hubs,d.name,anchor,recName⟩

structure Open (r : Routine) where
  plan : Plan
  shape : project? r = some plan
  exactBody : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some p =>
    if exact : (r.body == .plpgsql p.body) = true then return ⟨p,h,exact⟩
    none

def column (n : Name) (t : DataType) : Column := {name := n,type := t,nullable := some true}

def tables (p : Plan) : Catalog :=
  [{name := p.table, schema := some "public",columns := [
    column "slotname" ⟨.char,[20]⟩,column "hubname" ⟨.char,[14]⟩,column "slotno" ⟨.int,[]⟩,
    column "slotlink" ⟨.char,[20]⟩]},
   {name := p.hubs,schema := some "public",columns := [
    column "name" ⟨.char,[14]⟩,column "comment" ⟨.text,[]⟩,column "nslots" ⟨.int,[]⟩]}]

structure Hub where
  name : String
  nslots : Option Int
  deriving FromJson, ToJson

structure Input where
  complete : Bool
  hubs : List Hub
  hubname : Option String
  slotno : Option Int
  oldHub : Option String
  deriving FromJson, ToJson

def validName (name : String) : Bool :=
  name.length ≤ 14 && name.toList.all fun c => c.isAlphanum || [' ','_','-','.'].contains c

def key (s : String) := (s.dropEndWhile (· == ' ')).toString
def validInt (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647

def valid (i : Input) : Bool :=
  i.complete && i.hubs.length ≤ 128 && i.hubs.all (fun h => validName h.name && h.nslots.all validInt) &&
    (i.hubs.map fun h => key h.name).Nodup && i.hubname.all validName && i.oldHub.all validName &&
    i.slotno.all validInt

def input? (p : Plan) (s : Site) (cat : Catalog) (data : Json) : Option Input := do
  let i : Input ← (Lean.fromJson? data).toOption
  guard (rowEvent s && s.table == p.table && (cat == tables p || cat == (tables p).reverse) &&
    data == toJson i && valid i && (s.operation == "update" || i.oldHub.isNone))
  return i

def hub? (i : Input) (name : String) : Option Hub :=
  i.hubs.find? fun h => key h.name == key name

inductive Result where
  | missing
  | bounds
  | moved
  | long (attempted : String)
  | assigned (name : Option String)
  deriving BEq, DecidableEq

def slotName (hub : String) (n : Int) :=
  "HS." ++ hub.trimAscii.toString ++ "." ++ toString n

def evaluatedName (name : String) : Option Int → Result
  | none => .assigned none
  | some n =>
    let value := slotName name n
    if value.length > 20 then .long value else .assigned (some value)

def evaluate (i : Input) : Result :=
  match i.hubname with
  | none => .missing
  | some name =>
    match hub? i name with
    | none => .missing
    | some h =>
      if i.slotno.any (fun n => n < 1 || h.nslots.any (n > ·)) then .bounds
      else if i.oldHub.any (fun old => key old != key name && (hub? i old).isSome) then .moved
      else evaluatedName name i.slotno

theorem evaluatedName_fits (hub : String) (slot : Option Int)
    (h : evaluatedName hub slot = .assigned (some value)) : value.length ≤ 20 := by
  cases slot with
  | none => cases h
  | some n =>
    simp only [evaluatedName] at h
    split at h
    · cases h
    · rename_i fits
      cases h
      exact Nat.le_of_not_lt fits

theorem assigned_fits (i : Input) (h : evaluate i = .assigned (some value)) :
    value.length ≤ 20 := by
  unfold evaluate at h
  split at h
  · cases h
  · rename_i name _
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact evaluatedName_fits name i.slotno h

theorem missing_name (i : Input) (h : i.hubname = none) : evaluate i = .missing := by
  simp [evaluate,h]

def Result.message : Result → Option String
  | .assigned _ => none
  | .long v => some ("HSlot slotname \"" ++ v ++ "\" too long (20 char max)")
  | _ => some "no manual manipulation of HSlot"

structure Entry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : Open r
  firing : Firing r cat site doc "triggerSlot"
  input : Input
  anchor : localTypeRef .basicV37 firing.context firing.context.entryLocals [program.plan.table,"slotname"] =
    .ok (.char [20],none)
  images : input? program.plan site cat firing.snapshot.data = some input

def check? (w : Open r) (cat : Catalog) (s : Site) (doc : Json) :
    Option (Entry r cat s doc) := do
  let f ← bind? r cat s doc "triggerSlot"
  match h : input? w.plan s cat f.snapshot.data with
  | none => none
  | some i =>
    match a : localTypeRef .basicV37 f.context f.context.entryLocals [w.plan.table,"slotname"] with
    | .ok (.char [20],none) => return ⟨w,f,i,a,h⟩
    | _ => none

def conditions := TriggerCommand.conditions ++ [
  "The projected hub rows cover all visible matches with a unique non-null char(14) name after trailing spaces are removed. Hub identifiers are bounded ASCII values and the database uses deterministic comparison.",
  "The input represents the actual NEW hub name and slot number and, for UPDATE, the OLD hub name. The result describes the reached RAISE or NEW.slotname before any later row constraints."]

def Open.report (w : Open r) := pending "slot-assignment" conditions
  ["Supply both table descriptors, the BEFORE firing, triggerSlot hub rows and the referenced image fields."]
  [("table",toJson w.plan.table),("lookup",toJson w.plan.hubs),("anchor","slotname")]

def Entry.issue (e : Entry r cat site doc) :=
  (evaluate e.input).message.map (TriggerCommand.issue "P0001")

def Entry.report (e : Entry r cat site doc) :=
  let (branch,fields) : String × List (String × Json) := match evaluate e.input with
    | .missing => ("missing-hub",[])
    | .bounds => ("bounds",[])
    | .moved => ("old-hub",[])
    | .long name => ("length",[("attempted",toJson name)])
    | .assigned v => ("assigned",[("slotname",toJson v)])
  Json.mkObj ([("triggerOid",toJson e.firing.snapshot.binding.triggerOid),
    ("anchorType","character(20)"),("branch",toJson branch)] ++ fields)

end SQLean.PLpgSQL.TriggerSlot
