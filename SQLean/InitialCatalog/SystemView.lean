import SQLean.InitialCatalog.RecordSource
import SQLean.ViewContract.Json

/-! Resolve CREATE VIEW over named record sources and grouped stock
relations in an initialized database. Range binding, expressions and
grouping use the parsed query. The target name never selects a schema. -/
namespace SQLean.InitialCatalog.SystemView
open Advanced SelectContract RecordSource
open Lean (Json toJson)

/-- A variable below an aggregate is consumed at the input row level.
Other variables must be supplied by the grouping keys. -/
private structure Term where
  field : Attr
  free : List Key := []
  aggregated : Bool := false
  direct : Option Key := none

private def combine (field : Attr) (xs : List Term) : Term :=
  ⟨field,xs.flatMap (·.free),xs.any (·.aggregated),none⟩

private def constant (name : Name) (oid : Nat) : Term := {field := attr name oid}

private def bindColumn (rs : Ranges) (q : Option Name) (n : Name) : Check Term := do
  let (key,a) ← RecordSource.column rs q n
  return ⟨a,[key],false,some key⟩

private def aggregate (f : AggregateFn) (x : Term) : Check Term := do
  let oid := x.field.oid
  if f == .sum && oid == 26 then throw (.sql "42883")
  let (name,t) ← need (match f with
    | .count => some ("count",20)
    | .sum => match oid with
      | 20 | 1700 => some ("sum",1700)
      | 21 | 23 => some ("sum",20)
      | _ => none
    | .min | .max =>
      if [20,21,23,26,1184,1700].contains oid then
        some (if f == .min then "min" else "max",oid)
      else none
    | _ => none : Option (Name × Nat))
  if x.aggregated then throw (.sql "42803")
  return ⟨attr name t,[],true,none⟩

/-- Admit only exact argument OIDs from a unique positional signature.
The two scalar families return non-collatable statistics or default text. -/
private def call (path : List Name) (args : List Term) : Check Term := do
  let n ← need (builtinName path)
  admitIf (n.startsWith "pg_stat_get_" || n == "pg_indexam_progress_phasename")
  let [p] := Functions.candidates n args.length | throw .outside
  admitIf (p.inputs == args.map (·.field.oid) && !p.returnsSet && !p.variadicText &&
    p.outputs.isEmpty && [16,20,23,25,26,1184,1700].contains p.result &&
    args.all (fun x => x.field.collation.isNone))
  return combine (attr n p.result) args

private def binary (op : BinOp) (l r : Term) : Check Term := do
  let a := l.field.oid
  let b := r.field.oid
  let t ← match op with
    | .eq | .ne => do
      admitIf (a == b && [16,20,21,23,26,1184].contains a)
      pure 16
    | .and | .or => do admitIf (a == 16 && b == 16); pure 16
    | .add | .sub => do admitIf (a == 20 && b == 20); pure 20
    | _ => throw .outside
  return combine (attr "?column?" t) [l,r]

private def castTerm (x : Term) (target : DataType) : Check Term := do
  let oid ← match target with
    | ⟨.named ns "oid",[]⟩ => do
      admitIf (ns.all (· == "pg_catalog") && [20,23,26].contains x.field.oid)
      pure 26
    | ⟨.bigInt,[]⟩ => do
      admitIf ([20,21,23,26,1700].contains x.field.oid)
      pure 20
    | _ => throw .outside
  -- A weakly named expression can acquire its cast type as the label.
  admitIf (x.field.name != "?column?")
  return {x with field := attr x.field.name oid, direct := none}

private def common (label : Name) (xs : List Term) : Check Term := do
  admitIf (!xs.isEmpty)
  let typed := xs.filter (·.field.oid != 705)
  let t := typed.head?.map (·.field.oid) |>.getD 25
  admitIf ([16,20,21,23,25,26,1184,1700].contains t && typed.all (·.field.oid == t) &&
    xs.all fun x => (x.field.oid != 705 || t == 25 || x.field.name == "null") &&
      x.field.collation.all (· == .databaseDefault))
  return combine (attr label t) xs

private def expr : Nat → Ranges → Advanced.Expr → Check Term
  | 0,_,_ => throw .outside
  | _+1,rs,.column q n none => bindColumn rs q n
  | _+1,_,.null => return constant "null" 705
  | _+1,_,.literal (.text _) => return constant "?column?" 705
  | _+1,_,.literal (.bool _) => return constant "?column?" 16
  | _+1,_,.literal (.int n) | _+1,_,.unary .neg (.literal (.int n)) => do
    admitIf (n ≤ 2147483647)
    return constant "?column?" 23
  | _+1,_,.countAll => return ⟨attr "count" 20,[],true,none⟩
  | k+1,rs,.aggregate f e false => do aggregate f (← expr k rs e)
  | k+1,rs,.call path args => do call path (← args.mapM (expr k rs))
  | k+1,rs,.binary op l r => do binary op (← expr k rs l) (← expr k rs r)
  | k+1,rs,.cast e t => do castTerm (← expr k rs e) t
  | k+1,rs,.isNull e _ => return combine (attr "?column?" 16) [← expr k rs e]
  | k+1,rs,.inList e xs => do
    let x ← expr k rs e
    admitIf (x.field.oid == 18 && !xs.isEmpty &&
      xs.all fun | .literal (.text s) => s.utf8ByteSize == 1 | _ => false)
    return combine (attr "?column?" 16) [x]
  | k+1,rs,.concat l r => do
    let xs ← [l,r].mapM (expr k rs)
    admitIf (xs.all fun x => [25,705].contains x.field.oid && x.field.collation.all (· == .databaseDefault))
    return combine (attr "?column?" 25) xs
  | k+1,rs,.coalesce args => do common "coalesce" (← args.mapM (expr k rs))
  | k+1,rs,.caseExpr (some operand) branches other => do
    let a ← expr k rs operand
    admitIf ([20,21,23].contains a.field.oid && !branches.isEmpty)
    let pairs ← branches.mapM fun (cond,value) => do
      let b ← expr k rs cond
      admitIf ([20,21,23].contains b.field.oid)
      pure (b,← expr k rs value)
    let alternatives ← other.toList.mapM (expr k rs)
    let label := match other,alternatives with
      | some (.column ..),[t] | some (.call ..),[t] | some (.aggregate ..),[t]
      | some (.cast ..),[t] | some .countAll,[t] | some (.coalesce ..),[t]
      | some (.caseExpr ..),[t] => t.field.name
      | _,_ => "case"
    let result ← common label (pairs.map Prod.snd ++ alternatives)
    return combine result.field (a :: result :: pairs.map Prod.fst)
  | _+1,_,_ => throw .outside

private def predicate (rs : Ranges) (e : Advanced.Expr) : Check Unit := do
  let x ← expr 256 rs e
  admitIf (!x.aggregated)
  if x.field.oid == 16 then return ()
  if [20,21,23,25,26,1184].contains x.field.oid then throw (.sql "42804")
  throw .outside

private def project (rs : Ranges) : Advanced.SelectItem → Check (List Term)
  | .all q none => do
    let selected := rs.filter fun r => q.all (· == r.exposed)
    if selected.isEmpty then throw (.sql "42P01")
    return selected.flatMap fun r => r.attrs.map fun a => ⟨a,[(r.exposed,a.name)],false,some (r.exposed,a.name)⟩
  | .expression e label => do
    let x ← expr 256 rs e
    let a := x.field
    let n := label.getD a.name
    admitIf (TableNamespace.idOK n && (label.isSome || a.oid != 705))
    let field := if a.oid == 705 then attr n 25 else {a with name := n}
    return [{x with field}]
  | _ => throw .outside

private def comparable (key : Key) (a : Attr) : Check Key := do
  admitIf ([16,19,20,21,23,25,26,1184].contains a.oid)
  return key

private def outputKey (t : Term) : Check Key := do
  if t.aggregated then throw (.sql "42803")
  comparable (← need t.direct) t.field

/-- GROUP BY looks for an input column before interpreting a bare name
as an output label. Positive integer ordinals point into the expanded list. -/
private def groupKey (rs : Ranges) (terms : List Term) : Advanced.Expr → Check Key
  | .literal (.int n) => do
    admitIf (n ≤ 2147483647)
    if n == 0 || n > terms.length then throw (.sql "42P10")
    outputKey (← need terms[n-1]?)
  | .column q n none => do
    admitIf (q.isSome || !systemConflict rs n)
    if q.isNone && !rs.any (fun r => r.attrs.any (·.name == n)) then
      let labels := terms.filter (·.field.name == n)
      if let t :: rest := labels then
        if !rest.isEmpty then
          admitIf (labels.all (·.direct.isSome))
          if rest.any (·.direct != t.direct) then throw (.sql "42702")
        return ← outputKey t
    let (key,a) ← RecordSource.column rs q n
    comparable key a
  | _ => throw .outside

private def grouping (rs : Ranges) (terms : List Term) (keys : List Key) : Check Unit := do
  unless !keys.isEmpty || terms.any (·.aggregated) do return ()
  -- A wildcard may carry two identically named fields. Never identify
  -- those distinct positions by a shared name when testing dependencies.
  admitIf (rs.all fun r => decide (r.attrs.map (·.name)).Nodup)
  for key in terms.flatMap (·.free) do
    if !keys.contains key then
      let r ← need (rs.find? (·.exposed == key.1))
      if r.routine.isSome || !(keys.any (·.1 == key.1)) then throw (.sql "42803")
      -- These five nondeferrable primary keys consist of attnum 1 alone.
      -- Resolve that physical position after the range alias was applied.
      let name ← need r.relation
      admitIf (["pg_class","pg_database","pg_namespace","pg_authid","pg_index"].contains name)
      let first ← need r.attrs.head?
      if !keys.contains (r.exposed,first.name) then throw (.sql "42803")

structure Projection where
  ranges : Ranges
  grouped : Bool
  aggregate : Bool
  attrs : List Attr

def analyze (q : Advanced.Query) : Check Projection := do
  let ⟨.select s,[],false,[],none,none,[],false⟩ := q | throw .outside
  let ⟨items,some src,whereClause,groups,none,false,[]⟩ := s | throw .outside
  let rs ← RecordSource.bind predicate 128 src
  let terms := (← items.mapM (project rs)).flatten
  admitIf (!terms.isEmpty && terms.length + groups.length ≤ 1664)
  for e in whereClause do predicate rs e
  let keys ← groups.mapM (groupKey rs terms)
  grouping rs terms keys
  return ⟨rs,!keys.isEmpty,terms.any (·.aggregated),terms.map (·.field)⟩

/-- Query output and the separately renamed physical attributes. Keep the
independent view-column invariant, including the 1600 attribute limit. -/
structure Registration where
  projection : Projection
  output : List OutputColumn
  attrs : List Attr

def register (aliases : List Name) (q : Advanced.Query) : Check Registration := do
  let p ← analyze q
  let cols ← need (p.attrs.mapM Attr.column)
  admitIf (aliases.all TableNamespace.idOK && p.attrs.all fun a =>
    a.collation.all (fun coll => coll == .c || coll == .databaseDefault))
  if aliases.length > cols.length then throw (.sql "42601")
  let attrs := RecordSource.rename aliases p.attrs
  if attrs.length > 1600 then throw (.sql "54011")
  if !decide (attrs.map (·.name)).Nodup then throw (.sql "42701")
  return ⟨p,cols,attrs⟩

inductive Valid : ViewStatement → Registration → Prop where
  | create {ns name aliases q r}
      (publicTarget : ns.getD "public" = "public")
      (ordinary : ViewContract.ordinaryName (ViewContract.target ns name) = true)
      (projection : register aliases q = .ok r)
      (columns : ViewContract.ColumnsValid aliases r.output)
      (physical : r.attrs.mapM Attr.column = some (ViewContract.viewColumns aliases r.output)) :
      Valid (.create ns name aliases q) r

theorem Valid.unique (ha : Valid cmd a) (hb : Valid cmd b) : a = b := by
  cases ha
  cases hb
  simp_all

inductive Decision (cmd : ViewStatement) where
  | accept (r : Registration) (valid : Valid cmd r)
  | reject (code : String) (excluded : ∀ r, ¬ Valid cmd r)
      (failure : match cmd with
        | .create _ _ aliases q => register aliases q = .error (.sql code)
        | _ => False)

def decide? : (cmd : ViewStatement) → Option (Decision cmd)
  | .create ns name aliases q => do
    if target : ns.getD "public" = "public" then
      if ordinary : ViewContract.ordinaryName (ViewContract.target ns name) then
        match h : register aliases q with
        | .ok r =>
          if v : ViewContract.ColumnsValid aliases r.output then
            if same : r.attrs.mapM Attr.column = some (ViewContract.viewColumns aliases r.output) then
              return .accept r (.create target ordinary h v same)
            else none
          else none
        | .error (.sql code) =>
          return .reject code (by intro r hv; cases hv; simp_all) h
        | .error .outside => none
      else none
    else none
  | _ => none

private def routineJson (p : FunctionInventory.Signature) : Json :=
  let fields := p.outputs.map fun (n,t) => Json.mkObj [("name",toJson n),("typeOid",toJson t)]
  Json.mkObj [("name",toJson p.name),("oid",toJson p.oid),("inputs",toJson p.inputs),
    ("result",toJson p.result),("returnsSet",toJson p.returnsSet),("outputs",toJson fields)]

private def columnJson (a : Attr) (i : Nat) : Json :=
  let collation : Nat := match a.collation with
    | some .c => 950
    | some .databaseDefault => 100
    | _ => 0
  Json.mkObj [("name",toJson a.name),("number",toJson (i+1)),("typeOid",toJson a.oid),
    ("collationOid",toJson collation),("typmod",toJson (-1 : Int)),("attnotnull",toJson false)]

def facts (name : Name) (q : Advanced.Query) (r : Option Registration) : Json :=
  let grouped := match q.body with | .select s => !s.groupBy.isEmpty | _ => false
  let rows := r.toList.flatMap (·.attrs)
  let ranges := r.toList.flatMap (·.projection.ranges)
  Json.mkObj [("schema","public"),("name",toJson name),("grouped",toJson grouped),
    ("routines",toJson ((ranges.filterMap (·.routine)).map routineJson)),
    ("columns",toJson (rows.zipIdx.map fun (a,i) => columnJson a i))]

def conditions := [
  "PostgreSQL 16.15 stock pg_catalog with its installed functions, attributes, operators and casts.",
  "One CREATE VIEW as the bootstrap superuser, pg_catalog before empty public, no temporary objects or concurrent DDL.",
  "Creation and output columns only. Execution and the runtime values of statistics functions are independent."]

end SQLean.InitialCatalog.SystemView
