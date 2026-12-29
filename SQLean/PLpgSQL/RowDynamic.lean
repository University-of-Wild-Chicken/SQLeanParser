import SQLean.PLpgSQL.BodyDynamic
import SQLean.PLpgSQL.TemporaryPlan
import SQLean.InitialCatalog.Types

/-! Specialize a certified EXECUTE chain at a closed catalog. Check
%ROWTYPE and the output composite in declaration order. Each LIMIT 1
choice must belong to the visible bag after insertion. -/
namespace SQLean.PLpgSQL.RowDynamic
open Advanced SelectContract
open Lean (Json toJson FromJson ToJson)

structure Open (r : Routine) where
  proof : BodyDynamic.Proof r
  publicSchema : r.schema.all (· == "public") = true
  ordinary : (TemporaryPlan.nameOK proof.chain.locals.table &&
    TemporaryPlan.nameOK proof.chain.locals.target &&
    !InitialCatalog.catalogNames.contains proof.chain.locals.target) = true

def certify (r : Routine) : Option (Open r) := do
  let p ← BodyDynamic.certify r
  if schema : r.schema.all (· == "public") then
    if ok : TemporaryPlan.nameOK p.chain.locals.table &&
        TemporaryPlan.nameOK p.chain.locals.target &&
        !InitialCatalog.catalogNames.contains p.chain.locals.target then return ⟨p,schema,ok⟩
  none

structure Descriptor where
  name : Name
  typeOid : Nat
  relationOid : Nat
  kind : String
  fields : List (Name × Nat)
  deriving FromJson, ToJson

abbrev Pair := Option Int × Option Int

structure CatalogInput where
  complete : Bool
  relation : Option Descriptor
  output : Option Descriptor
  before : List Pair
  selected : List Pair
  deriving FromJson, ToJson

structure Input where
  catalog : CatalogInput
  argument : Option String

def oid (n : Nat) := n > 0 && n < 4294967296

def matchesType (d : Descriptor) (name kind : String) (fields : List (Name × Nat)) : Bool :=
  oid d.typeOid && oid d.relationOid && d.name == name && d.kind == kind && d.fields == fields &&
    d.fields.all (fun f => DDLContract.userColumn f.1)

def bounded (x : Option Int) := x.all (fun n => -2147483648 ≤ n && n ≤ 2147483647)

def decode? (c : BodyDynamic.Chain) (doc : Json) : Option Input := do
  let data ← (doc.getObjValAs? CatalogInput "plpgsqlExecuteInto").toOption
  let [arg] ← (doc.getObjValAs? (List (Option String)) "routineInvocationArguments").toOption | none
  guard (data.complete && doc == Json.mkObj [("tables",.arr #[]),
    ("routineInvocationArguments",toJson [arg]),("plpgsqlExecuteInto",toJson data)])
  let required := BodyDynamic.required c
  guard (data.relation.all (fun d => matchesType d c.locals.table "r" required.tableFields) &&
    data.output.all (fun d => matchesType d c.locals.target "c" required.compositeFields))
  if let some rel := data.relation then
    if let some out := data.output then
      guard (rel.typeOid != out.typeOid && rel.relationOid != out.relationOid)
  guard (data.before.length ≤ 128 && data.selected.length ≤ 2 &&
    (data.before ++ data.selected).all fun (a,b) => bounded a && bounded b)
  if data.relation.isNone then guard (data.before.isEmpty && data.output.isNone)
  return ⟨data,arg⟩

def row (v : Pair) : BodyDynamic.Row := (v.1.map Int32.ofInt,v.2.map Int32.ofInt)

def values (xs : List BodyDynamic.Cell) : List (Option Int) :=
  xs.map fun x => x.map Int32.toInt

inductive Failure where
  | rowType | outputType | nullCommand | missingTable
  deriving BEq, DecidableEq

def Failure.code : Failure → String
  | .rowType | .missingTable => "42P01"
  | .outputType => "42704"
  | .nullCommand => "22004"

def Failure.label : Failure → String
  | .rowType => "rowtype"
  | .outputType => "composite"
  | .nullCommand => "null-command"
  | .missingTable => "insert"

def failure? (i : Input) : Option Failure :=
  if i.catalog.relation.isNone then some .rowType
  else if i.catalog.output.isNone then some .outputType
  else if i.argument.isNone then some .nullCommand
  else none

theorem declaration_first (i : Input) (missing : i.catalog.relation = none) :
    failure? i = some .rowType := by simp [failure?,missing]

inductive Reached (w : Open r) (i : Input) : Type where
  | blocked (failure : Failure) (first : failure? i = some failure)
  | absent (ready : failure? i = none) (name : Name) (arg : i.argument = some name)
      (distinct : name ≠ w.proof.chain.locals.table)
      (inserted : BodyDynamic.Specialized name w.proof.chain.insertSQL
        (BodyDynamic.insertCommand name w.proof.commands.inserted))
  | run (ready : failure? i = none) (arg : i.argument = some w.proof.chain.locals.table) (effects : BodyDynamic.Effects)
      (verified : BodyDynamic.Runs w.proof.commands w.proof.output
        (BodyDynamic.required w.proof.chain) (i.catalog.before.map row) effects)

def evaluate (w : Open r) (i : Input) : Option (Reached w i) := do
  match first : failure? i with
  | some error =>
    guard i.catalog.selected.isEmpty
    return .blocked error first
  | none =>
    match arg : i.argument with
    | none => none
    | some n =>
      let p := w.proof
      if same : n = w.proof.chain.locals.table then
        let [x,y] := i.catalog.selected.map row | none
        let rows := i.catalog.before.map row ++ [p.commands.inserted.row]
        if h : x ∈ rows ∧ y ∈ rows then
          return .run first (by rw [arg,same]) (BodyDynamic.effect p.commands p.output
            (i.catalog.before.map row) x y) (.select rfl h.1 h.2)
        none
      else
        guard (TemporaryPlan.nameOK n && n != p.chain.locals.target && i.catalog.selected.isEmpty)
        match parsed : RuntimeSQL.command n p.chain.insertSQL with
        | some (.template (.insert ⟨table,none,[],.values [[.literal (.int x),.literal (.int y)]],none,[],none,none⟩)) =>
          if ok : table = n ∧ x = p.commands.inserted.left ∧ y = p.commands.inserted.right then
            return .absent first n arg same (.parsed (by rw [ok.1,ok.2.1,ok.2.2] at parsed; exact parsed))
          none
        | _ => none

structure Entry (r : Routine) (doc : Json) where
  program : Open r
  input : Input
  supplied : decode? program.proof.chain doc = some input
  result : Reached program input
  trace : evaluate program input = some result

def check? (w : Open r) (doc : Json) : Option (Entry r doc) := do
  match h : decode? w.proof.chain doc with
  | none => none
  | some i =>
    match trace : evaluate w i with
    | none => none
    | some result => return ⟨w,i,h,result,trace⟩

def conditions := [
  "PostgreSQL 16.15 resolves the indicated public names with implicit pg_catalog first and no temporary objects. The catalog covers the declared table, composite type and supplied identifier. Types, casts and operators are stock.",
  "A reached INSERT targets a readable, writable heap without defaults, constraints, policies, triggers or concurrent changes. Each LIMIT 1 choice is supplied independently. The caller accepts the two int4 attributes of the returned composite."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","execute-into-row"),("stage","function-invocation"),("required",toJson (BodyDynamic.required w.proof.chain)),
  ("conditions",toJson conditions),
  ("obligations",toJson ["Supply the varchar argument, the reached declaration descriptors and the two selected rows when reached."])]

def Entry.failure (e : Entry r doc) : Option Failure :=
  match e.result with
  | .blocked f _ => some f
  | .absent .. => some .missingTable
  | .run .. => none

theorem Entry.successful_lookup (e : Entry r doc) (ok : e.failure = none) :
    failure? e.input = none ∧ e.input.argument = some e.program.proof.chain.locals.table := by
  unfold Entry.failure at ok
  cases result : e.result with
  | blocked => simp [result] at ok
  | absent => simp [result] at ok
  | run ready arg _ _ => exact ⟨ready,arg⟩

def Entry.issue (e : Entry r doc) :=
  e.failure.map fun f => (⟨"postgresql." ++ f.code,"PL/pgSQL row execution stopped at " ++ f.label⟩ : Diagnostic)

def Failure.report (f : Failure) :=
  Json.mkObj [("stage",toJson (if f == .rowType || f == .outputType then "compilation" else "function-invocation")),
    ("failedAt",toJson f.label),("sqlstate",toJson f.code)]

def Entry.report (e : Entry r doc) : Json :=
  match e.result with
  | .run _ _ effects _ =>
    Json.mkObj [("stage","function-invocation"),("rows",toJson (effects.rows.map (values ∘ BodyDynamic.cells))),
      ("notices",toJson (effects.notices.map values)),("value",toJson (values (BodyDynamic.cells effects.output)))]
  | .blocked f _ => f.report
  | .absent .. => Failure.missingTable.report

end SQLean.PLpgSQL.RowDynamic
