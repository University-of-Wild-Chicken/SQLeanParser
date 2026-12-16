import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.FunctionInventory
import SQLean.RoutineContract.Spec
import Lean.Data.Json

/-!
Static PL/pgSQL row reads in a stock PostgreSQL 16.15 environment. These
judgments need successful registration or inline compilation separately.
PERFORM may have effects. No function, loop or trigger is executed here.
An unreachable query can still have an invalid static binding.
-/
namespace SQLean.PLpgSQL.StockRelations
open Advanced InitialCatalog SelectContract

/-- A SQL binding is distinct from its dynamic reachability. -/
inductive Result where
  | activity
  | poll
  | rewrite
  | declaration (target : Name)
  | guardedJoin (target : Name)
  deriving BEq, Repr

def Result.relation : Result → Name
  | .activity => "pg_stat_activity"
  | .poll => "tables"
  | .rewrite | .declaration _ => "pg_class"
  | .guardedJoin _ => "pg_tables"

def Result.rule : Result → String
  | .activity => "perform"
  | .poll => "loop-assignment"
  | .rewrite => "event-into"
  | .declaration _ => "declaration-default"
  | .guardedJoin _ => "guarded-join"

def Result.absent : Result → Option Name
  | .declaration n | .guardedJoin n => some n
  | _ => none

def Result.detail : Result → String
  | .activity => "PERFORM discards a boolean result. No effect on a session or result of a backend operation is inferred."
  | .poll => "The nullable boolean assignment, EXIT condition, numeric sleep argument and integer increment are typed independently of the visible rows. No iteration or timing claim."
  | .rewrite => "A table_rewrite event context supplies the rewriting relation OID and the integer reason mask. The non-strict SELECT INTO target is nullable text."
  | .declaration _ => "The regclass input in the declaration must resolve before entry to this block's exception handlers. No dynamic command is analyzed or executed."
  | .guardedJoin _ => "Static analysis includes the FOR query. On sql_drop, if the pg_tables probe returns zero rows, FOUND is false and RETURN skips that query. No firing is asserted."

def Result.report (r : Result) (previous : Lean.Json) : Lean.Json :=
  Lean.Json.mkObj [
    ("stage",Lean.toJson "static-binding"),
    ("relation", Lean.toJson (if r == .poll then "information_schema.tables" else "pg_catalog." ++ r.relation)),
    ("rule", Lean.toJson r.rule),
    ("missingRelation",Lean.toJson r.absent),
    ("explicitEmptyDiagnostic",previous)]

/-- A one-table SELECT without aliases, CTEs, hooks or any other clauses.
Only the stock system namespace is implicit. A PL local cannot also be
an unqualified column reference of the select. -/
private structure Read where
  fields : List PgCatalogContract.Field
  value : Advanced.Expr
  predicate : Advanced.Expr

private def read? (q : Advanced.Query) (ns n : Name) (uses locals : List Name := []) : Option Read := do
  let .select s := q.body | none
  let [.expression value none] := s.items | none
  let some predicate := s.whereClause | none
  let some (.table t none [] schema) := s.source | none
  guard (q == ({body := .select {items := s.items, source := s.source, whereClause := s.whereClause}} : Advanced.Query))
  guard (n == t && schema.getD "pg_catalog" == ns)
  let descriptors := if ns == "information_schema" then SystemRelations.informationViews else
    (PgCatalogContract.relations.map fun r => ⟨r.name,r.kind,r.fields⟩) ++ SystemRelations.descriptors
  let [d] := descriptors.filter (·.name == n) | none
  guard (!uses.any fun f => ("found" :: locals).contains f)
  return ⟨d.fields,value,predicate⟩

private def Read.has (r : Read) (n : Name) (oid : Nat) : Bool :=
  match r.fields.filter (·.name == n) with
  | [f] => f.oid == oid
  | _ => false

/-- Unique stock positional signature, including any implicit widening. -/
private def call (path : List Name) (id result : Nat) (args : List ScalarType) : Bool := Id.run do
  let some name := builtinName path | return false
  let [s] := FunctionInventory.signatures.filter (fun s => s.name == name &&
    s.inputs.length == args.length) | return false
  return s.oid == id && !s.returnsSet && !s.variadicText && s.result == result &&
    (args.zip s.inputs).all fun (a,b) => (FunctionInventory.scalar b).any (implicitCast a)

private def textEq (n : Name) : Advanced.Expr → Option String
  | .binary .eq (.column none c none) (.literal (.text raw)) =>
    if n == c then some raw else none
  | _ => none

private def activity (q : Advanced.Query) : Bool := Id.run do
  let some r := read? q "pg_catalog" "pg_stat_activity" | return false
  let .call f [.column none "pid" none,.literal (.int n)] := r.value | return false
  return r.has "pid" 23 && r.has "application_name" 25 && (textEq "application_name" r.predicate).isSome &&
    n ≤ 2147483647 && call f 2096 16 [.int32,.int32]

private def poll (q : Advanced.Query) (flag counter : Name) : Bool := Id.run do
  let some r := read? q "information_schema" "tables" ["table_schema","table_name"] [flag,counter] | return false
  let .binary .and a b := r.predicate | return false
  let some x := textEq "table_schema" a | return false
  let some y := textEq "table_name" b | return false
  -- SQL identifier domains have base type name. Stay within NAMEDATALEN.
  return r.has "table_schema" 13329 && r.has "table_name" 13329 && x.utf8ByteSize ≤ 63 &&
    y.utf8ByteSize ≤ 63 && r.value == .isNull (.column none "table_name" none) true

private def rewrite (q : Advanced.Query) (dest : Name) : Bool := Id.run do
  let some r := read? q "pg_catalog" "pg_class" ["oid","relnamespace"] [dest] | return false
  let .binary .eq (.column none "oid" none) (.call f []) := r.predicate | return false
  return r.has "relnamespace" 26 && r.has "oid" 26 && call f 4566 26 [] &&
    r.value == .cast (.cast (.column none "relnamespace" none) ⟨.named none "regnamespace",[]⟩) ⟨.text,[]⟩

private def missingInput? (q : Advanced.Query) (dest : Name) : Option Name := do
  let r ← read? q "pg_catalog" "pg_class" ["oid","reltoastrelid"] [dest]
  let .binary .eq (.column none "oid" none)
    (.cast (.literal (.text n)) ⟨.named none "regclass",[]⟩) := r.predicate | none
  guard (r.has "oid" 26 && r.has "reltoastrelid" 26 &&
    r.value == .cast (.column none "reltoastrelid" none) ⟨.named none "regclass",[]⟩)
  let issue ← SystemRelations.reject? q
  guard (issue.issue == ("42P01",(QueryLookup.Error.noRelation n).detail))
  return n

private def missingJoin? (probe rows : Advanced.Query) (recName : Name) : Option Name := do
  let r ← read? probe "pg_catalog" "pg_tables" ["tablename"] [recName]
  let n ← textEq "tablename" r.predicate
  guard (r.has "tablename" 19 && r.value == .literal (.int 1) &&
    TableNamespace.idOK n && !relationNames.contains n)
  let some [out] := SystemRelations.check? probe | none
  guard (out.type.base == .int32)
  let [f] := FunctionInventory.signatures.filter (·.oid == 3566) | none
  let keys := ["object_type","object_identity"]
  guard (f.name == "pg_event_trigger_dropped_objects" && f.inputs.isEmpty && f.returnsSet &&
    f.result == 2249 && keys.all fun key => f.outputs.lookup key == some 25)
  let src : Advanced.From := .join .inner (.rangeFunction (.call [f.name] []) none [] false false)
    (.table n none [] none) (.using keys)
  guard (rows == ({body := .select {items := [.all none none],source := some src}} : Advanced.Query))
  return n

private def ordinary (n : Name) := TableNamespace.idOK n && n != "found"

private def loopBody? (decls : List PLDeclaration) (p : PLProgram) : Bool := Id.run do
  let [.scalar v,.scalar i] := decls | return false
  let .assignQuery target none q (.branch cond (.transfer false none none .done) .done
    (.perform (.call f [.decimal "0.1"]) (.assign next step .done))) := p | return false
  let .binary .or (.column none flag none) (.binary .gt (.column none counter none)
    (.binary .mul (.literal (.int x)) (.literal (.int y)))) := cond | return false
  return ordinary flag && ordinary counter && flag != counter && target == flag && next == counter &&
    v == {name := flag, type := ⟨.named none "bool",[]⟩} &&
    i == {name := counter, type := ⟨.int,[]⟩,initializer := some (.literal (.int 0))} &&
    poll q flag counter && x ≤ 2147483647 && y ≤ 2147483647 && x*y < 2147483647 &&
    call f 2626 2278 [.numeric []] && step == .binary .add (.column none counter none) (.literal (.int 1))

private def event? (p : PLProgram) : Option Result := do
  match p with
  | .declared [.scalar d] (.intoRows q false [target] (.branch cond
      (.raiseMessage .notice msg [.cast (.call f []) ⟨.named none "regclass",[]⟩,.call g []] .done)
      .done .done)) .done =>
    guard (ordinary target && !["tg_event","tg_tag"].contains target &&
      d == {name := target,type := ⟨.text,[]⟩} && rewrite q target && (textEq target cond).isSome &&
      formatSlots msg.toList == 2 && call f 4566 26 [] && call g 4567 23 [])
    return .rewrite
  | .declared [.recordVar n] (.performRows probe (.branch (.unary .not (.column none "found" none))
      (.raiseMessage .notice msg [] (.returnVoid .done)) .done
      (.forQuery none [target] q (.raiseMessage .exception err args .done) .done))) .done =>
    guard (ordinary n && !["tg_event","tg_tag"].contains n && n == target &&
      formatSlots msg.toList == 0 && formatSlots err.toList == 2 &&
      args == [.column (some n) "object_identity" none,.column (some n) "object_type" none])
    return .guardedJoin (← missingJoin? probe q n)
  | _ => none

/-- The declaration is checked before the protected block, even for WHEN
OTHERS. A negative proof makes no claim about its unreachable continuation. -/
private def inline? : PLProgram → Option Result
  | .performRows q .done => if activity q then some .activity else none
  | .declared ds (.loopStmt none none p .done) .done => if loopBody? ds p then some .poll else none
  | .handled [.specified n ⟨⟨.text,[]⟩,false,false,[]⟩ none false false (some (.inr q))] _ _ .done =>
    if ordinary n then (missingInput? q n).map Result.declaration else none
  | _ => none

private def eventHeader (r : Routine) : Bool :=
  r.arguments.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
  r.defaults.isEmpty && r.properties.isEmpty && r.schema.isNone &&
  r.result == .scalar ⟨.named none "event_trigger",[]⟩

inductive Derives : Advanced.Statement → Result → Prop where
  | block (checked : inline? p = some result) : Derives (.doBlock p) result
  | event (header : eventHeader r = true) (body : r.body = .plpgsql p)
      (checked : event? p = some result) : Derives (.routine r) result

/-- Both spellings of a block must determine the same conclusion on the
same AST. Named bodies always carry the event-trigger return premise. -/
theorem deterministic {s a b} (x : Derives s a) (y : Derives s b) : a = b := by
  cases x with
  | block h => cases y with
    | block k => exact Option.some.inj (h.symm.trans k)
  | event _ h checked => cases y with
    | event _ k other =>
      cases RoutineBody.plpgsql.inj (h.symm.trans k)
      exact Option.some.inj (checked.symm.trans other)

def certify? : (s : Advanced.Statement) → Option {result // Derives s result}
  | .doBlock p =>
    match h : inline? p with
    | some result => some ⟨result,.block h⟩
    | none => none
  | .routine r =>
    if header : eventHeader r then
      match body : r.body with
      | .plpgsql p =>
        match h : event? p with
        | some result => some ⟨result,.event header body h⟩
        | none => none
      | _ => none
    else none
  | _ => none

end SQLean.PLpgSQL.StockRelations
