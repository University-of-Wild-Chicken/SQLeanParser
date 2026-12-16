import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types
import SQLean.RoutineContract.Checker

/-! SQL routine arguments and table aliases can share a qualifier.
PostgreSQL tries a missing field as a whole-row function before trying
the named argument. A complete routine registry supplies this premise. -/
namespace SQLean.RoutineContract.AliasProjection
open Advanced SelectContract

structure Target where
  table : Name
  alias : Option Name
  schema : Option Name

private def target? : WithBody → Option Target
  | .query q => do
    let .select s := q.body | none
    let some (.table t a [] n) := s.source | none
    guard (q.ctes.isEmpty && s.groupBy.isEmpty && s.having.isNone)
    return ⟨t,a,n⟩
  | .update u => do
    guard u.fromSource.isNone
    return ⟨u.table,u.alias,u.schema⟩
  | .delete d => do
    guard d.usingSource.isNone
    return ⟨d.table,d.alias,d.schema⟩
  | .insert i => do
    guard i.onConflict.isNone
    return ⟨i.table,i.alias,i.schema⟩

def eligible (owner : Name) (reg : CallContract.Registry) (scope : Scope) (n : Name) : Bool :=
  n != owner && !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains n &&
    !scope.output.any (·.name == n) && !CallContract.hasVisibleFunctionName reg [n] &&
    !InitialCatalog.routineNames.contains n && !InitialCatalog.catalogNames.contains n

/-- Strip a redundant qualifier only in this single-relation scope.
Both lookups now have the same remaining possibilities, namely the
routine input or an absent column. Never descend into another query. -/
def lower (owner : Name) (reg : CallContract.Registry) (scope : Scope) : Advanced.Expr → Advanced.Expr
  | .column (some q) n none => if q == owner && eligible owner reg scope n then
      .column none n else .column (some q) n
  | .binary op l r => .binary op (lower owner reg scope l) (lower owner reg scope r)
  | .unary op e => .unary op (lower owner reg scope e)
  | .cast e t => .cast (lower owner reg scope e) t
  | e => e

theorem visible_function_preserved (known : CallContract.hasVisibleFunctionName reg [n] = true) :
    lower owner reg scope (.column (some q) n) = .column (some q) n := by
  simp [lower, eligible, known]

theorem real_column_preserved (present : scope.output.any (·.name == n) = true) :
    lower owner reg scope (.column (some q) n) = .column (some q) n := by
  simp [lower, eligible, present]

private def mapCommand (expr : Advanced.Expr → Advanced.Expr) (cmd : WithBody) : WithBody :=
  let item : Advanced.SelectItem → Advanced.SelectItem := fun
    | .expression e a => .expression (expr e) a
    | i => i
  match cmd with
  | .query q =>
    match q.body with
    | .select s => .query {q with body := .select {s with items := s.items.map item, whereClause := s.whereClause.map expr}}
    | _ => cmd
  | .insert i => .insert {i with returning := i.returning.map item}
  | .update u => .update {u with
      assignments := u.assignments.map (fun a => {a with value := expr a.value})
      whereClause := u.whereClause.map expr, returning := u.returning.map item}
  | .delete d => .delete {d with whereClause := d.whereClause.map expr, returning := d.returning.map item}

def command (owner : Name) (reg : CallContract.Registry) (scope : Scope) (cmd : WithBody) : WithBody :=
  mapCommand (lower owner reg scope) cmd

private def single : RoutineBody → Option WithBody
  | .quoted [cmd] | .atomic [cmd] none => some cmd
  | _ => none

def specialize (r : Routine) (reg : CallContract.Registry) (scope : Scope) : Routine :=
  let cmd := command r.name reg scope
  match r.body with
  | .quoted xs => {r with body := .quoted (xs.map cmd)}
  | .atomic xs none => {r with body := .atomic (xs.map cmd) none}
  | _ => r

inductive Result (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine) : Bool → Prop where
  | valid (accepted : Certificate p cat r ctx) : Result p cat ctx r true
  | missing (failed : RoutineContract.check p cat r fuel ctx = .error (.invalid d))
      (column : d.code = "column_binding") : Result p cat ctx r false

structure Evidence (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine) where
  registry : CallContract.Registry
  supplied : ctx.registry = some registry
  complete : registry.concrete = true
  cmd : WithBody
  one : single r.body = some cmd
  target : Target
  shape : target? cmd = some target
  collision : target.alias = some r.name
  scope : Scope
  uses : List Parameter
  bound : SourceValid p cat (parameters r) [] (some (.table target.table target.alias [] target.schema)) scope uses
  changed : (specialize r registry scope == r) = false
  accepted : Bool
  checked : Result p cat ctx (specialize r registry scope) accepted

def check? (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine) (fuel : Nat) :
    Option (Evidence p cat ctx r) := do
  match supplied : ctx.registry, one : single r.body with
  | some reg, some cmd =>
    if complete : reg.concrete then
      match shape : target? cmd with
      | none => none
      | some t =>
        if collision : t.alias = some r.name then
          let src ← (checkTargetScope fuel p cat (parameters r) t.table t.alias t.schema).toOption
          if changed : (specialize r reg src.scope == r) = false then
            match result : RoutineContract.check p cat (specialize r reg src.scope) fuel ctx with
            | .ok checked =>
              return ⟨reg,supplied,complete,cmd,one,t,shape,collision,_,_,src.valid,changed,true,.valid checked.down⟩
            | .error (.invalid d) =>
              if col : d.code = "column_binding" then
                return ⟨reg,supplied,complete,cmd,one,t,shape,collision,_,_,src.valid,changed,false,.missing result col⟩
              none
            | _ => none
          else none
        else none
    else none
  | _,_ => none

/-- PostgreSQL can parse a field reference as a function of the whole
row. Restrict nominal types to ordinary public tables in a closed schema.
The result is determined by the signature, independently of the callee's
body. Scalar signatures cannot consume a composite in this environment. -/
inductive Domain where
  | scalar (t : ScalarType)
  | row (name : Name)
  deriving DecidableEq, BEq

structure Overload where
  domain : Domain
  tail : List ScalarType
  unary : Bool
  result : DataType

private def basic (t : ScalarType) : Bool :=
  [.smallInt,.int32,.int64,.bool,.text,.json,.jsonb].contains t

private def signature? (cat : Catalog) (r : Routine) : Option Overload := do
  let arg :: rest := r.arguments | none
  let .scalar ret := r.result | none
  guard (r.arguments.all (·.mode == .input) && r.schema == some "public" &&
    headerSupportedWith r (fun _ => true))
  let tail ← rest.mapM fun a => do
    let t ← routineType a.type
    guard (basic t)
    return t
  -- Trailing defaults allow a unary application. The header predicate
  -- requires unique, ordered defaults in valid argument positions.
  let unary := decide (rest.length ≤ r.defaults.length)
  let result ← routineType ret
  guard (basic result && ret.modifiers.isEmpty)
  if let some t := routineType arg.type then
    guard (basic t)
    return ⟨.scalar t,tail,unary,storedOidType result⟩
  let ⟨.named owner name,[]⟩ := arg.type | none
  guard (owner.all (· == "public") && exactIdentifier name &&
    !InitialCatalog.catalogNames.contains name && cat.any (·.name == name))
  return ⟨.row name,tail,unary,storedOidType result⟩

/-- The one-argument entries are independently pinned against pg_proc.
Each takes record, any, or anyelement and has a concrete scalar result. -/
def stock : List (Name × DataType) :=
  [("pg_typeof",⟨.named (some "pg_catalog") "regtype",[]⟩),
   ("pg_column_size",⟨.int,[]⟩),("row_to_json",⟨.json,[]⟩),("to_json",⟨.json,[]⟩),
   ("to_jsonb",⟨.jsonb,[]⟩),("quote_nullable",⟨.text,[]⟩),("quote_literal",⟨.text,[]⟩)]

inductive Selection where
  | fallback
  | row (result : DataType)
  | builtin (result : DataType)
  deriving DecidableEq, BEq

def Selection.label : Selection → String
  | .fallback => "argument-fallback"
  | .row _ => "table-row-function"
  | .builtin _ => "builtin-row-function"

def Selection.type? : Selection → Option DataType
  | .fallback => none
  | .row t | .builtin t => some t

/-- Existing table columns and system columns never enter function lookup.
Other stock names, variadics, competing paths and overloads with
unresolved types remain open. A differently named table has a distinct
nominal row type even if every attribute is identical. -/
def selection? (owner field : Name) (reg : CallContract.Registry) (cat : Catalog)
    (target : Target) (scope : Scope) : Option Selection := do
  guard (reg.searchPath == ["public"] && reg.definitions.all (·.schema == some "public") &&
    exactIdentifier owner && exactIdentifier field && exactIdentifier target.table &&
    !InitialCatalog.catalogNames.contains target.table &&
    cat.all (fun t => t.schema.all (· == "public") && t.exposeUnqualified) &&
    decide (cat.map CatalogTable.name).Nodup &&
    !scope.output.any (·.name == field) && field != owner &&
    !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains field)
  let visible := reg.definitions.filter (·.name == field)
  if let some ret := stock.lookup field then
    guard visible.isEmpty
    return .builtin ret
  guard (!visible.isEmpty && !InitialCatalog.routineNames.contains field &&
    !InitialCatalog.catalogNames.contains field && !cat.any (·.name == field))
  let candidates ← visible.mapM (signature? cat)
  guard (decide (candidates.map fun c => (c.domain,c.tail)).Nodup)
  match candidates.filter (fun c => c.unary && c.domain == .row target.table) with
  | [] => some .fallback
  | [winner] => some (.row winner.result)
  | _ => none

/-- For type checking only, use a nullable value of the selected return
type. This value is never rendered or invoked. The rule excludes ordering,
grouping and subquery descent so no inferred label changes name lookup. -/
private def abstractField (owner field : Name) (sel : Selection) : Advanced.Expr → Advanced.Expr
  | .column (some q) n none => if q == owner && n == field then
      match sel.type? with
      | some t => .cast .null t
      | none => .column none n
    else .column (some q) n
  | .binary op l r => .binary op (abstractField owner field sel l) (abstractField owner field sel r)
  | .unary op e => .unary op (abstractField owner field sel e)
  | .cast e t => .cast (abstractField owner field sel e) t
  | e => e

private def plain (r : Routine) (cmd : WithBody) : Bool :=
  !r.replace && r.schema.all (· == "public") && r.properties.isEmpty &&
    r.defaults.isEmpty && r.arguments.all (·.mode == .input) && (r.result matches .scalar _) &&
    match cmd with
    | .query q => (q matches ⟨.select ⟨_,_,_,[],none,false,[]⟩,[],false,[],none,none,[],false⟩)
    | _ => true

private def representative (r : Routine) (field : Name) (sel : Selection) : Routine :=
  let cmd := mapCommand (abstractField r.name field sel)
  match r.body with
  | .quoted xs => {r with body := .quoted (xs.map cmd)}
  | .atomic xs none => {r with body := .atomic (xs.map cmd) none}
  | _ => r

/-- For a single bare field projection require a successful derivation
with the actual result type before checking the declared integer result.
PostgreSQL 16.15 has an assignment cast from regtype to integer, but none
from JSON, JSONB or text. -/
private def integerReturn? (r : Routine) (cmd : WithBody) (field : Name) (sel : Selection) :
    Option DataType := do
  let .query q := cmd | none
  let .select s := q.body | none
  let [.expression (.column (some owner) n none) _] := s.items | none
  let .scalar declared := r.result | none
  let actual ← sel.type?
  guard (owner == r.name && field == n && routineType declared == some .int32 &&
    (routineType actual).any (fun t => [.json,.jsonb,.text,.catalogAtom .regtype].contains t))
  return actual

inductive Verdict where
  | valid | missing | wrongResult
  deriving BEq

inductive Checked (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine)
    (cmd : WithBody) (field : Name) (sel : Selection) : Verdict → Prop where
  | valid (ok : Certificate p cat (representative r field sel) ctx) :
      Checked p cat ctx r cmd field sel .valid
  | missing (fallback : sel = .fallback)
      (failed : RoutineContract.check p cat (representative r field sel) fuel ctx = .error (.invalid d))
      (column : d.code = "column_binding") : Checked p cat ctx r cmd field sel .missing
  | assignment (coercion : integerReturn? r cmd field sel = some actual)
      (stored : routineType actual = some (.catalogAtom .regtype))
      (ok : Certificate p cat {representative r field sel with result := .scalar actual} ctx) :
      Checked p cat ctx r cmd field sel .valid
  | wrongResult (wrong : integerReturn? r cmd field sel = some actual)
      (missingCast : routineType actual ≠ some (.catalogAtom .regtype))
      (ok : Certificate p cat {representative r field sel with result := .scalar actual} ctx) :
      Checked p cat ctx r cmd field sel .wrongResult

structure Resolution (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine) where
  field : Name
  selection : Selection
  verdict : Verdict
  evidence : ∃ registry cmd target scope uses,
    ctx.registry = some registry ∧ single r.body = some cmd ∧ plain r cmd = true ∧
    target? cmd = some target ∧ target.alias = some r.name ∧
    SourceValid p cat (parameters r) [] (some (.table target.table target.alias [] target.schema)) scope uses ∧
    selection? r.name field registry cat target scope = some selection ∧
    (representative r field selection == r) = false ∧ Checked p cat ctx r cmd field selection verdict

private def analyze? (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine)
    (cmd : WithBody) (field : Name) (sel : Selection) (fuel : Nat) :
    Option {v // Checked p cat ctx r cmd field sel v} := do
  match result : RoutineContract.check p cat (representative r field sel) fuel ctx with
  | .ok valid => return ⟨.valid,.valid valid.down⟩
  | .error (.invalid d) =>
    if fallback : sel = .fallback then
      if col : d.code = "column_binding" then return ⟨.missing,.missing fallback result col⟩
    none
  | .error (.unsupported d) =>
    guard (d.code == "routine_return")
    match wrong : integerReturn? r cmd field sel with
    | none => none
    | some actual =>
      let ok ← (RoutineContract.check p cat {representative r field sel with result := .scalar actual} fuel ctx).toOption
      if stored : routineType actual = some (.catalogAtom .regtype) then
        return ⟨.valid,.assignment wrong stored ok.down⟩
      else return ⟨.wrongResult,.wrongResult wrong stored ok.down⟩
  | _ => none

def resolve? (p : Profile) (cat : Catalog) (ctx : PLpgSQL.Caller) (r : Routine) (fuel : Nat) :
    Option (Resolution p cat ctx r) := do
  match supplied : ctx.registry, one : single r.body with
  | some reg, some cmd =>
    if allowed : plain r cmd then
      match shape : target? cmd with
      | none => none
      | some t =>
        if collision : t.alias = some r.name then
          let src ← (checkTargetScope fuel p cat (parameters r) t.table t.alias t.schema).toOption
          for field in (reg.definitions.map Routine.name ++ stock.map Prod.fst).eraseDups do
            if representative r field .fallback != r then
              match found : selection? r.name field reg cat t src.scope with
              | none => pure ()
              | some sel =>
                if differs : (representative r field sel == r) = false then
                  let v ← analyze? p cat ctx r cmd field sel fuel
                  return ⟨field,sel,v.val,reg,cmd,t,_,_,supplied,one,allowed,shape,collision,
                    src.valid,found,differs,v.property⟩
    none
  | _,_ => none

/-- The overload path cannot displace a real column. This applies even
when a public function has an exact signature on the table's row type. -/
theorem columnPrecedesFunction {scope : Scope} (present : scope.output.any (·.name == field) = true) :
    selection? owner field reg cat target scope = none := by
  simp [selection?, present, guard]

/-- A bare name never invokes a whole-row function through this rule. -/
theorem unqualifiedPreserved :
    abstractField owner field sel (.column none n) = .column none n := rfl

end SQLean.RoutineContract.AliasProjection
