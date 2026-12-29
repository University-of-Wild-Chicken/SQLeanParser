import SQLean.SelectContract.Spec
import SQLean.SelectContract.LiteralInput
import SQLean.IndexContract.Lookup
import SQLean.TableNamespace

/-! Resolve positional calls to catalog declarations, distinguishing a
polymorphic type parameter from its array, range and multirange witnesses.
The projected catalog is a premise of each conditional decision. -/
namespace SQLean.SelectContract.CallResolution
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-call-resolution-v0.1"
def conditions := [
  "PostgreSQL 16.15 using pg_catalog then public, with stock types, casts, operators, collations and input syntax. Named public types and their array, domain and range relationships must match the resolution catalog.",
  "Each reported function must resolve to its specified schema and declaration with the reported argument, default, variadic, result and set modes. No competing overloads, shadowing or concurrent catalog changes.",
  "For a refused request the displayed candidate list must be complete for that name. No additional declarations, type-name conversions or field interpretations are available.",
  "These are conditional analysis results. Function bodies, default expression evaluation, domain constraints at execution, privileges, cardinality, runtime type input and data-dependent errors are external."]

structure Signature where
  namespaceName : Name
  name : Name
  inputs : List Name
  result : Name
  many : Bool
  defaults : Nat
  variadic : Name
  deriving DecidableEq, Repr

/-- Catalog names from the paired pg_proc signature inventory. -/
def inventory : List Signature := [
  ⟨"pg_catalog","int4multirange",[],"int4multirange",false,0,""⟩,
  ⟨"pg_catalog","int4multirange",["_int4range"],"int4multirange",false,0,"int4range"⟩,
  ⟨"pg_catalog","int4multirange",["int4range"],"int4multirange",false,0,""⟩,
  ⟨"pg_catalog","int4range",["int4", "int4"],"int4range",false,0,""⟩,
  ⟨"pg_catalog","int4range",["int4", "int4", "text"],"int4range",false,0,""⟩,
  ⟨"pg_catalog","jsonb_pretty",["jsonb"],"text",false,0,""⟩,
  ⟨"pg_catalog","multirange",["anyrange"],"anymultirange",false,0,""⟩,
  ⟨"pg_catalog","nummultirange",[],"nummultirange",false,0,""⟩,
  ⟨"pg_catalog","nummultirange",["_numrange"],"nummultirange",false,0,"numrange"⟩,
  ⟨"pg_catalog","nummultirange",["numrange"],"nummultirange",false,0,""⟩,
  ⟨"pg_catalog","numrange",["numeric", "numeric"],"numrange",false,0,""⟩,
  ⟨"pg_catalog","numrange",["numeric", "numeric", "text"],"numrange",false,0,""⟩,
  ⟨"pg_catalog","pg_typeof",["any"],"regtype",false,0,""⟩,
  ⟨"pg_catalog","point",["float8", "float8"],"point",false,0,""⟩,
  ⟨"pg_catalog","quote_literal",["anyelement"],"text",false,0,""⟩,
  ⟨"pg_catalog","repeat",["text", "int4"],"text",false,0,""⟩,
  ⟨"pg_catalog","sepgsql_getcon",[],"text",false,0,""⟩,
  ⟨"pg_catalog","sepgsql_setcon",["text"],"bool",false,0,""⟩,
  ⟨"pg_catalog","substr",["text", "int4", "int4"],"text",false,0,""⟩,
  ⟨"pg_catalog","to_date",["text", "text"],"date",false,0,""⟩,
  ⟨"pg_catalog","unnest",["anymultirange"],"anyrange",true,0,""⟩,
  ⟨"public","anyarray_anymultirange_func",["anyarray", "anymultirange"],"anyelement",false,0,""⟩,
  ⟨"public","anyarray_anyrange_func",["anyarray", "anyrange"],"anyelement",false,0,""⟩,
  ⟨"public","anycompatiblearray_anycompatiblemultirange_func",["anycompatiblearray", "anycompatiblemultirange"],"anycompatible",false,0,""⟩,
  ⟨"public","anycompatiblearray_anycompatiblerange_func",["anycompatiblearray", "anycompatiblerange"],"anycompatible",false,0,""⟩,
  ⟨"public","anycompatiblerange_anycompatiblemultirange_func",["anycompatiblerange", "anycompatiblemultirange"],"anycompatible",false,0,""⟩,
  ⟨"public","array_elem_check",["int4"],"int4",false,0,""⟩,
  ⟨"public","array_elem_check",["numeric"],"numeric",false,0,""⟩,
  ⟨"public","array_to_set",["anyarray"],"record",true,0,""⟩,
  ⟨"public","arraymultirange",[],"arraymultirange",false,0,""⟩,
  ⟨"public","arraymultirange",["_arrayrange"],"arraymultirange",false,0,"arrayrange"⟩,
  ⟨"public","arraymultirange",["arrayrange"],"arraymultirange",false,0,""⟩,
  ⟨"public","arrayrange",["_int4", "_int4"],"arrayrange",false,0,""⟩,
  ⟨"public","arrayrange",["_int4", "_int4", "text"],"arrayrange",false,0,""⟩,
  ⟨"public","compos",[],"int4",false,0,""⟩,
  ⟨"public","composrec",[],"record",false,0,""⟩,
  ⟨"public","connection_parameters",[],"text",false,0,""⟩,
  ⟨"public","constant_refcursor",[],"refcursor",false,0,""⟩,
  ⟨"public","current_function",["text"],"regprocedure",false,0,""⟩,
  ⟨"public","dblink_exec",["text"],"text",false,0,""⟩,
  ⟨"public","dblink_exec",["text", "bool"],"text",false,0,""⟩,
  ⟨"public","dblink_exec",["text", "text"],"text",false,0,""⟩,
  ⟨"public","dblink_exec",["text", "text", "bool"],"text",false,0,""⟩,
  ⟨"public","dfunc",["anyelement", "anyelement", "bool"],"anyelement",false,2,""⟩,
  ⟨"public","dfunc",["int4", "int4", "int4", "int4"],"int4",false,4,""⟩,
  ⟨"public","dfunc",["text"],"text",false,0,""⟩,
  ⟨"public","digest",["bytea", "text"],"bytea",false,0,""⟩,
  ⟨"public","digest",["text", "text"],"bytea",false,0,""⟩,
  ⟨"public","dom_check",["int4"],"di",false,0,""⟩,
  ⟨"public","doubledecrement",["pos_int"],"pos_int",false,0,""⟩,
  ⟨"public","dup",["anycompatible", "anycompatiblearray"],"record",false,0,""⟩,
  ⟨"public","dup",["anyelement"],"anyelement",false,0,""⟩,
  ⟨"public","encrypt",["bytea", "bytea", "text"],"bytea",false,0,""⟩,
  ⟨"public","exc_using",["int4"],"void",false,0,""⟩,
  ⟨"public","exc_using",["int4", "text"],"int4",false,0,""⟩,
  ⟨"public","execute_into_test",["varchar"],"record",false,0,""⟩,
  ⟨"public","explain_analyze_inc_sort_nodes_without_memory",["text"],"jsonb",false,0,""⟩,
  ⟨"public","explain_analyze_without_memory",["text"],"text",true,0,""⟩,
  ⟨"public","explain_filter_to_json",["text"],"jsonb",false,0,""⟩,
  ⟨"public","f1",[],"int4",false,0,""⟩,
  ⟨"public","f1",["anycompatible", "anycompatible"],"anycompatiblearray",false,0,""⟩,
  ⟨"public","f1",["anycompatiblerange", "anycompatible", "anycompatible"],"anycompatiblearray",false,0,""⟩,
  ⟨"public","f1",["anycompatiblerange", "anycompatiblearray"],"anycompatiblerange",false,0,""⟩,
  ⟨"public","f1",["anyelement"],"anyelement",false,0,""⟩,
  ⟨"public","float8multirange",[],"float8multirange",false,0,""⟩,
  ⟨"public","float8multirange",["_float8range"],"float8multirange",false,0,"float8range"⟩,
  ⟨"public","float8multirange",["float8range"],"float8multirange",false,0,""⟩,
  ⟨"public","float8range",["float8", "float8"],"float8range",false,0,""⟩,
  ⟨"public","float8range",["float8", "float8", "text"],"float8range",false,0,""⟩,
  ⟨"public","foreach_test",["anyarray"],"void",false,0,""⟩,
  ⟨"public","formarray",["anyelement", "anyarray"],"anyarray",false,0,"anyelement"⟩,
  ⟨"public","gen_salt",["text"],"text",false,0,""⟩,
  ⟨"public","gen_salt",["text", "int4"],"text",false,0,""⟩,
  ⟨"public","hmac",["bytea", "bytea", "text"],"bytea",false,0,""⟩,
  ⟨"public","hmac",["text", "text", "text"],"bytea",false,0,""⟩,
  ⟨"public","hstore",["_text", "_text"],"hstore",false,0,""⟩,
  ⟨"public","hstore",["text", "text"],"hstore",false,0,""⟩,
  ⟨"public","insert_tt2",["text", "text"],"int4",true,0,""⟩,
  ⟨"public","intr",["int4", "int4"],"intr",false,0,""⟩,
  ⟨"public","intr",["int4", "int4", "text"],"intr",false,0,""⟩,
  ⟨"public","intr_multirange",[],"intr_multirange",false,0,""⟩,
  ⟨"public","intr_multirange",["_intr"],"intr_multirange",false,0,"intr"⟩,
  ⟨"public","intr_multirange",["intr"],"intr_multirange",false,0,""⟩,
  ⟨"public","merge_func",[],"int4",false,0,""⟩,
  ⟨"public","merge_func",["int4", "int4"],"int4",false,0,""⟩,
  ⟨"public","mr_polymorphic",["anyrange"],"anymultirange",false,0,""⟩,
  ⟨"public","multirangetypes_sql",["anymultirange", "anyarray"],"anyelement",false,0,""⟩,
  ⟨"public","myleast",["anyarray"],"anyelement",false,0,"anyelement"⟩,
  ⟨"public","nonsimple_expr_test",[],"int4",false,0,""⟩,
  ⟨"public","pleast",["_numeric"],"numeric",false,0,"numeric"⟩,
  ⟨"public","polyf",["anycompatible", "anycompatible"],"anycompatiblearray",false,0,""⟩,
  ⟨"public","polyf",["anycompatiblemultirange", "anycompatible", "anycompatible"],"anycompatiblearray",false,0,""⟩,
  ⟨"public","polyf",["anycompatiblemultirange", "anycompatiblearray"],"anycompatiblemultirange",false,0,""⟩,
  ⟨"public","polyf",["anycompatiblerange", "anycompatible", "anycompatible"],"anycompatiblearray",false,0,""⟩,
  ⟨"public","polyf",["anycompatiblerange", "anycompatiblearray"],"anycompatiblerange",false,0,""⟩,
  ⟨"public","polyf",["anyelement"],"anyelement",false,0,""⟩,
  ⟨"public","range_add_bounds",["anymultirange"],"anyelement",false,0,""⟩,
  ⟨"public","range_add_bounds",["anyrange"],"anyelement",false,0,""⟩,
  ⟨"public","rangetypes_sql",["anyrange", "anyarray"],"anyelement",false,0,""⟩,
  ⟨"public","refcursor_test1",["refcursor"],"refcursor",false,0,""⟩,
  ⟨"public","return_unnamed_refcursor",[],"refcursor",false,0,""⟩,
  ⟨"public","rngfunc",["int4"],"int4",false,0,""⟩,
  ⟨"public","rngfuncbar",[],"text",true,0,""⟩,
  ⟨"public","shadowtest",["int4"],"bool",false,0,""⟩,
  ⟨"public","test2",[],"hstore",false,0,""⟩,
  ⟨"public","test2",["int4", "text"],"hstore",false,0,""⟩,
  ⟨"public","test2dom",["text"],"hstore_foo",false,0,""⟩,
  ⟨"public","testoa",["int4", "int4", "int4"],"orderedarray",false,0,""⟩,
  ⟨"public","testrngfunc",[],"record",false,0,""⟩,
  ⟨"public","textmultirange",[],"textmultirange",false,0,""⟩,
  ⟨"public","textmultirange",["_textrange"],"textmultirange",false,0,"textrange"⟩,
  ⟨"public","textmultirange",["textrange"],"textmultirange",false,0,""⟩,
  ⟨"public","textmultirange1",[],"textmultirange1",false,0,""⟩,
  ⟨"public","textmultirange1",["_textrange1"],"textmultirange1",false,0,"textrange1"⟩,
  ⟨"public","textmultirange1",["textrange1"],"textmultirange1",false,0,""⟩,
  ⟨"public","textrange",["text", "text"],"textrange",false,0,""⟩,
  ⟨"public","textrange",["text", "text", "text"],"textrange",false,0,""⟩,
  ⟨"public","textrange1",["text", "text"],"textrange1",false,0,""⟩,
  ⟨"public","textrange1",["text", "text", "text"],"textrange1",false,0,""⟩,
  ⟨"public","textrange2",["text", "text"],"textrange2",false,0,""⟩,
  ⟨"public","textrange2",["text", "text", "text"],"textrange2",false,0,""⟩,
  ⟨"public","use_refcursor",["refcursor"],"int4",false,0,""⟩,
  ⟨"public","vari",["_int4"],"void",false,0,"int4"⟩,
  ⟨"public","whoami",[],"text",false,0,""⟩]

structure RangeFamily where
  item : Name
  range : Name
  multi : Name
  deriving DecidableEq, Repr

def families : List RangeFamily := [
  ⟨"int4","int4range","int4multirange"⟩,
  ⟨"numeric","numrange","nummultirange"⟩,
  ⟨"float8","float8range","float8multirange"⟩,
  ⟨"text","textrange","textmultirange"⟩,
  ⟨"text","textrange1","textmultirange1"⟩,
  ⟨"text","textrange2","textmultirange2"⟩,
  ⟨"_int4","arrayrange","arraymultirange"⟩,
  ⟨"int4","intr","intr_multirange"⟩]

def base : Name → Name
  | "di" | "pos_int" => "int4"
  | "orderedarray" => "_int4"
  | "hstore_foo" => "hstore"
  | other => other

def numericRank : Name → Option Nat
  | "int2" => some 0 | "int4" => some 1 | "int8" => some 2
  | "numeric" => some 3 | "float4" => some 4 | "float8" => some 5
  | _ => none

def common (a b : Name) : Option Name := do
  if a == b then return a
  if a == "unknown" then return b
  if b == "unknown" then return a
  let x ← numericRank a
  let y ← numericRank b
  return if x ≤ y then b else a

def arrayOf (n : Name) : Option Name := do
  guard (["text","int2","int4","int8","numeric","float4","float8","point","bool"].contains n)
  return "_" ++ n

def elementOf (n : Name) : Option Name := do
  guard (n.startsWith "_")
  return (n.drop 1).toString

structure Actual where
  type : Name
  raw : Option String := none
  deriving DecidableEq, Repr

def accepts (v : Actual) (ty : Name) : Bool := Id.run do
  if v.type == "unknown" then
    let some raw := v.raw | return true
    let t : ScalarType ← match base ty with
      | "text" | "refcursor" | "varchar" => pure .text
      | "int2" => pure .smallInt
      | "int4" => pure .int32
      | "int8" => pure .int64
      | "numeric" => pure (.numeric [])
      | "bytea" => pure .bytea
      | "bool" => pure .bool
      | "float8" => pure .doublePrecision
      | "date" => pure .date
      | "_text" => pure (.array .text)
      | _ => return false
    return LiteralInput.classify t raw == .accepted
  let a := base v.type
  let b := base ty
  if a == b || (a == "text" && b == "varchar") ||
      (a == "varchar" && b == "text") then return true
  if let some x := elementOf a then
    if let some y := elementOf b then return common x y == some y
  return common a b == some b

structure Substitution where
  item : Name := "unknown"
  family : Option RangeFamily := none
  deriving DecidableEq, Repr

def decompose (expected actual : Name) : Option Substitution := do
  match expected with
  | "anyelement" | "anycompatible" => return ⟨actual,none⟩
  | "anyarray" | "anycompatiblearray" => return ⟨← elementOf actual,none⟩
  | "anyrange" | "anycompatiblerange" =>
    let r ← families.find? (·.range == actual)
    return ⟨r.item,some r⟩
  | "anymultirange" | "anycompatiblemultirange" =>
    let r ← families.find? (·.multi == actual)
    return ⟨r.item,some r⟩
  | _ => return {}

def constrain (s : Substitution) (pair : Actual × Name) : Option Substitution := do
  let (v, formal) := pair
  if v.type == "unknown" then return s
  let next ← decompose formal v.type
  if next.item == "unknown" then return s
  let t ← common s.item next.item
  guard (formal.startsWith "anycompatible" || s.item == "unknown" || s.item == next.item)
  let family := s.family.or next.family
  guard (family.all (fun f => f.item == t && next.family.all (· == f)))
  return ⟨t,family⟩

def substitute (s : Substitution) (n : Name) : Option Name := do
  match n with
  | "anyelement" | "anycompatible" =>
    guard (s.item != "unknown")
    return s.item
  | "anyarray" | "anycompatiblearray" => arrayOf s.item
  | "anyrange" | "anycompatiblerange" => return (← s.family).range
  | "anymultirange" | "anycompatiblemultirange" => return (← s.family).multi
  | _ => return n

def Signature.expand (f : Signature) (n : Nat) : Option (List Name) := do
  if f.variadic.isEmpty then
    guard (n ≤ f.inputs.length && f.inputs.length ≤ n + f.defaults)
    return f.inputs.take n
  guard (f.inputs.length ≤ n && n ≤ 100)
  return f.inputs.dropLast ++ List.replicate (n + 1 - f.inputs.length) f.variadic

structure Choice where
  declaration : Signature
  specialization : Substitution
  instantiated : List Name
  result : Name
  score : Nat
  deriving DecidableEq, Repr

structure Request where
  name : Name
  args : List Actual
  deriving DecidableEq, Repr

def Request.tryCandidate (r : Request) (f : Signature) : Option Choice := do
  guard (r.name == f.name)
  let params ← f.expand r.args.length
  let s ← (r.args.zip params).foldlM constrain {}
  -- The expanded anyelement tail must admit the variadic array used by
  -- PostgreSQL, even if the result uses only the scalar element.
  guard (f.variadic != "anyelement" || (arrayOf s.item).isSome)
  let concrete ← (r.args.zip params).mapM fun (a,t) => do
    if t == "any" then
      guard (a.type != "unknown")
      return a.type
    substitute s t
  let exacts := ((r.args.zip params).filter (fun (v,t) => v.type == t)).length
  let strings := ((r.args.zip params).filter (fun (v,t) => v.type == "unknown" && t == "text")).length
  -- The maximum supplied arity is 100. Compare the number of exact
  -- matches first, then text preferences, then non-variadic mode.
  let score := 202 * exacts + 2 * strings + (if f.variadic.isEmpty then 1 else 0)
  return ⟨f,s,concrete,← substitute s f.result,score⟩

def Choice.acceptsAll (b : Choice) (r : Request) : Bool :=
  r.args.length == b.instantiated.length &&
  (r.args.zip b.instantiated).all (fun (v,t) => accepts v t)

def Request.eligible (r : Request) : List Choice :=
  (inventory.filterMap r.tryCandidate).filter fun x => x.acceptsAll r

def Request.preferred (r : Request) : List Choice :=
  let all := r.eligible
  all.filter fun x => all.all (fun y => y.score ≤ x.score)

structure Site where
  request : Request
  chosen : Choice
  unique : request.preferred = [chosen]

theorem Site.optimal (s : Site) :
    s.chosen ∈ s.request.eligible ∧
    ∀ other ∈ s.request.eligible, other.score ≤ s.chosen.score := by
  have h : s.chosen ∈ s.request.preferred := by rw [s.unique]; simp
  simpa only [Request.preferred,List.mem_filter,List.all_eq_true,decide_eq_true_eq] using h

theorem Site.inputs (s : Site) :
    (∃ f ∈ inventory, s.request.tryCandidate f = some s.chosen) ∧
    s.request.args.length = s.chosen.instantiated.length ∧
    ∀ (i : Nat) v, s.request.args[i]? = some v →
      ∃ t, s.chosen.instantiated[i]? = some t ∧ accepts v t = true := by
  have h := s.optimal.1
  simp only [Request.eligible,List.mem_filter,List.mem_filterMap,Choice.acceptsAll,
    Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro i v atV
  have lt : i < s.chosen.instantiated.length := h.2.1 ▸ (List.getElem?_eq_some_iff.mp atV).choose
  have get := List.getElem?_eq_getElem lt
  exact ⟨_,get,h.2.2 (v,s.chosen.instantiated[i])
    (List.mem_of_getElem? (i:=i) (List.getElem?_zip_eq_some.mpr ⟨atV,get⟩))⟩

theorem Site.uniqueChoice (a b : Site) (h : a.request = b.request) :
    a.chosen = b.chosen := by
  have one := a.unique
  rw [h,b.unique] at one
  exact (List.cons.inj one).1.symm

structure Term where
  value : Actual
  sites : List Site := []

def Term.scalar (t : Term) := t.sites.all (fun x => !x.chosen.declaration.many)

def invoke (name : Name) (args : List Term) : Option Term := do
  guard (args.all Term.scalar)
  let request := Request.mk name (args.map Term.value)
  guard (!(args.length > 1 && args.all (·.value.type == "unknown") &&
    inventory.any (fun f => f.name == name && f.inputs.any (·.startsWith "any"))))
  match eq : request.preferred with
  | [b] =>
    return ⟨⟨b.result,none⟩,args.flatMap Term.sites ++ [⟨request,b,eq⟩]⟩
  | _ => none

def arrayType (items : List Term) : Option Name := do
  guard (!items.isEmpty && items.all Term.scalar)
  let xs := items.map Term.value
  if xs.all (·.type == "_int4") then return "_int4"
  let ty ← xs.foldlM (fun t x => common t x.type) "unknown"
  let item := if ty == "unknown" then "text" else ty
  guard (xs.all (fun v => accepts v item))
  arrayOf item

def castTarget (ty : DataType) : Option Name := do
  guard ty.modifiers.isEmpty
  match concreteType ty with
  | some .int32 => return "int4"
  | some .int64 => return "int8"
  | some .smallInt => return "int2"
  | some .text => return "text"
  | some .real => return "float4"
  | some .doublePrecision => return "float8"
  | some (.array .text) => return "_text"
  | _ => none

def typed (s : Name) : Term := ⟨⟨s,none⟩,[]⟩

def expression : Nat → Advanced.Expr → Option Term
  | 0, _ => none
  | fuel+1,e => do
    match e with
    | .literal (.int n) => guard (n ≤ 2147483647); return typed "int4"
    | .literal (.bool _) => return typed "bool"
    | .decimal n =>
      guard (n.length < 64 && decimalLexeme n && !n.toLower.contains 'e')
      return typed "numeric"
    | .literal (.text raw) => return ⟨⟨"unknown",some raw⟩,[]⟩
    | .null => return typed "unknown"
    | .array items =>
      let terms ← items.mapM (expression fuel)
      return ⟨⟨← arrayType terms,none⟩,terms.flatMap Term.sites⟩
    | .unary op arg =>
      let t ← expression fuel arg
      guard (op != .not && t.sites.isEmpty && ["int4","numeric"].contains t.value.type)
      return t
    | .cast arg ty =>
      let t ← expression fuel arg
      let target ← castTarget ty
      guard (t.sites.isEmpty && (accepts t.value target ||
        (target == "int2" && (match arg with
          | .literal (.int n) => n < 32768
          | _ => false))))
      return typed target
    | .call [name] args => invoke name (← args.mapM (expression fuel))
    | .containment x y containedBy =>
      let a ← expression fuel x
      let b ← expression fuel y
      let (element,container) := if containedBy then (a,b) else (b,a)
      guard (a.scalar && b.scalar && families.any (fun f => f.item == element.value.type &&
        (f.range == container.value.type || f.multi == container.value.type)))
      return ⟨⟨"bool",none⟩,a.sites ++ b.sites⟩
    | _ => none

structure Column where
  name : Name
  result : Name
  deriving DecidableEq, Repr

def project : Advanced.SelectItem → Option (Column × List Site)
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    let term ← expression 64 e
    guard (!term.sites.isEmpty)
    return (⟨outputName e alias,term.value.type⟩,term.sites)
  | _ => none

structure Plan where
  columns : List Column
  sites : List Site

def prepare : Advanced.Query → Option Plan
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],limit,none,[],false⟩ => do
    guard (limit.all (fun e => match e with
      | .literal (.int n) => n ≤ 2147483647
      | _ => false))
    guard (!items.isEmpty && items.length ≤ 1664)
    let terms ← items.mapM project
    return ⟨terms.map Prod.fst,terms.flatMap Prod.snd⟩
  | _ => none

abbrev Resolver := Request → Option Choice

def Matches (resolve : Resolver) (p : Plan) : Prop :=
  ∀ s ∈ p.sites, resolve s.request = some s.chosen

def Analyzed (resolve : Resolver) (q : Advanced.Query) (cols : List Column) : Prop :=
  ∃ p, prepare q = some p ∧ p.columns = cols ∧ Matches resolve p

def reference (r : Request) : Option Choice :=
  match r.preferred with
  | [b] => some b
  | _ => none

theorem reference_matches (p : Plan) : Matches reference p := by
  intro s _
  simp [reference,s.unique]

def compact (src : String) : Bool :=
  IndexContract.Lookup.compact src && (decodeCatalogJson src).toOption == some []

structure Certificate (src : String) (q : Advanced.Query) where
  empty : compact src = true
  plan : Plan
  prepared : prepare q = some plan

theorem analysis_iff (c : Certificate src q) :
    Analyzed resolve q cols ↔ c.plan.columns = cols ∧ Matches resolve c.plan := by
  constructor
  · rintro ⟨p,h,columns,matchesAll⟩
    cases Option.some.inj (h.symm.trans c.prepared)
    exact ⟨columns,matchesAll⟩
  · exact fun ⟨columns,ok⟩ => ⟨c.plan,c.prepared,columns,ok⟩

theorem failedBinding (c : Certificate src q) (site : u ∈ c.plan.sites)
    (wrong : resolve u.request ≠ some u.chosen) : ¬ Analyzed resolve q cols := by
  intro valid
  exact wrong (((analysis_iff c).mp valid).2 u site)


/-- Only a single closed outer request may be refuted. All nested
expressions have already supplied their concrete instantiated types. -/
structure Root where
  request : Request
  children : List Site

def root? : Advanced.Query → Option Root
  | ⟨.select ⟨[.expression (.call [n] args) alias],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => do
    guard (alias.all TableNamespace.idOK)
    let terms ← args.mapM (expression 63)
    guard (terms.all Term.scalar && terms.length ≤ 100)
    return ⟨⟨n,terms.map Term.value⟩,terms.flatMap Term.sites⟩
  | _ => none

def Request.declarations (r : Request) := inventory.filter (·.name == r.name)

def contradicts (r : Request) (f : Signature) : Bool :=
  match f.expand r.args.length with
  | none => true
  | some params =>
    -- Two raw anycompatible inputs may share an array supertype.
    -- Scalar numeric promotion alone cannot exclude that possibility.
    !(params == ["anycompatible","anycompatible"] &&
      r.args.all (·.type.startsWith "_")) &&
    ((r.args.zip params).foldlM constrain {}).isNone

def Request.failure? (r : Request) : Option String := do
  let declarations := r.declarations
  guard (!declarations.isEmpty && declarations.all (fun f =>
    f.namespaceName == "public" && f.defaults == 0 && f.inputs.all (·.startsWith "any")))
  if r.args.map Actual.type == ["unknown"] then
    let [one] := declarations.filter (fun f => (f.expand 1).isSome) | none
    guard (one.inputs == ["anyelement"] && one.variadic.isEmpty)
    return "42804"
  guard (r.args.all (fun a => ["int4","numeric","text","_int4","_numeric",
    "int4range","numrange","int4multirange","nummultirange"].contains a.type))
  guard (declarations.all (contradicts r))
  return "42883"

structure Failure (src : String) (q : Advanced.Query) where
  empty : compact src = true
  root : Root
  reached : root? q = some root
  state : String
  reason : root.request.failure? = some state
  impossible : root.request.eligible = []
  stopped : prepare q = none

theorem Failure.noInstantiation (failure : Failure src q)
    (member : f ∈ inventory) (instantiated : failure.root.request.tryCandidate f = some b) :
    b.acceptsAll failure.root.request ≠ true := by
  intro acceptsAll
  have h : b ∈ failure.root.request.eligible := List.mem_filter.mpr
    ⟨List.mem_filterMap.mpr ⟨f,member,instantiated⟩,acceptsAll⟩
  rw [failure.impossible] at h
  simp at h

theorem Failure.noSite (failure : Failure src q) (s : Site) :
    s.request ≠ failure.root.request := by
  intro h
  have selected := s.optimal.1
  rw [h,failure.impossible] at selected
  simp at selected

theorem Failure.excludes (failure : Failure src q) : ¬ Analyzed resolve q cols := by
  rintro ⟨_,h,_⟩
  rw [failure.stopped] at h
  contradiction

inductive Result (src : String) (q : Advanced.Query) where
  | valid (cert : Certificate src q)
  | invalid (cert : Failure src q)

def check? (src : String) (q : Advanced.Query) : Option (Result src q) := do
  if empty : compact src then
    match h : prepare q with
    | some p => return .valid ⟨empty,p,h⟩
    | none =>
      match reached : root? q with
      | none => none
      | some root =>
        match reason : root.request.failure? with
        | none => none
        | some state =>
          match impossible : root.request.eligible with
          | [] => return .invalid ⟨empty,root,reached,state,reason,impossible,h⟩
          | _ => none
  else none

def Result.issue : Result src q → Option String
  | .valid _ => none
  | .invalid c => some c.state

def label : Name → Name
  | "int4" => "int32" | "int8" => "bigint" | "int2" => "smallint"
  | "float4" => "real" | "float8" => "double precision"
  | "_int4" => "int32[]" | "_int8" => "bigint[]" | "_int2" => "smallint[]"
  | "_float4" => "real[]" | "_float8" => "double precision[]"
  | "_numeric" => "numeric[]" | "_text" => "text[]" | "_point" => "point[]" | "_bool" => "bool[]"
  | n => if ["int4range","int4multirange","numrange","nummultirange"].contains n then n
    else if ["pos_int","di","hstore_foo","orderedarray","hstore"].contains n ||
      families.any (fun r => r.range == n || r.multi == n) then "public." ++ n else n

def Certificate.columns (c : Certificate src q) :=
  c.plan.columns.map fun col => Json.mkObj [("name",toJson col.name),
    ("type",toJson (label col.result)),("nullable",toJson true)]

def Certificate.collations (c : Certificate src q) : List (Option String) :=
  c.plan.columns.map fun col =>
    if ["text","_text","varchar"].contains col.result then some "default" else none

private def Site.json (s : Site) :=
  let b := s.chosen
  let f := b.declaration
  Json.mkObj [("schema",toJson f.namespaceName),("name",toJson f.name),
    ("actual",toJson (s.request.args.map Actual.type)),("arguments",toJson f.inputs),
    ("instantiated",toJson b.instantiated),("defaults",toJson f.defaults),
    ("variadic",toJson f.variadic),("declaredResult",toJson f.result),
    ("result",toJson b.result),("returnsSet",toJson f.many)]

def Certificate.json (c : Certificate src q) : Json :=
  Json.mkObj [("kind","select-call-resolution"),("status","valid"),
    ("bindings",toJson (c.plan.sites.map Site.json)),("conditions",toJson conditions)]


def Result.columns : Result src q → List Json
  | .valid c => c.columns
  | .invalid _ => []

def Result.collations : Result src q → List (Option String)
  | .valid c => c.collations
  | .invalid _ => []

private def signatureJson (f : Signature) :=
  Json.mkObj [("schema",toJson f.namespaceName),("name",toJson f.name),
    ("arguments",toJson f.inputs),("defaults",toJson f.defaults),("variadic",toJson f.variadic),
    ("declaredResult",toJson f.result),("returnsSet",toJson f.many)]

def Result.json : Result src q → Json
  | .valid c => c.json
  | .invalid c =>
    let r := c.root.request
    Json.mkObj [("kind","select-call-resolution"),("status","invalid"),
      ("bindings",toJson (c.root.children.map Site.json)),("conditions",toJson conditions),
      ("unresolved",Json.mkObj [("name",toJson r.name),("actual",toJson (r.args.map Actual.type)),
        ("candidates",toJson (r.declarations.map signatureJson)),("sqlstate",toJson c.state)])]

end SQLean.SelectContract.CallResolution
