import SQLean.SelectContract.CallResolution

/-! Bind mixed positional and named arguments, then instantiate polymorphic
parameters. The catalog is a premise of the result, including which version
of the regression declarations is visible. -/
namespace SQLean.SelectContract.CallBindings
open Advanced
open Lean (Json toJson)
open CallResolution (Actual)

def profileName := "sqlean-pg16-call-bindings-v0.1"

def conditions := [
  "PostgreSQL 16.15 stock operators, coercions, collations, type input and pg_catalog before public. The reported routine and type declarations, including names, defaults and OUT columns, must be visible without shadowing or additional competing interpretations.",
  "Use the indicated scalar or table-returning dfunc catalog. Unqualified routine lookup skips temporary schemas. The regclass error assumes the indicated relation is absent, including temporary relations.",
  "The cube, earthdistance, hstore and pageinspect signatures and user-defined types match the profile. Explicit text collations must exist. No function body, data, default evaluation, permissions, domain check or runtime result is certified."]

abbrev Field := Name × Name

structure Signature where
  schema : Name
  name : Name
  inputs : List Field
  defaults : Nat
  result : Name
  many : Bool
  kind : Name
  outputs : List Field
  deriving DecidableEq, Repr

/-- The test compares these declarations against pg_proc, including mode
separation for functions with both IN and OUT names. -/
def inventory : List Signature := [
  ⟨"alter2","plus1",[("","int4")],0,"int4",false,"f",[]⟩,
  ⟨"pg_catalog","abs",[("","float8")],0,"float8",false,"f",[]⟩,
  ⟨"pg_catalog","array_append",[("","anycompatiblearray"),("","anycompatible")],0,"anycompatiblearray",false,"f",[]⟩,
  ⟨"pg_catalog","jsonb_pretty",[("","jsonb")],0,"text",false,"f",[]⟩,
  ⟨"pg_catalog","pg_column_size",[("","any")],0,"int4",false,"f",[]⟩,
  ⟨"pg_temp","whoami",[],0,"text",false,"f",[]⟩,
  ⟨"public","aggfns",[("","int4"),("","int4"),("","text")],0,"_aggtype",false,"a",[]⟩,
  ⟨"public","aggfstr",[("","int4"),("","int4"),("","text")],0,"_aggtype",false,"a",[]⟩,
  ⟨"public","akeys",[("","hstore")],0,"_text",false,"f",[]⟩,
  ⟨"public","array_larger_accum",[("","anyarray")],0,"anyarray",false,"a",[]⟩,
  ⟨"public","avals",[("","hstore")],0,"_text",false,"f",[]⟩,
  ⟨"public","casttestfunc",[("","casttesttype")],0,"int4",false,"f",[]⟩,
  ⟨"public","cube",[("","_float8"),("","_float8")],0,"cube",false,"f",[]⟩,
  ⟨"public","cube",[("","_float8")],0,"cube",false,"f",[]⟩,
  ⟨"public","cube",[("","cube"),("","float8"),("","float8")],0,"cube",false,"f",[]⟩,
  ⟨"public","cube",[("","cube"),("","float8")],0,"cube",false,"f",[]⟩,
  ⟨"public","cube",[("","float8"),("","float8")],0,"cube",false,"f",[]⟩,
  ⟨"public","cube",[("","float8")],0,"cube",false,"f",[]⟩,
  ⟨"public","cube_distance",[("","cube"),("","cube")],0,"float8",false,"f",[]⟩,
  ⟨"public","cube_subset",[("","cube"),("","_int4")],0,"cube",false,"f",[]⟩,
  ⟨"public","dep_req2",[],0,"text",false,"f",[]⟩,
  ⟨"public","dep_req3",[],0,"text",false,"f",[]⟩,
  ⟨"public","dep_req3b",[],0,"text",false,"f",[]⟩,
  ⟨"public","dfunc",[("a","anyelement"),("b","anyelement"),("flag","bool")],2,"anyelement",false,"f",[]⟩,
  ⟨"public","double_append",[("","anyarray"),("","anyelement")],0,"anyarray",true,"f",[]⟩,
  ⟨"public","earth",[],0,"float8",false,"f",[]⟩,
  ⟨"public","eatarray",[("x","_float4")],0,"_float4",false,"f",[]⟩,
  ⟨"public","echo_me",[("","anyenum")],0,"text",false,"f",[]⟩,
  ⟨"public","echo_me",[("","rainbow")],0,"text",false,"f",[]⟩,
  ⟨"public","equipment",[("","hobbies_r")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","equipment_named",[("hobby","hobbies_r")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","equipment_named_ambiguous_1a",[("hobby","hobbies_r")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","equipment_named_ambiguous_1b",[("hobby","hobbies_r")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","equipment_named_ambiguous_1c",[("hobby","hobbies_r")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","equipment_named_ambiguous_2a",[("hobby","text")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","equipment_named_ambiguous_2b",[("hobby","text")],0,"equipment_r",true,"f",[]⟩,
  ⟨"public","explain_filter_to_json",[("","text")],0,"jsonb",false,"f",[]⟩,
  ⟨"public","fcompos1",[("v","compos")],0,"void",false,"f",[]⟩,
  ⟨"public","fcompos2",[("v","compos")],0,"void",false,"f",[]⟩,
  ⟨"public","fcompos3",[("v","compos")],0,"void",false,"f",[]⟩,
  ⟨"public","first_el_agg_any",[("","anyelement")],0,"anyelement",false,"a",[]⟩,
  ⟨"public","first_el_agg_f8",[("","float8")],0,"float8",false,"a",[]⟩,
  ⟨"public","fsm_page_contents",[("page","bytea")],0,"text",false,"f",[]⟩,
  ⟨"public","get_first_user",[],0,"users",false,"f",[]⟩,
  ⟨"public","get_raw_page",[("","text"),("","int8")],0,"bytea",false,"f",[]⟩,
  ⟨"public","get_raw_page",[("","text"),("","text"),("","int8")],0,"bytea",false,"f",[]⟩,
  ⟨"public","get_users",[],0,"users",true,"f",[]⟩,
  ⟨"public","gin_leafpage_items",[("page","bytea")],0,"record",true,"f",[("first_tid","tid"),("nbytes","int2"),("tids","_tid")]⟩,
  ⟨"public","gin_metapage_info",[("page","bytea")],0,"record",false,"f",[("pending_head","int8"),("pending_tail","int8"),("tail_free_size","int4"),("n_pending_pages","int8"),("n_pending_tuples","int8"),("n_total_pages","int8"),("n_entry_pages","int8"),("n_data_pages","int8"),("n_entries","int8"),("version","int4")]⟩,
  ⟨"public","gin_page_opaque_info",[("page","bytea")],0,"record",false,"f",[("rightlink","int8"),("maxoff","int4"),("flags","_text")]⟩,
  ⟨"public","heap_page_items",[("page","bytea")],0,"record",true,"f",[("lp","int2"),("lp_off","int2"),("lp_flags","int2"),("lp_len","int2"),("t_xmin","xid"),("t_xmax","xid"),("t_field3","int4"),("t_ctid","tid"),("t_infomask2","int4"),("t_infomask","int4"),("t_hoff","int2"),("t_bits","text"),("t_oid","oid"),("t_data","bytea")]⟩,
  ⟨"public","heap_tuple_infomask_flags",[("t_infomask","int4"),("t_infomask2","int4")],0,"record",false,"f",[("raw_flags","_text"),("combined_flags","_text")]⟩,
  ⟨"public","hobbies_by_name",[("","text")],0,"text",false,"f",[]⟩,
  ⟨"public","hobby_construct",[("","text"),("","text")],0,"hobbies_r",false,"f",[]⟩,
  ⟨"public","hobby_construct_named",[("name","text"),("hobby","text")],0,"hobbies_r",false,"f",[]⟩,
  ⟨"public","hstore",[("","_text"),("","_text")],0,"hstore",false,"f",[]⟩,
  ⟨"public","hstore",[("","_text")],0,"hstore",false,"f",[]⟩,
  ⟨"public","hstore",[("","record")],0,"hstore",false,"f",[]⟩,
  ⟨"public","hstore",[("","text"),("","text")],0,"hstore",false,"f",[]⟩,
  ⟨"public","hstore_to_json",[("","hstore")],0,"json",false,"f",[]⟩,
  ⟨"public","hstore_to_json_loose",[("","hstore")],0,"json",false,"f",[]⟩,
  ⟨"public","hstore_to_jsonb",[("","hstore")],0,"jsonb",false,"f",[]⟩,
  ⟨"public","hstore_to_jsonb_loose",[("","hstore")],0,"jsonb",false,"f",[]⟩,
  ⟨"public","ll_to_earth",[("","float8"),("","float8")],0,"earth",false,"f",[]⟩,
  ⟨"public","makedcomp",[("r","float8"),("i","float8")],0,"dcomptype",false,"f",[]⟩,
  ⟨"public","my_avg",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","my_avg_init",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","my_avg_init2",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","my_half_sum",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","my_sum",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","my_sum_init",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","mylt2",[("x","text"),("y","text")],0,"bool",false,"f",[]⟩,
  ⟨"public","page_header",[("page","bytea")],0,"record",false,"f",[("lsn","pg_lsn"),("checksum","int2"),("flags","int2"),("lower","int4"),("upper","int4"),("special","int4"),("pagesize","int4"),("version","int2"),("prune_xid","xid")]⟩,
  ⟨"public","priv_testagg1",[("","int4")],0,"int4",false,"a",[]⟩,
  ⟨"public","ptest1",[("x","text")],0,"void",false,"p",[]⟩,
  ⟨"public","rwagg",[("","anyarray")],0,"anyarray",false,"a",[]⟩,
  ⟨"public","sillysrf",[("","int4")],0,"int4",true,"f",[]⟩,
  ⟨"public","sp_test_func",[],0,"text",true,"f",[]⟩,
  ⟨"public","test_event_trigger",[],0,"event_trigger",false,"f",[]⟩,
  ⟨"public","test_lfind32",[],0,"void",false,"f",[]⟩,
  ⟨"public","test_lfind8",[],0,"void",false,"f",[]⟩,
  ⟨"public","test_lfind8_le",[],0,"void",false,"f",[]⟩,
  ⟨"public","test_rb_tree",[("size","int4")],0,"void",false,"f",[]⟩,
  ⟨"public","test_shm_mq",[("queue_size","int8"),("message","text"),("repeat_count","int4"),("num_workers","int4")],2,"void",false,"f",[]⟩,
  ⟨"public","test_shm_mq_pipelined",[("queue_size","int8"),("message","text"),("repeat_count","int4"),("num_workers","int4"),("verify","bool")],3,"void",false,"f",[]⟩,
  ⟨"public","test_slru_delete_all",[],0,"void",false,"f",[]⟩,
  ⟨"public","test_slru_page_delete",[("","int4")],0,"void",false,"f",[]⟩,
  ⟨"public","test_slru_page_exists",[("","int4")],0,"bool",false,"f",[]⟩,
  ⟨"public","test_slru_page_read",[("","int4"),("","bool")],1,"text",false,"f",[]⟩,
  ⟨"public","test_slru_page_readonly",[("","int4")],0,"text",false,"f",[]⟩,
  ⟨"public","test_slru_page_sync",[("","int4")],0,"void",false,"f",[]⟩,
  ⟨"public","test_slru_page_truncate",[("","int4")],0,"void",false,"f",[]⟩,
  ⟨"public","test_slru_page_write",[("","int4"),("","text")],0,"void",false,"f",[]⟩,
  ⟨"public","test_slru_page_writeall",[],0,"void",false,"f",[]⟩,
  ⟨"public","testpolym",[("a","int4")],0,"int4",false,"f",[]⟩,
  ⟨"public","textrange_c",[("","text"),("","text"),("","text")],0,"textrange_c",false,"f",[]⟩,
  ⟨"public","textrange_c",[("","text"),("","text")],0,"textrange_c",false,"f",[]⟩,
  ⟨"public","textrange_en_us",[("","text"),("","text"),("","text")],0,"textrange_en_us",false,"f",[]⟩,
  ⟨"public","textrange_en_us",[("","text"),("","text")],0,"textrange_en_us",false,"f",[]⟩,
  ⟨"public","worker_spi_launch",[("","int4")],0,"int4",false,"f",[]⟩,
  ⟨"test_s_dep","dep_req1",[],0,"text",false,"f",[]⟩,
  ⟨"test_s_dep","dep_req2",[],0,"text",false,"f",[]⟩,
  ⟨"test_s_dep2","dep_req1",[],0,"text",false,"f",[]⟩]

def records : List Signature := [
  ⟨"public","dfunc",[("a","int4"),("b","int4"),("c","int4"),("d","int4")],2,"record",true,"f",[("a","int4"),("b","int4"),("c","int4"),("d","int4")]⟩,
  ⟨"public","dfunc",[("a","varchar"),("b","numeric"),("c","date")],1,"record",true,"f",[("a","varchar"),("b","numeric"),("c","date")]⟩,
  ⟨"public","dfunc",[("a","varchar"),("c","numeric")],2,"record",false,"f",[("_a","varchar"),("_c","numeric")]⟩]

structure Request where
  path : List Name
  names : List (Option Name)
  actuals : List Actual
  expanded : Bool
  deriving DecidableEq, Repr

def Request.candidates (r : Request) : List Signature :=
  (if r.expanded then records else inventory).filter fun s =>
    r.path == [s.schema,s.name] ||
    (r.path == [s.name] && ["pg_catalog","public"].contains s.schema)

/-- Positions are zero-based. A named argument never consumes a positional
slot and the first named argument terminates the positional prefix. -/
def assign (inputs : List Field) (next : Nat) (named : Bool) :
    List (Option Name) → Option (List Nat)
  | [] => some []
  | none :: ns => do
    guard (!named && next < inputs.length)
    return next :: (← assign inputs (next+1) false ns)
  | some n :: ns => do
    guard (TableNamespace.idOK n && n != "")
    let i := inputs.findIdx (·.1 == n)
    guard (i < inputs.length)
    return i :: (← assign inputs next true ns)

def omitted (s : Signature) (pos : List Nat) : List Nat :=
  (List.range s.inputs.length).filter fun i => !pos.contains i

def complete (s : Signature) (pos : List Nat) : Bool :=
  decide pos.Nodup && pos.all (· < s.inputs.length) &&
    (omitted s pos).all (s.inputs.length - s.defaults ≤ ·)

theorem covers {s : Signature} {pos : List Nat} (h : complete s pos = true) :
    pos.Nodup ∧ (∀ i ∈ pos, i < s.inputs.length) ∧
    ∀ i < s.inputs.length, i ∉ pos → s.inputs.length - s.defaults ≤ i := by
  simp only [complete, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,fun i lt missing => h.2 i (by simp [omitted,lt,missing])⟩

/-- Safe sublanguages of extension input, including bounded cube dimensions
and hstore keys containing spaces. Escaped delimiters require a wider lexer. -/
def point? (raw : String) : Option Nat := do
  guard (raw.startsWith "(" && raw.endsWith ")")
  let nums := ((raw.drop 1).dropEnd 1).toString.splitOn ","
  guard (nums.length ≤ 100 && nums.all fun n =>
    let parts := n.splitOn "."
    n.length ≤ 18 && parts.length ≤ 2 && parts.all (fun p => !p.isEmpty && p.toList.all Char.isDigit))
  return nums.length

def cubeInput (raw : String) : Bool := Id.run do
  match raw.splitOn "),(" with
  | [p] => return (point? p).isSome
  | [a,b] =>
    let some n := point? (a ++ ")") | return false
    return point? ("(" ++ b) == some n
  | _ => return false

def hstoreAtom (raw : String) : Bool :=
  let s := raw.trimAscii.toString
  let plain := fun c : Char => c.isAlphanum || "_.+-".contains c
  if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then
    ((s.drop 1).dropEnd 1).toString.toList.all (fun c => plain c || c == ' ')
  else !s.isEmpty && s.toList.all plain

def hstoreInput (raw : String) : Bool :=
  (raw.splitOn ",").all fun p => match p.splitOn "=>" with
    | [k,v] => hstoreAtom k && hstoreAtom v
    | _ => false

def accepts (v : Actual) (ty : Name) : Bool :=
  if ty == "any" then !["unknown","row(text,text)","row(int4,text)"].contains v.type
  else if ty == "hstore" && v.type == "unknown" then v.raw.all hstoreInput
  else if ty == "rainbow" then v.type == "unknown" &&
    v.raw.all (["red","orange","yellow","green","blue","purple"].contains ·)
  else if ty == "hobbies_r" then ["hobbies_r","row(text,text)"].contains v.type
  else if ty == "compos" then v.type == "row(int4,text)"
  else if ty == "cube" && v.type == "earth" then true
  else CallResolution.accepts v ty

structure Choice where
  declaration : Signature
  positions : List Nat
  targets : List Name
  result : Name
  deriving DecidableEq, Repr

def Request.bind (r : Request) (s : Signature) : Option Choice := do
  let pos ← assign s.inputs 0 false r.names
  let types ← pos.mapM fun i => (s.inputs[i]?).map Prod.snd
  -- Simple-polymorphic slots share one concrete witness. Untyped literals
  -- may be coerced once a witness exists, but never introduce one.
  if types == ["anyarray","anyelement"] || types == ["anycompatiblearray","anycompatible"] then
    let [v,x] := r.actuals | none
    guard (["int4","text","float8"].contains x.type && v.type == "_" ++ x.type)
    return ⟨s,pos,[v.type,x.type],v.type⟩
  let mut item := "unknown"
  for (ty,v) in types.zip r.actuals do
    if ty == "anyelement" && v.type != "unknown" then
      guard (item == "unknown" || item == v.type)
      item := v.type
  if types == ["anyarray"] then
    let [v] := r.actuals | none
    guard (["_int4","_record","_text","_float4"].contains v.type)
    item := v.type
  let applyType := fun t => if t == "anyelement" || t == "anyarray" then item else t
  guard (!types.contains "anyelement" || item != "unknown")
  guard (s.kind != "a" || r.names.all Option.isNone)
  guard (s.name != "cube" || r.actuals.all (·.type != "unknown"))
  guard (s.name != "dfunc" || r.actuals.all (fun v =>
    !["row(text,text)","row(int4,text)","record","void","event_trigger"].contains v.type))
  guard (s.name != "hstore" || !r.actuals.any (·.type == "unknown") ||
    (types == ["text","text"] && r.actuals.all (·.type == "unknown")))
  -- The concrete enum wins over anyenum at unknown input sites.
  guard (!types.contains "anyenum")
  guard (s.name != "abs" || r.actuals.map Actual.type == ["float8"])
  return ⟨s,pos,types.map applyType,applyType s.result⟩

/-- An independent positional/name relation on the actual order and declaration,
including the requirement that every unnamed argument precedes all named ones. -/
def aligned (r : Request) (c : Choice) : Bool :=
  r.names.length == c.positions.length && (List.range r.names.length).all fun i =>
    match r.names[i]?,c.positions[i]? with
    | some none,some slot => i == slot && (r.names.take i).all Option.isNone
    | some (some n),some slot => (c.declaration.inputs[slot]?).map Prod.fst == some n
    | _,_ => false

def Request.eligible (r : Request) :=
  (r.candidates.filterMap r.bind).filter fun c =>
    aligned r c && complete c.declaration c.positions &&
    c.positions.length == r.actuals.length && c.targets.length == r.actuals.length &&
    (r.actuals.zip c.targets).all (fun (v,t) => accepts v t)

structure Site where
  request : Request
  choice : Choice
  unique : request.eligible = [choice]

theorem Site.sound (s : Site) :
    (∃ d ∈ s.request.candidates, s.request.bind d = some s.choice) ∧
    aligned s.request s.choice = true ∧
    complete s.choice.declaration s.choice.positions = true ∧
    s.choice.positions.length = s.request.actuals.length ∧
    s.choice.targets.length = s.request.actuals.length ∧
    ∀ p ∈ s.request.actuals.zip s.choice.targets, accepts p.1 p.2 = true := by
  have h : s.choice ∈ s.request.eligible := by rw [s.unique]; simp
  simp only [Request.eligible,List.mem_filter,List.mem_filterMap,Bool.and_eq_true,
    beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1,h.2.1.1.1.1,h.2.1.1.1.2,h.2.1.1.2,h.2.1.2,h.2.2⟩

theorem Site.named (s : Site) (i slot : Nat) (n : Name)
    (written : s.request.names[i]? = some (some n))
    (bound : s.choice.positions[i]? = some slot) :
    (s.choice.declaration.inputs[slot]?).map Prod.fst = some n := by
  have ok := s.sound.2.1
  simp only [aligned,Bool.and_eq_true,List.all_eq_true] at ok
  have lt := (List.getElem?_eq_some_iff.mp written).choose
  simpa [written,bound] using ok.2 i (List.mem_range.mpr lt)

theorem Site.defaulted (s : Site) (i : Nat) (unused : i ∈ omitted s.choice.declaration s.choice.positions) :
    s.choice.declaration.inputs.length - s.choice.declaration.defaults ≤ i := by
  simp [omitted] at unused
  exact (covers s.sound.2.2.1).2.2 i unused.1 unused.2

theorem Site.deterministic (a b : Site) (same : a.request = b.request) :
    a.choice = b.choice := by
  have h := a.unique
  rw [same,b.unique] at h
  exact (List.cons.inj h).1.symm

structure Term where
  value : Actual
  sites : List Site := []
  conversions : List Name := []

def Term.simple (t : Term) : Bool :=
  t.sites.all fun s => !s.choice.declaration.many && s.choice.declaration.kind == "f" &&
    s.choice.declaration.result != "record"

def Term.ofType (t : Name) : Term := ⟨⟨t,none⟩,[],[]⟩

def Term.combine (ty : Name) (args : List Term) : Term :=
  ⟨⟨ty,none⟩,args.flatMap Term.sites,args.flatMap Term.conversions⟩

def invoke (path : List Name) (ns : List (Option Name)) (args : List Term)
    (expanded : Bool := false) : Option Term := do
  guard (args.all Term.simple || (path == ["eatarray"] && ns == [none] &&
    args.all fun a => a.sites.getLast?.any (·.choice.declaration.kind == "a")))
  let r : Request := ⟨path,ns,args.map Term.value,expanded⟩
  if !expanded && ns == [none] then
    if let [v] := r.actuals then
      if path == ["cube"] && ["unknown","text"].contains v.type then
        guard (v.type == "text" || v.raw.all cubeInput)
        return { Term.combine "cube" args with conversions := ["public.cube"] }
      if path == ["pg_temp","nonempty"] && v.type == "unknown" then
        return { Term.ofType "nonempty" with conversions := ["pg_temp.nonempty"] }
  match eq : r.eligible with
  | [c] =>
    guard (c.declaration.kind != "p")
    let t := Term.combine c.result args
    return { t with sites := t.sites ++ [⟨r,c,eq⟩] }
  | _ => none

def literal (e : Advanced.Expr) : Option Actual := do
  if let .array es := e then
    if !es.isEmpty && es.all fun elem => match elem with
      | .row [.literal (.int i),.literal (.int j)] => i ≤ 2147483647 && j ≤ 2147483647
      | _ => false then
      return ⟨"_record",none⟩
  let t ← CallResolution.expression 48 e
  guard t.sites.isEmpty
  return t.value

def series : From → Option Name
  | .rangeFunction (.call ["generate_series"] args) alias [] false false => do
    guard ([2,3].contains args.length && alias.all TableNamespace.idOK)
    guard (args.all fun e => (literal e).any (·.type == "int4"))
    return alias.getD "generate_series"
  | _ => none

def intArray : Advanced.Query → Bool
  | ⟨.select ⟨[.expression e alias],some source,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    alias.all TableNamespace.idOK && (series source).isSome && (literal e).any (·.type == "int4")
  | _ => false

def expr (fields : List Field) : Nat → Advanced.Expr → Option Term
  | 0,_ => none
  | fuel+1,e => do
    match e with
    | .column none n none => return .ofType (← fields.lookup n)
    | .call ["mylt2"] [a,.collate (.literal (.text _)) [n]] =>
      guard (["C","POSIX","en_US","en-x-icu"].contains n)
      invoke ["mylt2"] [none,none] [⟨← literal a,[],[]⟩,.ofType "text"]
    | .call ["name"] [arg] =>
      let t ← expr fields fuel arg
      guard (t.value.type == "equipment_r")
      return { t with value := ⟨"text",none⟩, conversions := t.conversions ++ ["equipment_r.name"] }
    | .containment l r false =>
      let a ← expr fields fuel l
      let b ← expr fields fuel r
      guard (a.simple && b.simple && ["textrange_c","textrange_en_us"].contains a.value.type &&
        b.value.type == "text")
      return .combine "bool" [a,b]
    | .array [.column none n none] => return .ofType (← CallResolution.arrayOf (← fields.lookup n))
    | .call name args =>
      invoke name (args.map fun _ => none) (← args.mapM (expr fields fuel))
    | .namedCall name args =>
      invoke name (args.map CallArgument.name?) (← args.mapM fun a => expr fields fuel a.expression)
    | .arrayQuery q => guard (intArray q); return .ofType "_int4"
    | .cast (.literal (.text raw)) ⟨.named none "cube",[]⟩ =>
      guard (cubeInput raw); return .ofType "cube"
    | .cast (.literal (.text raw)) ⟨.named none "hstore",[]⟩ =>
      guard (hstoreInput raw); return .ofType "hstore"
    | .cast (.literal (.text raw)) ⟨.date,[]⟩ =>
      guard (CallResolution.accepts ⟨"unknown",some raw⟩ "date"); return .ofType "date"
    | .cast (.column none n none) ty =>
      let target ← CallResolution.castTarget ty
      guard (accepts ⟨← fields.lookup n,none⟩ target)
      return .ofType target
    | .row [a,b] =>
      let first ← literal a
      guard (accepts (← literal b) "text")
      if accepts first "text" then return .ofType "row(text,text)"
      guard (first.type == "int4")
      return .ofType "row(int4,text)"
    | .jsonAccess .path arg key | .pgScalar (.operatorCall ⟨[],"#-",false⟩ false) [arg,key] =>
      let a ← expr fields fuel arg
      guard (a.simple && a.value.type == "jsonb" && accepts (← literal key) "_text")
      return a
    | .isNull arg _ =>
      let a ← expr fields fuel arg
      guard a.simple
      return .combine "bool" [a]
    | .binary op left right =>
      let a ← expr fields fuel left
      let b ← expr fields fuel right
      guard (a.simple && b.simple)
      match op,a.value.type,b.value.type with
      | .eq,"int4","int4" | .lt,"float8","float8" => return .combine "bool" [a,b]
      | .div,"float8","float8" | .sub,"float8","int4" => return .combine "float8" [a,b]
      | _,_,_ => none
    | .aggregate .count arg false =>
      let a ← expr fields fuel arg
      guard (a.simple && a.sites.all (·.choice.declaration.kind == "f"))
      return .combine "int8" [a]
    | _ => return ⟨← literal e,[],[]⟩

def values (rows : List (List Advanced.Expr)) (alias : Name) (names : List Name) :
    Option (List Field) := do
  guard (!rows.isEmpty && !names.isEmpty && names.length ≤ 1664 && TableNamespace.idOK alias)
  guard (names.all TableNamespace.idOK && decide names.Nodup && !names.contains alias)
  guard (rows.all (·.length == names.length))
  let data ← rows.mapM fun row => row.mapM literal
  let cols ← names.zipIdx.mapM fun (n,i) => do
    let vs ← data.mapM fun row => row[i]?
    let ty ← vs.foldlM (fun t v => CallResolution.common t v.type) "unknown"
    let t := if ty == "unknown" then "text" else ty
    guard (vs.all (fun v => accepts v t))
    return (n,t)
  return (alias,"record") :: cols

def scope : Option Advanced.From → Option (List Field)
  | none => some []
  | some (.derived ⟨.values rows,[],false,[],none,none,[],false⟩ alias cols false) =>
    values rows alias cols
  | some fromItem => do return [(← series fromItem,"int4")]

structure Plan where
  fields : List Field
  sites : List Site
  conversions : List Name
  expanded : Bool

def expand : Advanced.Expr → Option Plan
  | .call path args => do
    let t ← invoke path (args.map fun _ => none) (← args.mapM (expr [] 48)) true
    let site ← t.sites.getLast?
    return ⟨site.choice.declaration.outputs,t.sites,t.conversions,true⟩
  | .namedCall path args => do
    let t ← invoke path (args.map CallArgument.name?)
      (← args.mapM fun a => expr [] 48 a.expression) true
    let site ← t.sites.getLast?
    return ⟨site.choice.declaration.outputs,t.sites,t.conversions,true⟩
  | _ => none

def pageRange (fields : List Field) (call : Advanced.Expr) : Option Plan := do
  let .call _ _ := call | none
  let t ← expr fields 48 call
  let s ← t.sites.getLast?
  let f := s.choice.declaration
  guard (s.request.path == [f.name] && f.schema == "public" &&
    (!f.outputs.isEmpty || f.name == "fsm_page_contents"))
  return ⟨if f.outputs.isEmpty then [(f.name,f.result)] else f.outputs,t.sites,t.conversions,false⟩

def rangeSource : Advanced.From → Option Plan
  | .rangeFunction call none [] false false => pageRange [] call
  | .join .cross (.rangeFunction a none [] false false) (.rangeFunction b none [] true false) .none
  | .join .cross (.rangeFunction a none [] false false) (.rangeFunction b none [] true false) .comma => do
    let l ← pageRange [] a
    let r ← pageRange l.fields b
    let fs := l.fields ++ r.fields
    guard (decide (fs.map Prod.fst).Nodup)
    return ⟨fs,l.sites ++ r.sites,l.conversions ++ r.conversions,false⟩
  | _ => none

def projectRange (items : List Advanced.SelectItem) (p : Plan) : Option Plan := do
  if items == [.all none none] then return p
  let fields ← items.mapM fun item => do
    let .expression (.column none n none) alias := item | none
    guard (alias.all TableNamespace.idOK)
    return (alias.getD n,← p.fields.lookup n)
  return { p with fields }

def project (fields : List Field) : Advanced.SelectItem → Option (Field × Term × Bool)
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    let t ← expr fields 48 e
    guard (!t.sites.isEmpty || !t.conversions.isEmpty)
    guard (!(t.sites.any (·.choice.declaration.many) && t.sites.any (·.choice.declaration.kind == "a")))
    guard (!["record","row(text,text)","row(int4,text)"].contains t.value.type)
    let agg := match e with
      | .aggregate .count .. => true
      | _ => t.sites.any (·.choice.declaration.kind == "a")
    let name := match e with
      | .aggregate .count .. => alias.getD "count"
      | _ => outputName e alias
    return ((name,t.value.type),t,agg)
  | _ => none

def prepare : Advanced.Query → Option Plan
  | ⟨.select ⟨items,source,none,[],none,false,[]⟩,[],false,order,none,none,[],false⟩ => do
    guard (!items.isEmpty && items.length ≤ 1664)
    if order.isEmpty then
      if let [.expression (.pgScalar .expressionStar [inner]) none] := items then
        guard source.isNone
        return ← expand inner
      if let some fromItem := source then
        if let some p := rangeSource fromItem then return ← projectRange items p
    let fields ← scope source
    let ts ← items.mapM (project fields)
    guard (ts.all (·.2.2) || ts.all (fun t => !t.2.2))
    if !order.isEmpty then
      let [⟨.literal (.int 1),.basic _,_⟩] := order | none
      let [((_,ty),_,_)] := ts | none
      guard (["text","int4"].contains ty)
    return ⟨ts.map Prod.fst,ts.flatMap (·.2.1.sites),ts.flatMap (·.2.1.conversions),false⟩
  | _ => none

structure Failure where
  state : Name
  path : List Name
  detail : Name
  candidates : List Signature := []

/-- Only identifier-shaped regclass inputs with a true negative lookup
premise qualify. Numeric OIDs and quoted or qualified identifiers do not. -/
def missingClass (name raw : Name) : Option Failure := do
  guard (["nextval","pg_relation_size"].contains name)
  guard (0 < raw.length && raw.length ≤ 63 && raw.toList.head?.any Char.isAlpha &&
    raw.toList.all (fun c => c.isAlphanum || c == '_'))
  let n := raw.toLower
  guard (!n.startsWith "pg_" && !n.startsWith "sql_")
  return ⟨"42P01",[name],n,[]⟩

def refusal (r : Request) : Option Failure := do
  let why := fun st detail => Failure.mk st r.path detail r.candidates
  if r.path == ["nonempty"] && r.names == [none] && r.actuals.map Actual.type == ["unknown"] then
    return why "42883" "unqualified temporary type"
  if r.path == ["casttestfunc"] && r.names == [none] && r.actuals.map Actual.type == ["text"] && r.eligible.isEmpty then
    return why "42883" "no implicit cast"
  if let [c] := r.eligible then
    if c.declaration.kind == "p" then return why "42809" "procedure in expression"
  guard (r.path == ["dfunc"] && r.eligible.isEmpty && r.names.all (·.all TableNamespace.idOK))
  let [f] := r.candidates | none
  if !(r.names.filterMap id).Nodup then return why "42601" "duplicate argument"
  if (r.names.dropWhile Option.isNone).contains none then
    return why "42601" "positional after named"
  let some pos := assign f.inputs 0 false r.names | return why "42883" "argument name or arity"
  unless complete f pos do return why "42883" "missing or overlapping slot"
  let pairs := pos.zip r.actuals
  if pairs.any (fun (i,v) => i == 2 && v.type != "unknown" && v.type != "bool") then
    return why "42883" "flag type"
  let witnesses := pairs.filterMap fun (i,v) =>
    if i < 2 && v.type != "unknown" then some v.type else none
  if witnesses.isEmpty then return why "42804" "no polymorphic witness"
  if witnesses.eraseDups.length > 1 then return why "42883" "inconsistent polymorphic inputs"
  none

def rejectExpr : Advanced.Expr → Option Failure
  | .call [n] [.literal (.text raw)] => do
    if let some f := missingClass n raw then return f
    refusal ⟨[n],[none],[⟨"unknown",some raw⟩],false⟩
  | .call path args => do
    refusal ⟨path,args.map (fun _ => none),← args.mapM literal,false⟩
  | .namedCall path args => do
    refusal ⟨path,args.map CallArgument.name?,← args.mapM (fun a => literal a.expression),false⟩
  | .binary .gt (.binary .div (.call ["pg_relation_size"] [.literal (.text raw)]) _) _ =>
    missingClass "pg_relation_size" raw
  | _ => none

def reject : Advanced.Query → Option Failure
  | ⟨.select ⟨[.expression e _],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    rejectExpr e
  | ⟨.select ⟨_,some (.rangeFunction (.call [_] [.call ["get_raw_page"]
      [.literal (.text _),.binary .sub (.cast (.binary .div (.call ["pg_relation_size"] [.literal (.text raw)]) _) _) _]])
      none [] false false),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    missingClass "pg_relation_size" raw
  | _ => none

inductive Certificate (src : String) (q : Advanced.Query) where
  | valid (empty : CallResolution.compact src = true) (p : Plan) (checked : prepare q = some p)
  | invalid (empty : CallResolution.compact src = true) (unresolved : prepare q = none)
      (f : Failure) (checked : reject q = some f)

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  if h : CallResolution.compact src then
    match eq : prepare q with
    | some p => return .valid h p eq
    | none =>
      match bad : reject q with
      | some f => return .invalid h eq f bad
      | none => none
  else none

/-- The external catalog obligation is per application. Any resolver agreeing
with the certificate gives the same output descriptor and every chosen input
has a typed coercion witness. -/
def Analyzed (resolve : Request → Option Choice) (q : Advanced.Query) (fields : List Field) : Prop :=
  ∃ p, prepare q = some p ∧ p.fields = fields ∧
    ∀ s ∈ p.sites, resolve s.request = some s.choice

theorem analysis_iff (h : prepare q = some p) :
    Analyzed resolve q fields ↔ p.fields = fields ∧
      ∀ s ∈ p.sites, resolve s.request = some s.choice := by
  constructor
  · rintro ⟨p',hp,eq,ok⟩
    cases Option.some.inj (h.symm.trans hp)
    exact ⟨eq,ok⟩
  · rintro ⟨eq,ok⟩
    exact ⟨p,h,eq,ok⟩

theorem refusal_excludes (h : prepare q = none) : ¬Analyzed resolve q fields := by
  rintro ⟨_,hp,_⟩
  simp [h] at hp

def Certificate.issue : Certificate src q → Option String
  | .valid .. => none
  | .invalid _ _ f _ => some f.state

def label : Name → Name
  | n@"textrange_c" | n@"textrange_en_us" | n@"equipment_r" | n@"hobbies_r"
  | n@"dcomptype" | n@"cube" | n@"users" | n@"earth" => "public." ++ n
  | "_aggtype" => "public.aggtype[]"
  | "_record" => "record[]"
  | "_tid" => "tid[]"
  | "nonempty" => "pg_temp.nonempty"
  | t => CallResolution.label t

def Certificate.columns : Certificate src q → List Json
  | .invalid .. => []
  | .valid _ p _ => p.fields.map fun (name,ty) =>
    Json.mkObj [("name",toJson name),("type",toJson (label ty)),("nullable",toJson true)]

def Certificate.collations : Certificate src q → List (Option String)
  | .invalid .. => []
  | .valid _ p _ => p.fields.map fun (_,ty) =>
    if ["text","varchar","_text","nonempty"].contains ty then some "default" else none

def Signature.json (s : Signature) : Json :=
  Json.mkObj [("schema",toJson s.schema),("name",toJson s.name),("inputs",toJson s.inputs),
    ("defaults",toJson s.defaults),("declaredResult",toJson s.result),("returnsSet",toJson s.many),
    ("routineKind",toJson s.kind),("outputs",toJson s.outputs)]

def Site.json (s : Site) : Json :=
  Json.mkObj [("signature",s.choice.declaration.json),("names",toJson s.request.names),
    ("actual",toJson (s.request.actuals.map Actual.type)),("positions",toJson s.choice.positions),
    ("defaulted",toJson (omitted s.choice.declaration s.choice.positions)),
    ("targets",toJson s.choice.targets),("result",toJson s.choice.result)]

private def priorProfile (q : Advanced.Query) : Name :=
  match q.body with
  | .select ⟨[.expression (.aggregate .count ..) _],_,_,_,_,_,_⟩
  | .select ⟨[.expression (.binary .gt .countAll _) _],_,_,_,_,_,_⟩ => "sqlean-pg16-aggregate-v0.1"
  | _ => "sqlean-basic-select-v0.37"

def Certificate.json (c : Certificate src q) (prior : String) : Json :=
  let common := [("kind",toJson "select-call-bindings"),("conditions",toJson conditions),
    ("priorDiagnostic",toJson prior),("priorProfile",toJson (priorProfile q))]
  match c with
  | .valid _ p _ => Json.mkObj (common ++ [("status",toJson "valid"),("expanded",toJson p.expanded),
      ("bindings",toJson (p.sites.map Site.json)),("conversions",toJson p.conversions)])
  | .invalid _ _ f _ => Json.mkObj (common ++ [("status",toJson "invalid"),("sqlstate",toJson f.state),
      ("path",toJson f.path),("detail",toJson f.detail),("candidates",toJson (f.candidates.map Signature.json))])

end SQLean.SelectContract.CallBindings
