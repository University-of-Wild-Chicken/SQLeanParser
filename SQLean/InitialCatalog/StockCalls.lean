import SQLean.InitialCatalog.CatalogSelect
import SQLean.InitialCatalog.SearchStock
import SQLean.SelectContract.LiteralInput

/-! Stock scalar calls with no outer input relation. The argument pass
precedes overload selection. Only then can an unknown constant enter the
input function for a registry type. A text argument to a lookup function
does not go through that conversion at analysis time. -/
namespace SQLean.InitialCatalog.StockCalls
open Advanced SelectContract

def conditions := CatalogSelect.conditions ++ [
  "Independent parse analysis on PostgreSQL 16.15 in postgres, with the bootstrap superuser, stock pg_proc, pg_cast and pg_ts_dict, default search path, empty public schema and no temporary objects.",
  "The result is a descriptor or the first analysis error. No privilege test, settings lookup, sequence operation, dictionary call or large object operation is executed."]

private abbrev Check := Except (Option String)
private def outside : Check α := .error none
private def reject (code : String) : Check α := .error (some code)
private def need (b : Bool) : Check Unit := unless b do throw none

private def ident (s : String) :=
  TableNamespace.idOK s && s.toList.head?.any (fun c => c.isLower || c == '_') &&
    s.toList.all (fun c => c.isLower || c.isDigit || c == '_')

/-- Only canonical, bounded decimal OIDs. In particular a leading zero
must not be interpreted as a decimal prefix by this rule. A numeric OID
requires no successful catalog lookup. -/
private def numericOid (s : String) : Bool :=
  s.length ≤ 10 && !s.startsWith "0" && s.toList.all Char.isDigit &&
    s.toNat?.any (fun n => 0 < n && n ≤ 4294967295)

private def registry (oid : Nat) (s : String) : Check Unit := do
  need (oid == 2205 || oid == 3769)
  if numericOid s then return ()
  let (schema,n) ← match s.splitOn "." with
    | [n] => pure ("pg_catalog",n)
    | [schema,n] => pure (schema,n)
    | _ => outside
  need (ident n && (schema == "pg_catalog" || schema == "public" ||
    (schema == "pg_temp" && oid == 2205)))
  if oid == 2205 then
    unless schema == "pg_catalog" && relationNames.contains n do reject "42P01"
  else
    unless schema == "pg_catalog" && SearchStock.dictionaries.any (·.1 == n) do reject "42704"

private inductive Input where
  | unknown (text : Option String)
  | known (oid : Nat)

private def Input.typeOid : Input → Nat
  | .unknown _ => 705
  | .known oid => oid

/-- Restrict implicit conversions to the edges used by these signatures.
A candidate requiring an edge outside this projection is left undecided. -/
private def accepts (v : Input) (target : Nat) : Bool :=
  v.typeOid == 705 || v.typeOid == target ||
  ([19,25].contains v.typeOid && [19,25].contains target) ||
  (target == 26 && [23,20].contains v.typeOid) || (target == 20 && v.typeOid == 23)

private def convert (v : Input) (target : Nat) : Check Unit := do
  let .unknown (some s) := v | return ()
  if target == 2205 || target == 3769 then return ← registry target s
  if target == 25 || target == 19 then return ()
  if target == 26 then return ← need (numericOid s)
  let some ty := FunctionInventory.scalar target | outside
  match LiteralInput.classify ty s with
  | .accepted => return ()
  | .refused code => reject code
  | .outside => outside

/-- The generated inventory omits these single-arity functions because
it does not project their return types. Descriptors here carry raw OIDs. -/
private def supplement : List FunctionInventory.Signature :=
  [⟨"to_regprocedure",3479,[25],0,false,2202,false,[]⟩,
   ⟨"to_regnamespace",4086,[25],0,false,4089,false,[]⟩,
   ⟨"current_schemas",1403,[16],0,false,1003,false,[]⟩]

private def candidates (n : Name) (arity : Nat) : List FunctionInventory.Signature :=
  (supplement ++ FunctionInventory.signatures).filter fun f =>
    f.name == n && f.inputs.length == arity && f.defaults == 0 && !f.variadicText &&
      !f.returnsSet && f.outputs.isEmpty

structure Binding (n : Name) (arity : Nat) where
  row : FunctionInventory.Signature
  unique : candidates n arity = [row]

theorem Binding.deterministic (a b : Binding n arity) : a.row = b.row :=
  (List.cons.inj (a.unique.symm.trans b.unique)).1

/-- Positional conversion traverses exactly the selected input vector.
No default, variadic expansion, OUT descriptor or set result is inferred. -/
theorem Binding.signature (b : Binding n arity) :
    b.row.name = n ∧ b.row.inputs.length = arity ∧ b.row.defaults = 0 ∧
    b.row.variadicText = false ∧ b.row.returnsSet = false ∧ b.row.outputs = [] := by
  have member : b.row ∈ candidates n arity := by rw [b.unique]; simp
  unfold candidates at member
  simpa [and_assoc] using (List.mem_filter.mp member).2

private def binding? (n : Name) (arity : Nat) : Option (Binding n arity) :=
  match h : candidates n arity with
  | [f] => some ⟨f,h⟩
  | _ => none

/-- Each privilege family has exactly two and three argument forms.
The preferred string-category input defeats the oid overload for an
unknown user or object. Role objects use name instead of text. -/
private def privilege (n : Name) (args : List Input) : Check Input := do
  let obj := if n == "pg_has_role" then 19 else 25
  let targets ← match args with
    | [_,_] => pure [obj,25]
    | [_,_,_] => pure [19,obj,25]
    | _ => reject "42883"
  need ((args.zip targets).all fun (v,t) => accepts v t)
  return .known 16

private def call (n : Name) (args : List Input) : Check Input := do
  need (args.length ≤ 100)
  if ["pg_has_role","has_schema_privilege","has_table_privilege","has_database_privilege"].contains n then
    return ← privilege n args
  if n == "json_build_object" then
    need (!args.isEmpty && args.length % 2 == 0)
    return .known 114
  need (["current_schemas","current_database","current_setting","pg_my_temp_schema",
    "pg_char_to_encoding","to_regclass","to_regprocedure","to_regnamespace","to_regtype",
    "nextval","currval","setval","ts_lexize","lo_create"].contains n)
  let some b := binding? n args.length | outside
  let work := args.zip b.row.inputs
  need (work.all fun (v,t) => accepts v t)
  for (v,t) in work do convert v t
  return .known b.row.result

/-- A closed child has no correlated outer rows. Reuse the stock range
and expression derivation including its error order. -/
private def child (q : Advanced.Query) : Check (List OutputColumn) := do
  let some result := CatalogSelect.evaluate q <|> (CatalogSelect.extended? q).map (·.result)
    | outside
  result.mapError some

private def cast (v : Input) (t : TypeName) : Check Input := do
  match t with
  | .named ns n =>
    need (ns.all (· == "pg_catalog"))
    match n,v with
    | "regtype",.unknown (some s) =>
      need (ident s && (PostgresGrammar.Generated.keyword s).isNone && catalogNames.contains s)
      return .known 2206
    | "oid",.known 2206 => return .known 26
    | "regnamespace",.known 26 => return .known 4089
    | "bool",.known 25 => return .known 16
    | _,_ => outside
  | .bigInt => need (v.typeOid == 26); return .known 20
  | .text => need ([4089,1003].contains v.typeOid); return .known 25
  | .array .name => need (v.typeOid == 1009); return .known 1003
  | .array (.named ns "oid") =>
    need (ns.all (· == "pg_catalog") && v.typeOid == 1007)
    return .known 1028
  | _ => outside

private def value : Nat → Advanced.Expr → Check Input
  | 0,_ => outside
  | fuel+1,e => do
    let visit := value fuel
    match e with
    | .literal (.text s) => need (!s.toList.contains '\u0000'); return .unknown (some s)
    | .null => return .unknown none
    | .literal (.bool _) => return .known 16
    | .literal (.int i) =>
      need (0 ≤ i && i ≤ 4294967295)
      return .known (if i ≤ 2147483647 then 23 else 20)
    | .contextValue .currentUser => return .known 19
    | .collate (.literal (.text s)) ["C"] =>
      need (!s.toList.contains '\u0000')
      return .known 25
    | .call path args =>
      let some n := builtinName path | outside
      call n (← args.mapM visit)
    | .cast a ⟨t,[]⟩ => cast (← visit a) t
    | .exists q => discard (child q); return .known 16
    | .scalarQuery q =>
      let [col] ← child q | outside
      need (col.type.base == .bool)
      return .known 16
    | .unary .not a => need ((← visit a).typeOid == 16); return .known 16
    | .isNull a _ => need ((← visit a).typeOid != 705); return .known 16
    | .binary op a b =>
      let x := (← visit a).typeOid
      let y := (← visit b).typeOid
      match op with
      | .and | .or => need (x == 16 && y == 16)
      | .eq => need ((x == y && [16,25,26,1003,1028].contains x) ||
          (x == 26 && y == 23) || (x == 25 && y == 705))
      | _ => outside
      return .known 16
    | .array xs =>
      need (!xs.isEmpty)
      let ts := (← xs.mapM visit).map Input.typeOid
      let t := ts.headD 0
      need (ts.all (· == t))
      match t with
      | 705 => return .known 1009
      | 23 => return .known 1007
      | 26 => return .known 1028
      | _ => outside
    | _ => outside

private def hasCall : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.call .. => true
  | k+1,.isNull a _ | k+1,.unary _ a | k+1,.cast a _ => hasCall k a
  | k+1,.binary _ a b => hasCall k a || hasCall k b
  | _,_ => false

private def projection (q : Advanced.Query) : Check (List (String × Nat)) := do
  let ⟨.select ⟨items,none,w,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | outside
  need (items.length ≤ 1664 && w.all (· matches .literal (.bool _)) &&
    items.any (fun | .expression e _ => hasCall 64 e | _ => false))
  items.mapM fun item => do
    let .expression e alias := item | outside
    need (alias.all TableNamespace.idOK && !labelNeedsSubquery e)
    let x ← value 64 e
    return (outputName e alias, if x.typeOid == 705 then 25 else x.typeOid)

def evaluate (q : Advanced.Query) : Option (Except String (List (String × Nat))) :=
  match projection q with
  | .ok fields => some (.ok fields)
  | .error (some state) => some (.error state)
  | .error none => none

end SQLean.InitialCatalog.StockCalls
