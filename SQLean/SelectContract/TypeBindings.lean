import SQLean.SelectContract.CastActions

/-! Conditional analysis for explicit type conversions with named dependencies.
The logical type of a domain participates in resolution. Describe reports its
base OID and effective type modifier, even for a constrained domain. -/
namespace SQLean.SelectContract.TypeBindings
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-type-bindings-v0.1"

def conditions := [
  "PostgreSQL 16.15 in UTF8 with standard strings, XML CONTENT and XML support. The search path is pg_catalog then public with no shadowing, extra overloads, hooks or DDL changes.",
  "The required public types, casts and routines, role names and installed extension versions resolve as listed. Enums are committed, isn is strict, and stock signatures and coercions are unchanged.",
  "Parse analysis only. Descriptors give wire types after domain reduction. Domain checks, array shapes at execution, routine bodies, typed expression conversions, permissions and execution results remain external."]

inductive Definition where
  | domain (base : Name) (modifier : Int)
  | composite (types : List Name)
  | enumeration (labels : List String)
  | extension (version : String)
  | range (element multi : Name) (collation : Option Name)
  | inherits (parent : Name)
  | routine (args : List Name) (result : Name)
  | role | shell | builtin
  deriving Repr, DecidableEq, BEq

def reference : Name → Option Definition
  | "domainvarchar" => some (.domain "varchar" 9)
  | "dnotnull" | "dnull" => some (.domain "varchar" 19)
  | "dtop" => some (.domain "dinter" (-1))
  | "dinter" => some (.domain "vchar4" (-1))
  | "vchar4" => some (.domain "varchar" 8)
  | "nonempty" => some (.domain "text" (-1))
  | "dia" | "orderedpair" | "orderedarray" => some (.domain "_int4" (-1))
  | "inotnull" | "domainint4" | "mydomain" => some (.domain "int4" (-1))
  | "dcomptype" => some (.domain "comptype" (-1))
  | "dcomptypea" => some (.domain "_comptype" (-1))
  | "rgb" => some (.domain "rainbow" (-1))
  | "restrictedrange" => some (.domain "int4range" (-1))
  | "restrictedmultirange" => some (.domain "int4multirange" (-1))
  | "comptype" | "xy_tuple" => some (.composite ["int4","int4"])
  | "complex" => some (.composite ["float8","float8"])
  | "quad" => some (.composite ["complex","complex"])
  | "fullname" => some (.composite ["text","text"])
  | "base" => some (.composite ["int4"])
  | "derived" => some (.inherits "base")
  | "test_ext_type" => some .shell
  | "textrange" => some (.range "text" "textmultirange" (some "C"))
  | "mydomainrange" => some (.range "mydomain" "mydomainmultirange" none)
  | "float8range" => some (.range "float8" "float8multirange" none)
  | "cube" => some (.extension "1.5")
  | "hstore" => some (.extension "1.8")
  | "ltree" | "isn" => some (.extension "1.2")
  | "tid" | "xml" | "aclitem" | "name" => some .builtin
  | "test1" | "test1list" | "test1n" | "test1none" => some (.routine ["hstore"] "int4")
  | "test1arr" => some (.routine ["_hstore"] "int4")
  | "echo_me" => some (.routine ["rainbow"] "text")
  | "foreach_test" => some (.routine ["anyarray"] "void")
  | "stats_test_func1" | "stats_test_func2" | "unreserved_test" => some (.routine [] "int4")
  | "regress_hasprivs" | "regress_priv_user1" | "regress_priv_user2" | "regress_\"quoted" => some .role
  | n => (CastActions.labels n).map Definition.enumeration

def requirement (n : Name) : Json :=
  let obj := fun (k : String) (fields : List (String × Json)) =>
    Json.mkObj ([("kind",toJson k),("name",toJson n)] ++ fields)
  match reference n with
  | some (.domain b m) => obj "domain" [("base",toJson b),("typmod",toJson m)]
  | some (.composite ts) => obj "composite" [("attributes",toJson ts)]
  | some (.enumeration vs) => obj "enum" [("labels",toJson vs)]
  | some (.extension v) => obj "extension" [("version",toJson v)]
  | some (.range e m c) => obj "range" [("element",toJson e),("multirange",toJson m),("collation",toJson c)]
  | some (.inherits p) => obj "inherits" [("parent",toJson p)]
  | some (.routine a r) => obj "routine" [("arguments",toJson a),("result",toJson r)]
  | some .role => obj "role" []
  | some .shell => obj "shell" []
  | some .builtin => obj "builtin" []
  | none => .null

structure Result where
  name : Name
  logical : Name
  required : List Name
  nullable : Bool := false
  issue : Option String := none
  deriving Repr, DecidableEq

private def resolve : Nat → Name → Int → Name × Int
  | 0,n,m => (n,m)
  | fuel+1,n,m =>
    match reference n with
    | some (.domain b mod) => resolve fuel b mod
    | _ => (n,m)

def Result.wire (c : Result) : Name × Int := resolve 4 c.logical (-1)

def Result.collation (c : Result) : Option String :=
  -- The name parameter in the catalog description signatures gives
  -- their text result the input collation of pg_catalog.name.
  if c.logical == "text" && c.required.contains "name" then some "C"
  else if ["text","varchar"].contains c.wire.1 then some "default" else none

def Result.json (c : Result) : Json :=
  Json.mkObj [("name",toJson c.name),("type",toJson c.logical),("pgType",toJson c.wire.1),
    ("typmod",toJson c.wire.2),("collation",toJson c.collation),("nullable",toJson c.nullable)]

private def clean (s : String) := s.utf8ByteSize ≤ 4096 && !s.toList.contains '\u0000'

private def little : Advanced.Expr → Bool
  | .literal (.int n) => n ≥ 0 && n ≤ 2147483647
  | _ => false

private def decimal (s : String) : Bool :=
  match s.splitOn "." with
  | [a,b] => !a.isEmpty && !b.isEmpty && s.length ≤ 18 && (a ++ b).toList.all Char.isDigit
  | _ => false

private def realAtom : Advanced.Expr → Bool
  | .null => true
  | .decimal s => decimal s
  | e => little e

private def textAtom : Advanced.Expr → Bool
  | .null => true
  | .literal (.text s) => clean s
  | _ => false

private def complex : Advanced.Expr → Bool
  | .row [l,r] => realAtom l && realAtom r
  | _ => false

private def integers : Advanced.Expr → Bool
  | .row [l,r] => little l && little r
  | _ => false

private def homogeneous (atom : Advanced.Expr → Bool) : Nat → Advanced.Expr → Bool
  | fuel+1,.array xs => !xs.isEmpty && (xs.all atom || xs.all (homogeneous atom fuel))
  | _,_ => false

private def textExpr : Nat → Advanced.Expr → Bool
  | fuel+1,.call ["repeat"] [v,k] => little k && textExpr fuel v
  | fuel+1,.concat l r => textExpr fuel l && textExpr fuel r
  | _,e => textAtom e

private def unwrap (l r s : String) : Option String := do
  guard (s.startsWith l && s.endsWith r && s.length ≥ l.length + r.length)
  return ((s.drop l.length).dropEnd r.length).toString

/-- The record input procedure expects one fewer unquoted commas than
attributes. A backslash protects one byte, paired quotes leave quote state
unchanged, and spaces outside the parentheses are ignored. -/
private def recordOK (s : String) (arity : Nat) : Bool := Id.run do
  let some fields := unwrap "(" ")" s.trimAscii.toString | return false
  let mut count := 1
  let mut quoted := false
  let mut escaped := false
  for c in fields.toList do
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted && c == ')' then return false
    else if !quoted && c == ',' then count := count + 1
  return !quoted && !escaped && count == arity

private def bounded (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 8 && s.toList.all Char.isDigit

private def malformed (bad : Bool) : Option String := if bad then some "22P02" else none

private def input (n s : String) : Option Result := do
  guard (clean s)
  let out : Result := ⟨n,n,[n],false,none⟩
  match n with
  | "test_ext_type" => return {out with issue := some "42704"}
  | "fullname" => return {out with issue := malformed (!recordOK s 2)}
  | "tid" =>
    let [l,r] := (← unwrap "(" ")" s).splitOn "," | none
    guard (l.length ≤ 10 && r.length ≤ 10 && (l ++ r).toList.all Char.isDigit)
    let a ← l.toNat?
    let b ← r.toNat?
    return {out with issue := malformed (a ≥ 4294967296 || b ≥ 65536)}
  | "domainvarchar" | "dnull" | "dnotnull" | "nonempty" => return out
  | "dtop" => return {out with required := [n,"dinter","vchar4"]}
  | "dia" | "orderedarray" | "orderedpair" =>
    guard (((← unwrap "{" "}" s).splitOn ",").all bounded)
    return out
  | "regrole" =>
    guard (reference s == some .role)
    return {out with required := [s]}
  | "regprocedure" =>
    let fn ← unwrap "" "()" s
    guard (reference fn == some (.routine [] "int4"))
    return {out with required := [fn]}
  | "aclitem" =>
    let [grantee,priv] := s.splitOn "=r*/" | none
    guard (priv == grantee)
    let name := (← unwrap "\"" "\"" grantee).replace "\"\"" "\""
    if name.isEmpty then return {out with issue := some "22P02"}
    guard (reference name == some .role && grantee == "\"" ++ name.replace "\"" "\"\"" ++ "\"")
    return {out with required := [n,name]}
  | _ =>
    let base := if n == "rgb" then "rainbow" else n
    let labels ← CastActions.labels base
    return {out with required := [n,base],issue := malformed (!labels.contains s)}

private def converted (k : TypeProjection.Kind) (s : String) : Bool :=
  match k.convert (.unknown s) with
  | .ok () => true
  | .error _ => false

/-- Strict ISBN-10 permits X for a final value of ten. Normalize only
internal separators, before computing the weighted checksum. -/
private def publicationOK (n s : String) : Bool := Id.run do
  let some kind := TypeProjection.stock n | return false
  if kind.extension != some "isn" || !clean s || s.startsWith "-" || s.endsWith "-" ||
      s.contains "--" then return false
  let digits := s.replace "-" ""
  if ["isbn","isbn13"].contains n && digits.length == 10 && digits.endsWith "X" then
    let body := (digits.dropEnd 1).toString.toList
    return body.all Char.isDigit &&
      body.zipIdx.foldl (fun v (c,i) => v + (c.toNat - 48)*(10-i)) 10 % 11 == 0
  return converted kind digits

private def publication : Advanced.Expr → Option Result
  | .cast (.literal (.text s)) ⟨.named none n,[]⟩ => do
    guard (publicationOK n s)
    return ⟨n,n,["isn"],false,none⟩
  | .cast (.cast (.literal (.text s)) ⟨.named none src,[]⟩) ⟨.named none dst,[]⟩ => do
    guard (publicationOK src s && publicationOK dst s)
    guard (src == "ean13" || src == dst ++ "13")
    return ⟨dst,dst,["isn"],false,none⟩
  | _ => none

private def simpleWord (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isAlpha

private def emptyTags (s : String) : Bool := Id.run do
  if s.isEmpty then return false
  let parts := s.splitOn "/>"
  return parts.getLast? == some "" && parts.dropLast.all fun p =>
    p.startsWith "<" && simpleWord (p.drop 1).toString

/-- XML CONTENT with a document type declaration must parse as one
document. Restrict the grammar to empty elements, ASCII names, and prolog
comments and processing instructions with plain character data. -/
private def document (s : String) : Option Result := do
  guard (clean s && s.toList.all fun c => (c.toNat ≥ 32 && c.toNat < 127) || ['\n','\r','\t'].contains c)
  let [before,after] := s.splitOn "<!DOCTYPE " | none
  let name := String.ofList (after.toList.takeWhile Char.isAlpha)
  guard (simpleWord name && after.startsWith (name ++ ">"))
  let body := (after.drop (name.length+1)).toString.trimAscii.toString
  guard (emptyTags body)
  let mut pre := before
  if pre.startsWith "<?xml version=\"1.0\"?>" then
    pre := (pre.drop "<?xml version=\"1.0\"?>".length).toString
  for _ in [:16] do
    pre := pre.trimAscii.toString
    if pre.startsWith "<!--" then
      let head::tail := ((pre.drop 4).toString.splitOn "-->") | none
      guard (!tail.isEmpty && !head.contains "--" && !head.endsWith "-")
      pre := String.intercalate "-->" tail
    else if pre.startsWith "<?" then
      let head::tail := ((pre.drop 2).toString.splitOn "?>") | none
      guard (!tail.isEmpty && !head.toLower.startsWith "xml" &&
        (head.splitOn " ").all simpleWord)
      pre := String.intercalate "?>" tail
    else break
  guard (pre.isEmpty || simpleWord pre || emptyTags pre)
  return ⟨"xml","xml",["xml"],false,if pre.isEmpty && (body.splitOn "/>").length == 2 then
    none else some "2200N"⟩

/-- Positive decimal bounds in units of 10^-8. Both coefficients and
exponents are small enough that conversion to float8 stays finite. -/
private def endpoint (s : String) : Option Nat := do
  let (base,power) ← match s.trimAscii.toString.toLower.splitOn "e" with
    | [b] => some (b,0)
    | [b,e] => do
      guard (e.length == 1 && e.toList.all Char.isDigit)
      pure (b,← e.toNat?)
    | _ => none
  let (l,r) ← match base.splitOn "." with
    | [l] => some (l,"")
    | [l,r] => some (l,r)
    | _ => none
  guard (bounded l && (r.isEmpty || bounded r))
  return (← (l ++ r).toNat?) * 10 ^ (8 + power - r.length)

private def member (container arg : Advanced.Expr) : Option Result := do
  let .cast (.literal (.text s)) ⟨.named none n,[]⟩ := container | none
  guard (clean s)
  let multi := n.endsWith "multirange"
  let bounds ← if multi then unwrap "{" "}" s else some s
  let [l,r] := (← unwrap "[" ")" bounds).splitOn "," | none
  let ok : Result := ⟨"?column?","bool",[n],false,none⟩
  if n == "float8range" || n == "float8multirange" then
    let .cast (.decimal d) ⟨.named none "float8",[]⟩ := arg | none
    guard (decimal d && (← endpoint l) ≤ (← endpoint r))
    return {ok with required := ["float8range"]}
  guard (bounded l && bounded r && (← l.toNat?) ≤ (← r.toNat?))
  if n == "mydomainrange" || n == "mydomainmultirange" then
    let .cast v ⟨.named none "mydomain",[]⟩ := arg | none
    guard (little v)
    return {ok with required := ["mydomainrange","mydomain"]}
  guard (["restrictedrange","restrictedmultirange"].contains n && little arg)
  return ok

private def named (n : Name) (e : Advanced.Expr) : Option Result := do
  let out : Result := ⟨n,n,[n],false,none⟩
  match n,e with
  | "xml",.literal (.text s) => document s
  | _,.literal (.text s) => input n s
  | "cube",.cast (.literal (.text s)) ⟨.text,[]⟩ =>
    guard (clean s)
    return out
  | "hstore",.cast (.literal (.text s)) ⟨.array .text,[]⟩ =>
    guard (clean s && LiteralInput.classify (.array .text) s == .accepted)
    return out
  | "hstore",.array _ =>
    guard (homogeneous textAtom 6 e)
    return {out with name := "array"}
  | "lquery",.concat _ _ =>
    guard (textExpr 6 e)
    return {out with required := ["ltree"],nullable := true}
  | "dnotnull",.cast .null ⟨.named none "dnull",[]⟩ =>
    return {out with required := [n,"dnull"],nullable := true}
  | "rgb",.cast (.literal (.text s)) ⟨.named none "rainbow",[]⟩ =>
    let base ← input "rainbow" s
    return {out with required := [n,"rainbow"],issue := base.issue}
  | "base",.cast .null ⟨.named none "derived",[]⟩ =>
    return {out with required := [n,"derived"],nullable := true}
  | "oid",.cast (.literal (.text s)) ⟨.named none "regprocedure",[]⟩ =>
    let reg ← input "regprocedure" s
    return {out with required := reg.required}
  | "textmultirange",.call ["textrange"] [a,b] =>
    guard (textExpr 4 a && textExpr 4 b)
    return {out with name := "textrange",required := ["textrange"]}
  | "textmultirange",.cast (.literal (.text s)) ⟨.named none "textrange",[]⟩ =>
    guard (converted .textRange s)
    return {out with required := ["textrange"]}
  | "fullname",.row [a,b] =>
    guard (textAtom a && textAtom b)
    return {out with name := "row"}
  | "complex",.row _ =>
    guard (complex e)
    return {out with name := "row"}
  | "quad",.row [a,b] =>
    guard (complex a && complex b)
    return {out with name := "row",required := [n,"complex"]}
  | "dcomptype",.row _ =>
    guard (integers e)
    return {out with name := "row",required := [n,"comptype"]}
  | "dcomptypea",.array _ =>
    guard (homogeneous integers 6 e)
    return {out with name := "array",required := [n,"comptype"]}
  | "orderedpair",.array _ | "orderedarray",.array _ =>
    guard (homogeneous little 6 e)
    return {out with name := "array"}
  | _,.null =>
    guard (["inotnull","dnotnull","domainint4","dnull","dia","domainvarchar"].contains n)
    return {out with nullable := true}
  | _,_ =>
    guard (["inotnull","domainint4","mydomain"].contains n && little e)
    return out

private def direct : Advanced.Expr → Option Result
  | .cast e ⟨.named none n,[]⟩ => named n e
  | .cast (.literal (.text s)) ⟨.array (.named none n),[]⟩ => do
    let labels ← CastActions.labels n
    let values := (← unwrap "{" "}" s).splitOn ","
    guard (clean s && values.all fun v => simpleWord v && v.toLower != "null")
    return ⟨n,"_" ++ n,[n],false,malformed (!values.all labels.contains)⟩
  | _ => none

/-- COALESCE retains a domain if every argument has that domain type.
A mixture with its base reduces to the base. Integer array append uses
the anycompatiblearray overload after the same reduction. -/
private def typedArgument : Advanced.Expr → Option Result
  | .coalesce args => do
    guard (!args.isEmpty)
    let names ← args.mapM fun e => do
      if little e then return "int4"
      let c ← direct e
      guard (c.logical == "domainint4")
      return c.logical
    guard (names.contains "domainint4")
    return ⟨"coalesce",if names.contains "int4" then "int4" else "domainint4",
      ["domainint4"],true,none⟩
  | .concat l r => do
    let c ← direct l
    guard (c.logical == "dia" && little r)
    return ⟨"?column?","_int4",c.required,false,none⟩
  | e => direct e

private def hstoreArg : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.named none "hstore",[]⟩ => converted .hstore s
  | _ => false

private def description (fn : Name) (arg : Advanced.Expr) (catalog : String) : Option Result := do
  let a ← direct arg
  guard (clean catalog)
  guard (fn == "shobj_description" && a.logical == "regrole" ||
    fn == "obj_description" && a.logical == "regprocedure")
  return ⟨fn,"text","name" :: a.required,true,none⟩

private def operation : Advanced.Expr → Option Result
  | .binary op x y => do
    guard (op == .eq || op == .ne)
    let l ← publication x
    let r ← publication y
    guard (l.logical == "ean13" || r.logical == "ean13")
    return ⟨"?column?","bool",["isn"],false,none⟩
  | .containment a b false => member a b
  | .isNull (.call [fn] [arg,.literal (.text catalog)]) _ => do
    let c ← description fn arg catalog
    return ⟨"?column?","bool",c.required,false,none⟩
  | .call [fn] [arg,.literal (.text catalog)] => description fn arg catalog
  | .call ["makeaclitem"] [a,b,.literal (.text priv),.literal (.bool _)] => do
    let grantor ← direct a
    let grantee ← direct b
    guard (grantor.logical == "regrole" && grantee.logical == "regrole" && clean priv)
    return ⟨"makeaclitem","aclitem",grantor.required ++ grantee.required,false,none⟩
  | .call ["foreach_test"] [.cast a ⟨.array (.named none "xy_tuple"),[]⟩] => do
    guard (homogeneous integers 6 a)
    return ⟨"foreach_test","void",["xy_tuple","foreach_test"],true,none⟩
  | .call ["test1arr"] [.array (h::rest)] => do
    guard (hstoreArg h && rest.all fun
      | .literal (.text s) => converted .hstore s
      | e => hstoreArg e)
    return ⟨"test1arr","int4",["hstore","test1arr"],true,none⟩
  | .call [n] [arg] => do
    if reference n == some (.routine ["hstore"] "int4") && hstoreArg arg then
      return ⟨n,"int4",["hstore",n],true,none⟩
    let a ← typedArgument arg
    if n == "pg_typeof" then
      return ⟨n,"regtype",a.required,false,a.issue⟩
    if n == "array_dims" && a.wire.1 == "_int4" then
      return ⟨n,"text",a.required,true,a.issue⟩
    guard (n == "echo_me" && a.logical == "rainbow")
    return ⟨n,"text",n::a.required,true,a.issue⟩
  | _ => none

structure Plan where
  items : List Result
  deriving DecidableEq

def Plan.required (p : Plan) := (p.items.flatMap Result.required).eraseDups
def Plan.fault (p : Plan) := p.items.findSome? Result.issue

def prepare (q : Advanced.Query) : Option Plan := do
  let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (items.length ≤ 1664)
  let outputs ← items.mapM fun item => do
    let .expression e alias := item | none
    guard (alias.all TableNamespace.idOK)
    let c ← direct e <|> publication e <|> operation e
    return {c with name := alias.getD c.name}
  return ⟨outputs⟩

abbrev Environment := Name → Option Definition

def Matches (env : Environment) (p : Plan) : Prop :=
  ∀ n ∈ p.required, ∃ d, reference n = some d ∧ env n = some d

inductive Decision where
  | reject (sqlstate : String)
  | project (items : List Result)
  deriving DecidableEq

def Plan.decision (p : Plan) : Decision :=
  match p.fault with
  | some s => .reject s
  | none => .project p.items

inductive Analysis (env : Environment) (q : Advanced.Query) : Decision → Prop where
  | analyze (shape : prepare q = some p) (matched : Matches env p) :
      Analysis env q p.decision

structure Certificate (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  plan : Plan
  shape : prepare q = some plan
  known : plan.required.all (fun n => (reference n).isSome) = true
  conditional : plan.required ≠ []

theorem Certificate.precise (c : Certificate src q) :
    Analysis env q verdict ↔ Matches env c.plan ∧ verdict = c.plan.decision := by
  constructor
  · intro proof
    cases proof with
    | analyze shape matched =>
      cases Option.some.inj (shape.symm.trans c.shape)
      exact ⟨matched,rfl⟩
  · rintro ⟨matched,rfl⟩
    exact .analyze c.shape matched

theorem Certificate.witness (c : Certificate src q) : Analysis reference q c.plan.decision := by
  apply Analysis.analyze c.shape
  intro n used
  have e := List.all_eq_true.mp c.known n used
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp e
  exact ⟨d,hd,hd⟩

theorem Certificate.shadowed (c : Certificate src q) (used : n ∈ c.plan.required)
    (changed : env n ≠ reference n) : ¬ Analysis env q verdict := by
  intro proof
  obtain ⟨_,expected,actual⟩ := (c.precise.mp proof).1 n used
  exact changed (actual.trans expected.symm)

theorem Certificate.projected (c : Certificate src q) (ok : Analysis env q (.project cols)) :
    c.plan.fault = none ∧ cols = c.plan.items := by
  have h := (c.precise.mp ok).2
  unfold Plan.decision at h
  cases e : c.plan.fault <;> simp [e] at h
  exact ⟨rfl,h⟩

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  match shape : prepare q with
  | some p =>
    if known : p.required.all (fun n => (reference n).isSome) then
      if used : p.required ≠ [] then
        if compact : IndexContract.Lookup.compact schema then
          match empty : Advanced.decodeCatalogJson schema with
          | .ok [] => return ⟨compact,empty,p,shape,known,used⟩
          | _ => none
    none
  | none => none

def Certificate.issue (c : Certificate src q) : Option String := c.plan.fault

def Certificate.columns (c : Certificate src q) : List Json :=
  c.plan.items.map fun col =>
    let field := CastActions.Field.mk col.name col.logical (-1)
    Json.mkObj [("name",toJson col.name),("type",toJson field.sql),("nullable",toJson col.nullable)]

def Certificate.collations (c : Certificate src q) : List (Option String) :=
  c.plan.items.map Result.collation

def Certificate.json (c : Certificate src q) : Json :=
  Json.mkObj [("kind",toJson "select-type-bindings"),("conditions",toJson conditions),
    ("requires",toJson (c.plan.required.map requirement)),("sqlstate",toJson c.issue),
    ("status",toJson (if c.issue.isSome then "invalid" else "valid")),
    ("descriptor",toJson (if c.issue.isSome then [] else c.plan.items.map Result.json))]

end SQLean.SelectContract.TypeBindings
