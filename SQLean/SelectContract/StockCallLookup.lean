import SQLean.SelectContract.StockCalls
import SQLean.NominalContract.Checker
import SQLean.SelectContract.SearchObject
import SQLean.TextSearchContract.Checker
import SQLean.IndexContract.Lookup
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types
import SQLean.CallContract.Spec
import SQLean.CallContract.Json

namespace SQLean.SelectContract.StockCallLookup
open Advanced StockCalls
open Lean (Json toJson)

def profileName := "sqlean-pg16-stock-call-inputs-v0.1"

private def standalone (schema : String) (field : Name) : Bool := Id.run do
  let .ok obj := Json.parse schema >>= Json.getObj? | return false
  return obj.toList.all (fun (k,v) => k == "tables" || k == field ||
    (k == "rawModeVariables" && v == Json.arr #[]))

private def simple : Nat → Advanced.Expr → Bool
  | _+1,.literal _ | _+1,.null | _+1,.decimal _ | _+1,.cast (.literal _) _
  | _+1,.cast .null _ | _+1,.unary .neg (.literal (.int _)) => true
  | k+1,.array es => es.all (simple k)
  | _,_ => false

private def args? (n : Name) (args : List Advanced.Expr) :
    Option {t // Arguments n args t} := do
  guard (args.all (simple 8))
  let typed ← (checkExprList 256 [] .empty args).toOption
  let cs ← (checkCollationList 256 .basicV37 [] .empty args).toOption
  if ok : typed.uses = [] ∧ cs.types = typed.types ∧
      cs.derivations.all (fun c => c == .none || c == .implicit .databaseDefault) = true then
    match hit : result n args typed.types with
    | none => none
    | some t => return ⟨t,⟨typed.types,cs.derivations,ok.1 ▸ typed.valid,ok.2.1 ▸ cs.valid,ok.2.2,hit⟩⟩
  none

structure Projection (schema : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact schema = true
  empty : Advanced.decodeCatalogJson schema = .ok []
  name : Name
  column : OutputColumn
  proof : Projects q name column

def project? (schema : String) (q : Advanced.Query) : Option (Projection schema q) := do
  if compact : IndexContract.Lookup.compact schema then
    match empty : Advanced.decodeCatalogJson schema with
    | .ok [] =>
      match shape : q with
      | ⟨.select ⟨[.expression (.call path args) alias],none,none,[],none,false,[]⟩,
          [],false,[],none,none,[],false⟩ =>
        guard (alias.all TableNamespace.idOK)
        match stock : builtinName path with
        | none => none
        | some name =>
          let ⟨_,checked⟩ ← args? name args
          return ⟨compact,empty,name,_,shape.symm ▸ Projects.scalar stock checked⟩
      | ⟨.select ⟨[.all none none],some (.rangeFunction (.call path args) alias labels _ false),
          none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
        guard (alias.all TableNamespace.idOK && labels.all TableNamespace.idOK)
        match stock : builtinName path with
        | none => none
        | some name =>
          if one : labels.length ≤ 1 then
            let ⟨_,checked⟩ ← args? name args
            return ⟨compact,empty,name,_,shape.symm ▸ Projects.range stock checked one⟩
          none
      | _ => none
    | _ => none
  none

def projectConditions := [
  "The written function resolves to its stock pg_catalog declaration. No competing routine, type conversion or hook changes resolution.",
  "All argument types, literal input functions and collations are stock PostgreSQL 16.15. Array shape and data-dependent execution errors remain outside analysis."]

def routines (r : CallContract.Registry) : List Name :=
  InitialCatalog.routineNames ++ r.definitions.map (·.name)

private structure Missing (reg : CallContract.Registry) (f : Advanced.From) where
  name : Name
  call : Advanced.Expr
  needed : RequiredRange call f
  args : List Advanced.Expr
  site : written call = some (name,args)
  absent : ¬ Binding (routines reg) InitialCatalog.catalogNames name args

private def missing? (reg : CallContract.Registry) (e : Advanced.Expr) (edge : RequiredRange e f) :
    Option (Missing reg f) := do
  match site : written e with
  | none => none
  | some (n,args) =>
    guard (RoutineContract.exactIdentifier n)
    if ok : n ∉ routines reg ∧ n ∉ InitialCatalog.catalogNames ∧ (args.length ≠ 1 ∨ args.all atom = true) then
      return ⟨n,e,edge,args,site,unbound ok.1 ok.2.1 ok.2.2⟩
    none

private def source? (reg : CallContract.Registry) : (f : Advanced.From) → Option (Missing reg f)
  | .rangeFunction e .. => missing? reg e .call
  | .functionTable _ (e::_) => missing? reg e .first
  | .join _ l r _ =>
    (source? reg l).map (fun m => ⟨_,_,.left m.needed,_,m.site,m.absent⟩) <|>
      (source? reg r).map fun m => ⟨_,_,.right m.needed,_,m.site,m.absent⟩
  | _ => none

structure RangeMiss (schema : String) (q : Advanced.Query) where
  reg : CallContract.Registry
  empty : Advanced.decodeCatalogJson schema = .ok []
  supplied : CallContract.decodeRegistry schema = .ok (some reg)
  valid : reg.wellFormed = true
  name : Name
  excludes : ¬ RangeBound (routines reg) InitialCatalog.catalogNames q

def range? (schema : String) (q : Advanced.Query) : Option (RangeMiss schema q) := do
  guard (standalone schema "routineRegistry")
  match empty : Advanced.decodeCatalogJson schema, supplied : CallContract.decodeRegistry schema with
  | .ok [],.ok (some reg) =>
    guard (reg.concrete && reg.searchPath == ["public"] &&
      reg.definitions.all (fun r => r.schema == some "public" && RoutineContract.exactIdentifier r.name))
    if valid : reg.wellFormed then
      match body : q.body with
      | .select s =>
        match src : s.source with
        | some f =>
          let m ← source? reg f
          return ⟨reg,empty,supplied,valid,m.name,fun h =>
            m.absent (h s f m.call m.name m.args body src m.needed m.site)⟩
        | _ => none
      | _ => none
    none
  | _,_ => none

structure BadNotation (schema : String) (q : Advanced.Query) : Type where
  compact : IndexContract.Lookup.compact schema = true
  empty : Advanced.decodeCatalogJson schema = .ok []
  excludes : ¬ RangeNotation q

def notation? (schema : String) (q : Advanced.Query) : Option (BadNotation schema q) := do
  if compact : IndexContract.Lookup.compact schema then
    match empty : Advanced.decodeCatalogJson schema, shape : q.body with
    | .ok [],.select s =>
      match src : s.source with
      | some (.rangeFunction (.namedCall path args) ..) =>
        if bad : ¬ Ordered args then
          return ⟨compact,empty,fun ok => bad (ok s _ path args shape src .call)⟩
        none
      | _ => none
    | _,_ => none
  none

def rangeConditions := [
  "The supplied routineRegistry lists every callable public signature. Only the stock pg_catalog precedes public.",
  "No additional types, conversions, composite attributes or hooks can supply the unqualified range call. Another check may set the first SQLSTATE."]

structure SearchMiss (schema : String) (q : Advanced.Query) where
  state : TextSearchContract.State
  empty : Advanced.decodeCatalogJson schema = .ok []
  supplied : TextSearchContract.decode schema = .ok (some state)
  legal : TextSearchContract.legal state = true
  dictionary : Bool
  raw : String
  input : SearchObject.Missing q dictionary raw
  excludes : ¬ SearchBound state (SearchObject.stockNames dictionary) dictionary raw

def search? (schema : String) (q : Advanced.Query) : Option (SearchMiss schema q) := do
  guard (standalone schema "textSearchState")
  let ⟨dictionary,raw,input⟩ ← SearchObject.refute? q
  match empty : Advanced.decodeCatalogJson schema, supplied : TextSearchContract.decode schema with
  | .ok [],.ok (some state) =>
    guard (state.searchPath == ["public"] && !state.namespaces.contains "pg_catalog" &&
      (state.dictionaries.map (·.id) ++ state.configurations.map (·.id)).all fun p =>
        RoutineContract.exactIdentifier p.1 && RoutineContract.exactIdentifier p.2)
    if valid : TextSearchContract.legal state then
      if missing : raw.toLower ∉ SearchObject.stockNames dictionary ∧
          raw.toLower ∉ suppliedNames state dictionary then
        return ⟨state,empty,supplied,valid,dictionary,raw,input,noSearchInput missing.1 missing.2⟩
    none
  | _,_ => none

def searchConditions := [
  "The effective path is the stock pg_catalog followed by public. The supplied textSearchState lists every non-system dictionary and configuration on it.",
  "The affected text search calls and their regdictionary or regconfig input functions use stock PostgreSQL 16.15 bindings. No competing overload or hook participates."]

end SQLean.SelectContract.StockCallLookup

namespace SQLean.SelectContract.StockCallLookup
open Advanced StockCalls.Xml
open Lean (Json toJson)

mutual
  private def input? : Nat → (expected : Bool) → (e : Advanced.Expr) → Option {a // Input expected e a}
    | 0,_,_ => none
    | _+1,_,.null => some ⟨_,.null⟩
    | _+1,false,.literal (.text _) => some ⟨_,.textLiteral⟩
    | _+1,true,.literal (.text s) =>
      if ok : content s then some ⟨_,.contentLiteral ok⟩ else none
    | _+1,_,.cast (.literal (.text s)) ⟨.named ns "xml",[]⟩ =>
      if ok : ns.all (· == "pg_catalog") = true ∧ content s = true then
        some ⟨_,.explicit ok.1 ok.2⟩ else none
    | _+1,_,.call path [arg] =>
      if ok : builtinName path = some "xmlcomment" ∧ text arg = true then
        some ⟨_,.comment ok.1 ok.2⟩ else none
    | k+1,_,.pgScalar (.xml form) es => do
      if ok : supports form es then
        let ⟨args,proof⟩ ← inputs? k form 0 es
        match selected : pgFormSelection (.xml form) args (es.map pgStringLiteral) (es.map pgColumnName) with
        | .ok _ => return ⟨_,.form ok proof selected⟩
        | _ => none
      none
    | _,_,_ => none

  private def inputs? : Nat → (form : XmlForm) → (i : Nat) → (es : List Advanced.Expr) →
      Option {args // Inputs form i es args}
    | 0,_,_,_ => none
    | _+1,_,_,[] => some ⟨[],.nil⟩
    | k+1,form,i,e::es => do
      let ⟨_,head⟩ ← input? k (expects form i) e
      let ⟨_,tail⟩ ← inputs? k form (i+1) es
      return ⟨_,.cons head tail⟩
end

private def expression? (e : Advanced.Expr) : Option {t // Expression e t} := do
  match shape : e with
  | .pgScalar (.document _) [doc] =>
    let ⟨.known t,h⟩ ← input? 64 false doc | none
    if valid : t.base = xml then return ⟨_,shape.symm ▸ Expression.document h valid⟩
    none
  | .call path [query,doc] =>
    match stock : builtinName path with
    | some n =>
      if ok : (n = "xpath" ∨ n = "xpath_exists") ∧ text query = true then
        let ⟨.known t,h⟩ ← input? 64 true doc | none
        if valid : t.base = xml then return ⟨_,shape.symm ▸ Expression.xpath stock ok.1 ok.2 h valid⟩
      none
    | _ => none
  | .call path (x::y::z::tail) =>
    match stock : builtinName path with
    | some n =>
      if fits : cursorArgs n (x::y::z::tail) then return ⟨_,shape.symm ▸ Expression.cursor stock fits⟩
      none
    | _ => none
  | _ =>
    let ⟨.known _,h⟩ ← input? 64 false e | none
    return ⟨_,.typed h⟩

def xmlProfile := "sqlean-pg16-supplied-xml-v0.1"

def xmlConditions := [
  "The XML input mode is CONTENT, with UTF8 encoding and PostgreSQL XML support. The effective path begins with an unmodified pg_catalog.",
  "XML and cursor functions resolve to their stock declarations. No hook or overload changes analysis. XML operation results, XPath evaluation and portal availability remain external."]

def contentSelected (schema : String) : Bool := Id.run do
  let .ok obj := Json.parse schema >>= Json.getObj? | return false
  return obj.get? "xmlOption" == some (toJson "content") &&
    obj.toList.all (fun (k,v) => ["tables","typeCatalog","xmlOption"].contains k ||
      (k == "rawModeVariables" && v == Json.arr #[]))

structure XmlProjection (schema : String) (q : Advanced.Query) where
  selected : contentSelected schema = true
  empty : Advanced.decodeCatalogJson schema = .ok []
  types : NominalContract.Snapshot
  decoded : NominalContract.decode? schema = .ok (some types)
  valid : NominalContract.WellFormed types
  stock : types.searchPath = ["pg_catalog","public"] ∧
    types.closedNamespaces = ["pg_catalog","public"] ∧ types.enums = [] ∧
    types.otherTypes = [] ∧ types.relations = []
  column : OutputColumn
  proof : StockCalls.Xml.Projection q column

def xml? (schema : String) (q : Advanced.Query) : Option (XmlProjection schema q) := do
  if selected : contentSelected schema then
    match empty : Advanced.decodeCatalogJson schema, supplied : NominalContract.decode? schema with
    | .ok [],.ok (some s) =>
      if valid : NominalContract.WellFormed s then
        if stock : s.searchPath = ["pg_catalog","public"] ∧
            s.closedNamespaces = ["pg_catalog","public"] ∧ s.enums = [] ∧
            s.otherTypes = [] ∧ s.relations = [] then
          match shape : q with
          | ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
            guard (alias.all TableNamespace.idOK)
            let ⟨_,proof⟩ ← expression? e
            return ⟨selected,empty,s,supplied,valid,stock,_,shape.symm ▸ StockCalls.Xml.Projection.single proof⟩
          | _ => none
      none
    | _,_ => none
  none

end SQLean.SelectContract.StockCallLookup
