import SQLean.SelectContract.Checker
import SQLean.TableNamespace

/-! Initial-catalog XML input. CONTENT accepts character data and sibling
elements that DOCUMENT rejects. Keep that assumption out of the session-
independent SELECT judgment. XML serialization, XPath evaluation and errors
from constructing XML at execution are outside this parse-analysis check. -/
namespace SQLean.InitialCatalog.Xml
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-xml-v0.1"
def conditions := ["PostgreSQL XML support with UTF8 encoding, xmloption=CONTENT and stock pg_catalog types. Cursor availability, XML operation results and XPath evaluation are external."]

private def xml := ScalarType.catalogAtom .xml
private def knownXml := ScalarInput.known ⟨xml,false⟩

private def text : Advanced.Expr → Bool
  | .literal (.text _) | .null => true
  | _ => false

/-- A DTD forces the whole input through document parsing. A prefix that
can precede a fresh empty root consists only of a declaration and XML Misc.
The document scan after the split permits only a bare type name. -/
private def content (s : String) : Bool := Id.run do
  if simpleXmlContent s then return true
  let [pre,rest] := s.splitOn "<!DOCTYPE " | return false
  return s.utf8ByteSize ≤ 65536 && simpleXmlDocument (pre ++ "<d/>") &&
    simpleXmlDocument ("<!DOCTYPE " ++ rest)

private def xmlArgument (form : XmlForm) (i : Nat) : Bool :=
  match form with
  | .concat _ | .serialize .. => true
  | .root .. => i == 0
  | _ => false

/-- Only XML operands receive xml_in. An XMLELEMENT text argument stays
text, and XMLROOT's second argument is the version string. Preserve the
original formal signature and result nullability at each nested node. -/
private def input : Nat → Bool → Advanced.Expr → Option ScalarInput
  | 0,_,_ => none
  | _+1,_,.null => some (.unknown true)
  | _+1,expected,.literal (.text s) => do
    if !expected then return .unknown false
    guard (content s)
    return knownXml
  | _+1,_,.cast (.literal (.text s)) ⟨.named ns "xml",[]⟩ => do
    guard (ns.all (· == "pg_catalog") && content s)
    return knownXml
  | _+1,_,.call path [e] => do
    guard (builtinName path == some "xmlcomment" && text e)
    return .known ⟨xml,e == .null⟩
  | fuel+1,_,.pgScalar (.xml form) es => do
    match form with
    | .concat _ | .element .. => pure ()
    | .root .. => guard ((es.drop 1).all text)
    | .serialize _ target _ =>
      guard (target.name matches .text | .varchar | .char)
    | _ => none
    let inputs ← es.zipIdx.mapM fun (e,i) => input fuel (xmlArgument form i) e
    let .ok result := pgFormSelection (.xml form) inputs (es.map pgStringLiteral) (es.map pgColumnName) | none
    return .known result.result
  | _,_,_ => none

/-- The two stock cursor XML functions have strict, fixed signatures.
A string cast to REFCURSOR denotes a portal name, resolved at execution. -/
private def cursorSignature (name : Name) (args : List Advanced.Expr) : Bool := Id.run do
  let .cast (.literal (.text _)) ⟨.named ns "refcursor",[]⟩ :: rest := args | return false
  unless ns.all (· == "pg_catalog") do return false
  let flags ← match name,rest with
    | "cursor_to_xml",.literal (.int n) :: tail => do
      if n > 2147483647 then return false
      pure tail
    | "cursor_to_xmlschema",tail => pure tail
    | _,_ => return false
  return flags matches [.literal (.bool _),.literal (.bool _),.literal (.text _)]

private def expression (e : Advanced.Expr) : Option ExactType := do
  match e with
  | .pgScalar (.document _) [doc] =>
    -- Bare unknown predicates retain their existing setting-independent
    -- boundary. An explicit XML cast supplies a concrete type here.
    let .known arg ← input 32 false doc | none
    guard (arg.base == xml)
    return ⟨.bool,arg.nullable⟩
  | .call path [query,doc] =>
    let name ← builtinName path
    guard (["xpath","xpath_exists"].contains name && text query)
    let .known arg ← input 32 true doc | none
    guard (arg.base == xml)
    return ⟨if name == "xpath" then xml.asArray else .bool,query == .null || arg.nullable⟩
  | .call path args =>
    guard (cursorSignature (← builtinName path) args)
    return ⟨xml,false⟩
  | _ =>
    let .known arg ← input 32 false e | none
    return arg

/-- An empty element name or two unequal simple start and end names
cannot form XML content. Restrict the early error to bare text operands so
that no other transformation could have failed first. -/
private def malformed (s : String) : Bool := Id.run do
  let raw := s.trimAscii.toString
  if raw == "<>" then return true
  let [a,b] := raw.splitOn "></" | return false
  unless a.startsWith "<" && b.endsWith ">" do return false
  let left := (a.drop 1).toString
  let right := (b.dropEnd 1).toString
  return left != right && [left,right].all (fun name => !name.isEmpty && name.toList.all Char.isAlpha)

private def misplacedDoctype (s : String) : Bool := Id.run do
  if s.utf8ByteSize > 4096 || content s then return false
  let [pre,rest] := s.splitOn "<!DOCTYPE " | return false
  let (name,after) := rest.toList.span Char.isAlpha
  let '>' :: body := after | return false
  if name.isEmpty then return false
  -- Require a complete prefix to exclude DOCTYPE text inside a comment
  -- or CDATA section. A DTD also forbids sibling roots.
  if !simpleXmlDocument (pre ++ "<d/>") then return simpleXmlContent pre
  let root := String.ofList body
  return simpleXmlContent root && !simpleXmlDocument root

private def rejected : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.named ns "xml",[]⟩ =>
    ns.all (· == "pg_catalog") && (malformed s || misplacedDoctype s)
  | .pgScalar (.document _) [.literal (.text s)] => malformed s
  | .pgScalar (.xml (.concat _)) es =>
    es.all text && es.any (fun e => (pgStringLiteral e).any malformed)
  | _ => false

private def resolveColumn : XmlTableColumn → XmlTableColumn
  | .value n ⟨.named none "xml",[]⟩ opts => .value n ⟨.named (some "pg_catalog") "xml",[]⟩ opts
  | col => col

private def analyze (q : Advanced.Query) : Option (Except String (List OutputColumn)) := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.isEmpty &&
    q.limit.isNone && q.offset.isNone)
  let .select s := q.body | none
  guard (s.whereClause.isNone && !s.distinct && s.distinctOn.isEmpty && s.groupBy.isEmpty && s.having.isNone)
  match s.source, s.items with
  | none, [.expression e alias] =>
    guard (alias.all TableNamespace.idOK)
    if rejected e then return .error "2200N"
    let t ← expression e
    return .ok [⟨outputName e alias,t,t.base.defaultCollation⟩]
  | some (.xmlTable spec args alias cols lateral), [.all none none] =>
    let columns := spec.columns.map resolveColumn
    guard (columns != spec.columns)
    let src := Advanced.From.xmlTable {spec with columns} args alias cols lateral
    let cert ← (checkQuery .basicV37 [] [] {q with body := .select {s with source := some src}}).toOption
    return .ok cert.output
  | _,_ => none

structure Decision (q : Advanced.Query) where
  result : Except String (List OutputColumn)
  derived : analyze q = some result

def decide? (q : Advanced.Query) : Option (Decision q) :=
  match h : analyze q with
  | some r => some ⟨r,h⟩
  | none => none

end SQLean.InitialCatalog.Xml
