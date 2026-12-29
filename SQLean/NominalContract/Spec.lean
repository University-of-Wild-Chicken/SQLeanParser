import SQLean.SelectContract.Spec

namespace SQLean.NominalContract
open Advanced SelectContract

def profileName := "sqlean-pg16-catalog-cast-v0.1"

structure Identity where
  schema : Name
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure EnumType where
  id : Identity
  labels : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Effective, ordered lookup path, including pg_catalog in its actual position.
Each registered identity denotes the corresponding PostgreSQL catalog object. -/
structure Snapshot where
  searchPath : List Name
  enums : List EnumType
  relations : List Identity
  otherTypes : List Identity := []
  closedNamespaces : List Name := []
  creationSchema : Option Name := none
  database : Option Name := none
  deriving Repr, BEq, Inhabited

inductive Base where
  | enumeration (definition : EnumType)
  | regclass
  deriving Repr, BEq, DecidableEq, Inhabited

structure Target where
  base : Base
  array : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def Base.identity : Base → Identity
  | .enumeration e => e.id
  | .regclass => ⟨"pg_catalog", "regclass"⟩

def nameOK (s : String) := !s.isEmpty && !s.toList.contains '\u0000' && s.utf8ByteSize ≤ 63

def WellFormed (s : Snapshot) : Prop :=
  s.closedNamespaces.Nodup ∧ s.closedNamespaces.all nameOK ∧ s.creationSchema.all nameOK ∧
  s.searchPath.Nodup ∧ s.searchPath.contains "pg_catalog" ∧ s.searchPath.all nameOK ∧
  ((s.enums.map (·.id)) ++ s.otherTypes).Nodup ∧ s.relations.Nodup ∧
  !s.otherTypes.contains ⟨"pg_catalog", "regclass"⟩ ∧
  s.enums.all (fun e => nameOK e.id.name && nameOK e.id.schema && e.id.schema != "pg_catalog" &&
    decide e.labels.Nodup && e.labels.all (fun label => !label.toList.contains '\u0000' && label.utf8ByteSize ≤ 63)) ∧
  (s.relations ++ s.otherTypes).all (fun id => nameOK id.schema && nameOK id.name)

instance (s : Snapshot) : Decidable (WellFormed s) := by unfold WellFormed; infer_instance

def lookupBase (s : Snapshot) (schema : Option Name) (name : Name) : Option Base :=
  let schemas := schema.map List.singleton |>.getD s.searchPath
  let found := schemas.find? fun ns =>
    (ns == "pg_catalog" && (name == "regclass" || (TypeName.catalogAlias? name).isSome)) || s.enums.any (·.id == ⟨ns,name⟩) || s.otherTypes.contains ⟨ns,name⟩
  found.bind fun ns => if ns == "pg_catalog" && name == "regclass" then some .regclass
    else (s.enums.find? (·.id == ⟨ns,name⟩)).map .enumeration

def resolveName (s : Snapshot) : Advanced.TypeName → Option Target
  | .named schema name => (lookupBase s schema name).map (⟨·, false⟩)
  | .array elem | .declaredArray elem .. => (resolveName s elem).map (fun t => {t with array := true})
  | _ => none

def resolve (s : Snapshot) (t : DataType) := if t.modifiers.isEmpty then resolveName s t.name else none

def isNamed (t : DataType) := t.name.scalarBase matches .named ..

/-- A bounded subset of regclassin's identifier syntax. Other spellings
include quoted names and numeric OID strings and need separate input rules. -/
def simpleIdentifier (s : String) : Bool :=
  let first := fun (c : Char) => c == '_' || ('a' ≤ c && c ≤ 'z')
  nameOK s && s.toList.head?.any first &&
    s.toList.all (fun c => first c || c.isDigit || c == '$')

def relationFor (s : Snapshot) (value : String) : Option Identity := do
  let pieces := value.splitOn "."
  guard (pieces.all simpleIdentifier)
  match pieces with
  | [name] => s.searchPath.findSome? fun schema => s.relations.find? (· == ⟨schema,name⟩)
  | [schema,name] => s.relations.find? (· == ⟨schema,name⟩)
  | _ => none

def literalOK (s : Snapshot) : Base → String → Bool
  | .enumeration e, label => e.labels.contains label
  | .regclass, text => (relationFor s text).isSome

def bindingFits (s : Snapshot) (decl : DataType) (target : Target) : Bool :=
  let textInput := decl.modifiers.isEmpty && decl.name.scalarBase == .text
  (textInput && decl.name.isArray == target.array) || resolve s decl == some target

inductive AtomValid (s : Snapshot) (params : SelectContract.ParameterEnv) : Target → Advanced.Expr → Bool → Prop where
  | literal (valid : literalOK s base value = true) : AtomValid s params ⟨base,false⟩ (.literal (.text value)) false
  | null : AtomValid s params t .null true
  | parameter (positive : 0 < i) (binding : params.find? (·.index == i) = some b)
      (fits : bindingFits s b.type t = true) : AtomValid s params t (.parameter (.numbered i)) b.nullable
inductive InputValid (s : Snapshot) (params : SelectContract.ParameterEnv) : Target → Advanced.Expr → Bool → Prop where
  | atom (valid : AtomValid s params target e nullable) : InputValid s params target e nullable
  | array (elements : ∀ e ∈ es, ∃ nullable, AtomValid s params ⟨base,false⟩ e nullable) :
      InputValid s params ⟨base,true⟩ (.array es) false

structure Column where
  name : Name
  type : Target
  nullable : Bool
  deriving Repr, BEq, Inhabited

inductive ItemsValid (s : Snapshot) (params : SelectContract.ParameterEnv) : List Advanced.SelectItem → List Column → Prop where
  | nil : ItemsValid s params [] []
  | cons (resolved : resolve s t = some target) (typed : InputValid s params target e nullable)
      (tail : ItemsValid s params items columns) :
      ItemsValid s params (.expression (.cast e t) alias :: items)
        (⟨outputName (.cast e t) alias, target, nullable⟩ :: columns)

def projection? : Advanced.Query → Option (List Advanced.SelectItem)
  | ⟨.select ⟨items, none, none, [], none, false, []⟩, [], false, [], none, none, [], false⟩ => some items
  | _ => none

def applies (q : Advanced.Query) : Bool :=
  (projection? q).any fun items => items.any (fun item => match item with
    | .expression (.cast _ t) _ => isNamed t | _ => false)

/-- A declared schema preceding pg_catalog may bind a short built-in type
name to a different object. Ordinary names continue to require the catalog. -/
def requiresNominal (state : Option Snapshot) (type : DataType) : Bool :=
  match type.name.scalarBase with
  -- BIT '101' names the built-in unconstrained bit input type. Ordinary
  -- BIT casts have a default width of one and use a distinct type spelling.
  | .named (some "pg_catalog") "bit" => type.name.isArray || !type.modifiers.isEmpty
  | .named schema name =>
    -- These built-in types retain a named spelling in the AST. Apply the
    -- same search-path shadow check as for short names such as int4.
    -- An explicitly qualified scalar cast also has a fixed identity when
    -- projected directly. Keep declarations and unqualified names separate.
    let qualified := schema == some "pg_catalog" && (concreteType type).isNone &&
      (expressionScalarType type).isSome
    let stock := qualified || recordTarget type || (concreteType type).any fun t =>
      t.arrayElement.singleRange?.isSome ||
      match t.arrayElement with
      | .catalogAtom a => a.stockInput || a == .regconfig || a == .regdictionary
      | _ => false
    if !stock && (type.name.inStockCatalog.scalarBase matches .named ..) then true
    else state.any fun s =>
      let path := schema.map List.singleton |>.getD s.searchPath
      let first := path.find? fun ns => ns == "pg_catalog" ||
        s.enums.any (·.id == ⟨ns,name⟩) || s.otherTypes.contains ⟨ns,name⟩
      first.any (· != "pg_catalog")
  | _ => false

def appliesIn (state : Option Snapshot) (q : Advanced.Query) : Bool :=
  (projection? q).any fun items => items.any (fun item => match item with
    | .expression (.cast _ type) _ => requiresNominal state type | _ => false)

structure Certificate (s : Snapshot) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  output : List Column
  environment : WellFormed s
  parameters : ParametersWellFormed params
  valid : ∃ items, projection? q = some items ∧ items ≠ [] ∧ ItemsValid s params items output

end SQLean.NominalContract
