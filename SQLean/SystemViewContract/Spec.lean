import SQLean.SelectContract.Spec

/-! Read-only PostgreSQL information_schema domain rules. A direct projected
field keeps its SQL domain identity. RowDescription sends the corresponding
base OID and modifier. Predicates below use stock operators on base values;
there is no construction, assignment or mutation of a domain value. -/
namespace SQLean.SystemViewContract
open Advanced SelectContract

def profileName := "sqlean-pg16-information-schema-v0.1"

inductive Registry where
  | pg16
  deriving BEq, Repr, Inhabited

inductive Domain where
  | identifier | characterData | yesNo | cardinal
  deriving Repr, BEq, DecidableEq, Inhabited

def Domain.name : Domain → String
  | .identifier => "sql_identifier" | .characterData => "character_data"
  | .yesNo => "yes_or_no" | .cardinal => "cardinal_number"

def Domain.base : Domain → ScalarType
  | .identifier => .name | .characterData => .varchar [] | .yesNo => .varchar [3] | .cardinal => .int32

def Domain.collation : Domain → Option CollationId
  | .cardinal => none | _ => some .c

inductive View where
  | columns | schemata | tables
  deriving Repr, BEq, DecidableEq, Inhabited

def View.name : View → String
  | .columns => "columns" | .schemata => "schemata" | .tables => "tables"

def View.fields : View → List (Name × Domain)
  | .columns => [
    ("table_catalog", .identifier), ("table_schema", .identifier),
    ("table_name", .identifier), ("column_name", .identifier),
    ("ordinal_position", .cardinal), ("column_default", .characterData),
    ("is_nullable", .yesNo), ("data_type", .characterData),
    ("character_maximum_length", .cardinal), ("character_octet_length", .cardinal),
    ("numeric_precision", .cardinal), ("numeric_precision_radix", .cardinal),
    ("numeric_scale", .cardinal), ("datetime_precision", .cardinal),
    ("interval_type", .characterData), ("interval_precision", .cardinal),
    ("character_set_catalog", .identifier), ("character_set_schema", .identifier),
    ("character_set_name", .identifier), ("collation_catalog", .identifier),
    ("collation_schema", .identifier), ("collation_name", .identifier),
    ("domain_catalog", .identifier), ("domain_schema", .identifier),
    ("domain_name", .identifier), ("udt_catalog", .identifier),
    ("udt_schema", .identifier), ("udt_name", .identifier),
    ("scope_catalog", .identifier), ("scope_schema", .identifier),
    ("scope_name", .identifier), ("maximum_cardinality", .cardinal),
    ("dtd_identifier", .identifier), ("is_self_referencing", .yesNo),
    ("is_identity", .yesNo), ("identity_generation", .characterData),
    ("identity_start", .characterData), ("identity_increment", .characterData),
    ("identity_maximum", .characterData), ("identity_minimum", .characterData),
    ("identity_cycle", .yesNo), ("is_generated", .characterData),
    ("generation_expression", .characterData), ("is_updatable", .yesNo)]
  | .schemata => [
    ("catalog_name", .identifier), ("schema_name", .identifier),
    ("schema_owner", .identifier), ("default_character_set_catalog", .identifier),
    ("default_character_set_schema", .identifier), ("default_character_set_name", .identifier),
    ("sql_path", .characterData)]
  | .tables => [
    ("table_catalog", .identifier), ("table_schema", .identifier),
    ("table_name", .identifier), ("table_type", .characterData),
    ("self_referencing_column_name", .identifier), ("reference_generation", .characterData),
    ("user_defined_type_catalog", .identifier), ("user_defined_type_schema", .identifier),
    ("user_defined_type_name", .identifier), ("is_insertable_into", .yesNo),
    ("is_typed", .yesNo), ("commit_action", .characterData)]

def views : List View := [.columns, .schemata, .tables]

def view? (n : Name) : Option View := views.find? (fun v => v.name == n)

def conflicts (app : Catalog) : Bool :=
  app.any (fun table => table.schema == some "information_schema" && (view? table.name).isSome)

def View.baseTable (v : View) : CatalogTable :=
  {name := v.name, schema := some "information_schema", exposeUnqualified := false,
   columns := v.fields.map (fun (n,d) => {name := n, type := d.base.dataType, nullable := some true}),
   columnCollations := v.fields.filterMap (fun (n,d) => d.collation.map (fun id => (n,id)))}

def baseCatalog (_ : Registry) : Catalog := views.map View.baseTable

private def target (q : Advanced.Query) : Bool :=
  match q.body with
  | .select {source := some (.table n _ _ (some ns)), ..} => ns == "information_schema" && (view? n).isSome
  | _ => false

def handles (q : Advanced.Query) : Bool :=
  target q || match q.body with
  | .select {items := [.expression (.exists child) _], ..} => target child
  | _ => false

private def field? (v : View) (alias qual : Option Name) (n : Name) (ns : Option Name) : Option Domain := do
  guard (qual.all (· == alias.getD v.name) &&
    ns.all (fun s => alias.isNone && qual.isSome && s == "information_schema"))
  return (← v.fields.find? (fun col => col.1 == n)).2

private def argument (v : View) (alias : Option Name) : Advanced.Expr → Bool
  | .column q n s => (field? v alias q n s).isSome
  | .literal _ | .parameter _ | .null | .contextValue .currentSchema => true
  | .cast (.parameter _) ⟨.text, []⟩ => true
  | .cast (.column q n s) ⟨.text, []⟩ => (field? v alias q n s).isSome
  | _ => false

private def predicate (v : View) (alias : Option Name) : Advanced.Expr → Bool
  | .binary .and l r | .binary .or l r => predicate v alias l && predicate v alias r
  | .binary op l r => [.eq,.ne,.lt,.le,.gt,.ge].contains op && argument v alias l && argument v alias r
  | .pattern l r _ => argument v alias l && argument v alias r
  | .isNull a _ => argument v alias a
  | _ => false

private def item (v : View) (alias : Option Name) : Advanced.SelectItem → Option (List (Option Domain))
  | .all q s => do
    guard (q.all (· == alias.getD v.name) && s.all (fun ns => alias.isNone && q.isSome && ns == "information_schema"))
    return v.fields.map (fun pair => some pair.2)
  | .expression (.column q n s) _ => do return [some (← field? v alias q n s)]
  | .expression (.cast (.column q n s) ⟨.text, []⟩) _ => do
    let _ ← field? v alias q n s
    return [none]
  | .expression (.literal _) _ => some [none]
  | _ => none

def direct (q : Advanced.Query) : Option (List (Option Domain)) := do
  let ⟨.select ⟨items, some (.table n alias [] (some ns)), filter, [], none, false, []⟩,
      [], false, orders, none, none, [], false⟩ := q | none
  guard (ns == "information_schema" && !items.isEmpty)
  let v ← view? n
  guard (filter.all (predicate v alias))
  guard (orders.all (fun o => match o.expr with | .column .. | .literal (.int _) => true | _ => false))
  return (← items.mapM (item v alias)).flatten

inductive Shape : Advanced.Query → List (Option Domain) → Prop where
  | read (complete : direct q = some hints) : Shape q hints
  | existsRead (complete : direct q = some hints) : Shape
      ⟨.select ⟨[.expression (.exists q) alias], none, none, [], none, false, []⟩,
       [], false, [], none, none, [], false⟩ [none]

def linked : List (Option Domain) → List OutputColumn → Bool
  | [], [] => true
  | hint :: hints, c :: cs => (hint.all (fun d => d.base == c.type.base && d.collation == c.collation && c.type.nullable)) &&
      linked hints cs
  | _, _ => false

structure Certificate (profile : Profile) (registry : Registry) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) where
  output : List OutputColumn
  domains : List (Option Domain)
  shape : Shape q domains
  coerced : SelectValid profile (baseCatalog registry) params q output
  wire : linked domains output = true

end SQLean.SystemViewContract
