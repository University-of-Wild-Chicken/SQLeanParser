import SQLean.CatalogSyntax

namespace SQLean.TableNamespace
open Advanced

abbrev ObjectName := Name × Name

/-- Complete relation and type name inventories for each listed namespace.
The ordered search path includes implicit pg_catalog and temporary schemas. -/
structure State where
  creationSchema : Name
  namespaces : List Name
  searchPath : List Name
  createSchemas : List Name
  relations : List ObjectName
  types : List ObjectName
  deriving Repr, BEq, Inhabited

def idOK (n : Name) := !n.isEmpty && !n.toList.contains '\u0000' && n.utf8ByteSize < 64

def wellFormed (s : State) := s.namespaces.Nodup && s.namespaces.all idOK &&
  s.searchPath.Nodup && s.searchPath.all s.namespaces.contains &&
  s.namespaces.contains s.creationSchema && s.createSchemas.Nodup && s.createSchemas.all s.namespaces.contains &&
  [s.relations,s.types].all (fun ns => ns.Nodup && ns.all (fun (sc,n) => s.namespaces.contains sc && idOK n))

def visible (s : State) (schema name : Name) :=
  s.searchPath.find? (fun ns => s.relations.contains (ns,name)) == some schema

def compatible (s : State) (tables : Catalog) := tables.all fun t => t.schema.any (fun ns =>
  s.relations.contains (ns,t.name) && t.exposeUnqualified == visible s ns t.name)

def withVisibility (s : State) (t : CatalogTable) : CatalogTable :=
  {t with exposeUnqualified := t.schema.any (fun ns => visible s ns t.name)}

end SQLean.TableNamespace
