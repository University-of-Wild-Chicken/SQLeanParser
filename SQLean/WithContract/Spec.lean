import SQLean.CatalogStatementContract.Spec

/-! PostgreSQL top-level WITH bindings whose bodies may modify data. All
substatements analyze against the same catalog snapshot and parameter
declarations. A writable CTE's table expression is precisely its RETURNING
descriptor; its physical target remains in the base-table namespace. -/
namespace SQLean.WithContract
open Advanced SelectContract

def profileName := "sqlean-pg16-with-v0.1"

def readable : WithBody → Bool
  | .query _ => true
  | .insert i => !i.returning.isEmpty
  | .update u => !u.returning.isEmpty
  | .delete d => !d.returning.isEmpty

private def referencesSource (name : Name) (source : Option From) : Bool :=
  source.any (fun s => (recursiveSourceReferences name false true s).count != 0)

private def referencesExpr (name : Name) (expr : Advanced.Expr) : Bool :=
  (recursiveExprReferences name false expr).count != 0

private def referencesItems (name : Name) (items : List Advanced.SelectItem) : Bool :=
  (recursiveItemReferences name false items).count != 0

private def referencesAssignments (name : Name) (assignments : List Advanced.Assignment) : Bool :=
  assignments.any (fun a => referencesExpr name a.value)

private def referencesConflict (name : Name) (conflict : OnConflict) : Bool :=
  conflict.inferencePredicate.any (referencesExpr name) || match conflict.action with
  | .nothing => false
  | .update assignments predicate => referencesAssignments name assignments || predicate.any (referencesExpr name)

/-- Read references include nested expression subqueries, derived tables and
local WITH shadowing. A DML target identifier itself always names a base table. -/
def reads (name : Name) : WithBody → Bool
  | .query q => (recursiveReferences name false true q).count != 0
  | .insert i =>
    (match i.source with
     | .query q => (recursiveReferences name false true q).count != 0
     | .defaultValues => false
     | .values rows => rows.any (·.any (referencesExpr name))
     | .valuesWithDefaults rows => rows.any (·.any (·.any (referencesExpr name)))) ||
    i.onConflict.any (referencesConflict name) || referencesItems name i.returning
  | .update u =>
    referencesAssignments name u.assignments || referencesSource name u.fromSource ||
      u.whereClause.any (referencesExpr name) || referencesItems name u.returning
  | .delete d =>
    referencesSource name d.usingSource || d.whereClause.any (referencesExpr name) || referencesItems name d.returning

private def unqualifiedTarget : WithBody → Option Name
  | .query _ => none
  | .insert i => if i.schema.isNone then some i.table else none
  | .update u => if u.schema.isNone then some u.table else none
  | .delete d => if d.schema.isNone then some d.table else none

/-- PostgreSQL's WITH RECURSIVE dependency analysis also visits unqualified
physical DML targets. This ordered fragment handles independent and backward
references and leaves reordering and recursive writes outside its scope. -/
def ordered (recursive : Bool) (head : WithBinding) (remaining : List WithBinding) : Bool :=
  !recursive || !(head.name :: remaining.map (·.name)).any fun name =>
    reads name head.body || unqualifiedTarget head.body == some name

def nextEnv (env : CTEEnv) (b : WithBinding) (output : List OutputColumn) : CTEEnv :=
  if readable b.body then ⟨b.name, renameOutput b.columns output,.ordinary⟩ :: env else env

def nextUnreadable (names : List Name) (b : WithBinding) : List Name :=
  if readable b.body then names else b.name :: names

def ready (unreadable : List Name) (body : WithBody) : Bool := !unreadable.any (reads · body)

def singleWith : WithBody → Bool
  | .query q => q.ctes.isEmpty
  | _ => true

inductive BodyValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv) :
    WithBody → List OutputColumn → List Parameter → Prop where
  | projectSet : SetReturningContract.Valid profile catalog params env q output uses → BodyValid profile catalog params env (.query q) output uses
  | query : QueryValid profile catalog params env q output uses → BodyValid profile catalog params env (.query q) output uses
  | insert : MutationContract.BodyValidIn profile catalog params env (.insert i) output uses →
      BodyValid profile catalog params env (.insert i) output uses
  | update : MutationContract.BodyValidIn profile catalog params env (.update u) output uses →
      BodyValid profile catalog params env (.update u) output uses
  | delete : MutationContract.BodyValidIn profile catalog params env (.delete d) output uses →
      BodyValid profile catalog params env (.delete d) output uses

inductive Bindings (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (recursive : Bool) :
    CTEEnv → List Name → List WithBinding → CTEEnv → List Name → List Parameter → Prop where
  | nil : Bindings profile catalog params recursive env unavailable [] env unavailable []
  | cons (deps : ordered recursive head tail = true) (source : ready unavailable head.body = true)
      (body : BodyValid profile catalog params env head.body output uses)
      (aliases : ColumnAliasesValid head.columns output)
      (rest : Bindings profile catalog params recursive (nextEnv env head output) (nextUnreadable unavailable head)
        tail visible unreadable tailUses) :
      Bindings profile catalog params recursive env unavailable (head :: tail) visible unreadable (uses ++ tailUses)

inductive Types (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    Option NominalContract.Snapshot → Prop where
  | concrete (supported : SupportedEnvironment catalog params) : Types catalog params snapshot
  | registered (declared : CatalogStatementContract.Declared s catalog params) : Types catalog params (some s)

inductive ValidIn (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (snapshot : Option NominalContract.Snapshot) :
    WithStatement → List OutputColumn → List Parameter → Prop where
  | statement (environment : WellFormedEnvironment catalog params) (types : Types catalog params snapshot)
      (collations : CollationEnvironment profile catalog)
      (someBinding : cmd.bindings.isEmpty = false) (names : (cmd.bindings.map (·.name)).Nodup)
      (named : cmd.bindings.all (fun b => !b.name.isEmpty) = true) (single : singleWith cmd.body = true)
      (bindings : Bindings profile catalog params cmd.recursive [] [] cmd.bindings visible unavailable prefixUses)
      (readyToRead : ready unavailable cmd.body = true)
      (body : BodyValid profile catalog params visible cmd.body output uses)
      (paramsInOrder : ParameterOrder (prefixUses ++ uses)) :
      ValidIn profile catalog params snapshot cmd output (prefixUses ++ uses)

abbrev Valid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :=
  ValidIn profile catalog params none

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (cmd : WithStatement)
    (snapshot : Option NominalContract.Snapshot := none) where
  output : List OutputColumn
  uses : List Parameter
  valid : ValidIn profile catalog params snapshot cmd output uses

end SQLean.WithContract
