import SQLean.SearchDefinitionContract.Bindings

/-! The PostgreSQL 16.15 text search catalog after initdb. A mapping edit
reads one configuration and resolves its dictionary arguments in order.
Comments use the independent pg_description projection at the same OIDs. -/
namespace SQLean.InitialCatalog.SearchStock
open Advanced TextSearchContract
open Lean (Json toJson)

def conditions := [
  "One independent command in PostgreSQL 16.15 postgres as the bootstrap superuser. The effective search path is pg_catalog, public, public is empty and the backend has no temporary objects.",
  "Use the stock UTF8 text search objects, OIDs, descriptions and mappings after initdb, with the default parser's token types. No concurrent changes, hooks or resource failures."]

/-- initdb installs the template, then one dictionary and one configuration
per language. The simple dictionary and configuration already exist. -/
def dictionaries : List (Name × Nat × String) :=
  ("simple",3765,"simple dictionary: just lower case and check for stopword") ::
  Objects.stockLanguages.zipIdx.map fun (n,i) =>
    (n ++ "_stem",13254 + 2*i,"snowball stemmer for " ++ n ++ " language")

def configurations : List (Name × Nat × String) :=
  ("simple",3748,"simple configuration") ::
  Objects.stockLanguages.zipIdx.map fun (n,i) =>
    (n,13255 + 2*i,"configuration for " ++ n ++ " language")

private def objects : LabelNamedKind → Option (String × List (Name × Nat × String))
  | .tsConfig => some ("pg_ts_config",configurations)
  | .tsDictionary => some ("pg_ts_dict",dictionaries)
  | .tsParser => some ("pg_ts_parser",[("default",3722,"default word parser")])
  | .tsTemplate => some ("pg_ts_template",[
      ("ispell",3733,"ispell dictionary"),
      ("simple",3727,"simple dictionary: just lower case and check for stopword"),
      ("snowball",13253,"snowball stemmer"),
      ("synonym",3730,"synonym dictionary: replace word by its synonym"),
      ("thesaurus",3742,"thesaurus dictionary: phrase by phrase substitution")])
  | _ => none

private def description? (kind : LabelNamedKind) (path : List Name) :
    Option (SecurityLabelContract.Address × String) := do
  let (catalog,names) ← objects kind
  let n ← match path with
    | [n] | ["pg_catalog",n] => some n
    | _ => none
  let (oid,old) ← names.lookup n
  return (⟨catalog,oid,0⟩,old)

structure Comment (cmd : CatalogObjectCommand) where
  kind : LabelNamedKind
  path : List Name
  value : Option String
  address : SecurityLabelContract.Address
  prior : String
  shape : cmd = .comment (.named kind path) value
  resolved : description? kind path = some (address,prior)
  text : value.all (fun s => !s.contains (Char.ofNat 0)) = true

def comment? (cmd : CatalogObjectCommand) : Option (Comment cmd) := do
  match hs : cmd with
  | .comment (.named kind path) v =>
    let ⟨(a,old),h⟩ ← (description? kind path).attach
    if ht : v.all (fun s => !s.contains (Char.ofNat 0)) then
      return ⟨kind,path,v,a,old,hs,h,ht⟩
    else none
  | _ => none

def Comment.after (c : Comment cmd) := c.value.filter (!·.isEmpty)

/-- A comment changes only the descriptor at sub-ID zero. NULL and the
empty string both remove it. The membership projection is preserved. -/
theorem Comment.store (c : Comment cmd) (s : CatalogObjectContract.State)
    (old : s.descriptions = Descriptions.rowsAt c.address (some c.prior)) :
    CatalogObjectContract.storeComment s c.address c.value =
      ⟨Descriptions.rowsAt c.address c.after,s.membership⟩ :=
  Descriptions.update_eq_storeComment s c.address (some c.prior) c.value old

def Comment.json (c : Comment cmd) := Json.mkObj [
  ("kind","description"),("catalog",toJson c.address.catalog),("oid",toJson c.address.oid),
  ("subId",toJson c.address.subId),("before",toJson c.prior),("after",toJson c.after),
  ("schema","pg_catalog"),("path",toJson c.path)]

abbrev Chains := List (Name × List TextSearchContract.Id)

private def tokens := SearchDefinitionContract.Bindings.tokens

private def stemmer (language : Name) (token : Nat) : Name :=
  if language == "simple" then "simple"
  else if [1,11,16].contains token && ["hindi","russian"].contains language then "english_stem"
  else if [1,2,10,11,16,17].contains token then language ++ "_stem"
  else "simple"

def config (n : Name) : Configuration :=
  {id := ("pg_catalog",n), owned := true, tokens
   mappings := tokens.zipIdx.filterMap fun (t,i) =>
     if [12,13,14,23].contains (i+1) then none
     else some (t,[("pg_catalog",stemmer n (i+1))])}

/-- Mapping operations require dictionary identities only. They do not
consult files or initialize a stemmer. Close over the single resolved
target and all stock dictionary identities. -/
def state (n : Name) : State :=
  {database := "postgres", namespaces := ["pg_catalog","public","information_schema"],
   searchPath := ["pg_catalog","public"],
   dictionaries := dictionaries.map fun (d,_,_) => ⟨("pg_catalog",d),true,.other,[]⟩
   configurations := [config n], stopLists := [], synonymFiles := []}

private def after (n : Name) (ms : Chains) : State :=
  let c := config n
  let s := state n
  {s with configurations := s.configurations.map fun x =>
    if x.id == c.id then {c with mappings := ms} else x}

private def exactRef (r : ConstraintRef) :=
  r.database.isNone && r.schema.all (["pg_catalog","public","information_schema"].contains ·) &&
  BaseTypeContract.exact r.name

private def supported : MappingEdit → Bool
  | .assign _ ts ds => !ts.isEmpty && ts.all BaseTypeContract.exact && !ds.isEmpty &&
    ds.length ≤ 32767 && ds.all exactRef
  | .replace ts a b => ts.all BaseTypeContract.exact && exactRef a && exactRef b
  | .drop _ ts => !ts.isEmpty && ts.all BaseTypeContract.exact

private def issue : Error → Option String
  | .missing => some "42704"
  | .token => some "22023"
  | .mapped => some "23505"
  | _ => none

inductive Decision (n : Name) (edit : MappingEdit) where
  | applied (ms : Chains)
      (result : changeMapping (state n) (config n) edit = .ok ms)
      (output : legal (after n ms) = true)
  | refused (e : Error) (code : String)
      (result : changeMapping (state n) (config n) edit = .error e)
      (reason : issue e = some code)

structure Site (r : ConstraintRef) (edit : MappingEdit) where
  exact : exactRef r && supported edit
  visible : Objects.stockConfiguration r.name = true
  input : legal (state r.name) = true
  resolved : resolve (state r.name) ((state r.name).configurations.map Configuration.id) r =
      .ok (config r.name).id

/-- The same operative rule as for a caller-supplied textSearchState. -/
theorem Site.transition (c : Site r edit)
    (result : changeMapping (state r.name) (config r.name) edit = .ok ms) :
    Step (state r.name) (.configuration r edit) (after r.name ms) :=
  .configuration c.resolved (List.mem_cons_self ..) rfl result

theorem refused {r : ConstraintRef}
    (result : changeMapping (state r.name) (config r.name) edit = .error e) :
    ¬ Step (state r.name) (.configuration r edit) out := by
  intro step
  cases step with
  | configuration _ member _ applied =>
    simp only [state,List.mem_singleton] at member
    subst_vars
    rw [result] at applied
    contradiction

structure Mapping (cmd : TextSearchEdit) where
  target : ConstraintRef
  edit : MappingEdit
  shape : cmd = .configuration target edit
  site : Site target edit
  decision : Decision target.name edit

private def decide? (n : Name) (edit : MappingEdit) : Option (Decision n edit) := do
  match h : changeMapping (state n) (config n) edit with
  | .error e =>
    let ⟨code,reason⟩ ← (issue e).attach
    return .refused e code h reason
  | .ok ms =>
    if ho : legal (after n ms) then return .applied ms h ho
    else none

def mapping? (cmd : TextSearchEdit) : Option (Mapping cmd) := do
  match h : cmd with
  | .configuration r edit =>
    if he : exactRef r && supported edit then
      if hv : Objects.stockConfiguration r.name then
        if hi : legal (state r.name) then
          match hr : resolve (state r.name) ((state r.name).configurations.map Configuration.id) r with
          | .ok id =>
            if hid : id = (config r.name).id then
              return ⟨r,edit,h,⟨he,hv,hi,hid ▸ hr⟩,← decide? r.name edit⟩
          | _ => none
    none
  | _ => none

def Mapping.issue (c : Mapping cmd) : Option String :=
  match c.decision with
  | .refused _ code .. => some code
  | .applied .. => none

private def ordered (ms : Chains) : List (Name × List Name) :=
  tokens.filterMap fun token => (ms.lookup token).map fun ds => (token,ds.map Prod.snd)

def Mapping.before (c : Mapping cmd) := ordered (config c.target.name).mappings

def Mapping.after (c : Mapping cmd) :=
  match c.decision with
  | .refused .. => c.before
  | .applied ms .. => ordered ms

def Mapping.json (c : Mapping cmd) := Json.mkObj [
  ("kind","configuration"),("schema","pg_catalog"),("name",toJson c.target.name),
  ("parser","default"),("dictionarySchema","pg_catalog"),("before",toJson c.before),
  ("after",toJson c.after),("sqlstate",toJson c.issue)]

end SQLean.InitialCatalog.SearchStock
