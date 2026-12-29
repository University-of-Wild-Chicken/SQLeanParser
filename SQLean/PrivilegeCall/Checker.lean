import SQLean.PrivilegeCall.Spec
import SQLean.SelectContract.Checker
import SQLean.PLpgSQL.LocalValue
import SQLean.SchemaJson
import SQLean.RenderContract.Admissibility

namespace SQLean.PrivilegeCall
open Advanced SelectContract

def profileName := "sqlean-pg16-privilege-inquiry-v0.1"

def conditions := [
  "The visible inquiry overloads and casts are exactly the stock pg_catalog candidates of PostgreSQL 16.15, with no competing routine or type of that name.",
  "This is Parse and Describe under UTF8. The argument values, referenced objects, permissions and execution of the privilege inquiry are outside this judgment."]

private def better : List Input → List Target → List Target → Bool
  | [], [], [] => true
  | x :: xs, t :: ts, u :: us =>
    (decide (t = u) || (decide (x = .unknown) && textual t && !textual u)) && better xs ts us
  | _, _, _ => false

private theorem better_sound {xs ts us} (h : better xs ts us = true) : Dominates xs ts us := by
  induction xs generalizing ts us with
  | nil =>
    cases ts <;> cases us <;> simp [better] at h
    exact .nil
  | cons x xs ih =>
    cases ts with
    | nil => simp [better] at h
    | cons t ts =>
      cases us with
      | nil => simp [better] at h
      | cons u us =>
        simp [better] at h
        rcases h with ⟨rfl | ⟨⟨rfl, ht⟩, hu⟩, tail⟩
        · exact .equal (ih tail)
        · exact .string ht hu (ih tail)

def resolve? (n : String) (xs : List Input) :
    Option {p // Resolution n xs p} := do
  if known : family n ≠ [] then
    if noneFits : ∀ p ∈ family n, viable xs p.parameters = false then
      return ⟨none,.absent known noneFits⟩
    match h : (family n).find? (fun (p : Signature) => viable xs p.parameters && preferred xs p.parameters) with
    | none => none
    | some p =>
      have ok : viable xs p.parameters = true ∧ preferred xs p.parameters = true :=
        by simpa using List.find?_some h
      if wins : ∀ q ∈ family n, viable xs q.parameters = true →
          better xs p.parameters q.parameters = true then
        if uniq : ∀ q ∈ family n, q.parameters = p.parameters → q.procedure = p.procedure then
          return ⟨some p, .found ⟨List.mem_of_find?_eq_some h, ok.1, ok.2,
            fun q mem v => better_sound (wins q mem v),uniq⟩⟩
      none
  else none

/-- Parse analysis must accept the literal before PostgreSQL can resolve
the outer function. In particular, casting an oversized numeric to int
does not bypass numeric input. Keep compound expressions outside this rule. -/
private def literalArgument : Advanced.Expr → Bool
  | .null | .literal (.text _) | .literal (.bool _) => true
  | .literal (.int n) | .unary _ (.literal (.int n)) => n ≤ 9223372036854775808
  | .decimal s => LiteralInput.classify (.numeric []) s == .accepted
  | _ => false

private def literalOrCast : Advanced.Expr → Bool
  | .cast arg _ => literalArgument arg
  | e => literalArgument e

/-- No inference from the spelling of a string literal. An explicit
cast of a literal supplies a declared type instead. -/
def input? : Advanced.Expr → Option Input
  | .null | .literal (.text _) => some .unknown
  | .cast arg ⟨.named ns "oid",[]⟩ => do
    guard (ns.all (· == "pg_catalog"))
    match arg with
    | .null => return .objectId
    | .literal (.text s) =>
      guard (LiteralInput.classify (.catalogAtom .oid) s == .accepted)
      return .objectId
    | .literal (.int n) => guard (0 ≤ n && n ≤ 2147483647); return .objectId
    | _ => none
  | e => do
    let supported : Bool := match e with
      | .nullIf a b => literalOrCast a && literalOrCast b
      | _ => literalOrCast e
    guard supported
    let c ← (checkCompleteExpr 256 .basicV37 [] .empty e).toOption
    guard (c.uses.isEmpty && (c.derivation == .none || c.derivation == .implicit .databaseDefault))
    match (← c.type).base.unmodified with
    | .text | .name | .varchar _ | .char _ => return .string
    | .smallInt => return .small
    | .int32 | .int64 => return .integer
    | .catalogAtom .oid => return .objectId
    | .bool | .numeric _ | .doublePrecision | .real => return .other
    | _ => none

structure Call where
  name : String
  inputs : List Input
  outputName : String

private def inquiry? (q : Advanced.Query) : Option (String × List Advanced.Expr × String) := do
  let .select s := q.body | none
  let [.expression (.call path args) alias] := s.items | none
  let n ← builtinName path
  guard ((family n).any (·.parameters.length == args.length))
  guard (s.source.isNone && s.whereClause.isNone && s.groupBy.isEmpty && s.having.isNone &&
    !s.distinct && s.distinctOn.isEmpty && q.ctes.isEmpty && !q.recursive && q.orderBy.isEmpty &&
    q.locking.isEmpty && q.limit.isNone && q.offset.isNone && alias.all TableNamespace.idOK)
  let .ok _ := RenderContract.inspectQuery q | none
  return (n,args,alias.getD n)

def call? (q : Advanced.Query) : Option Call := do
  let (n,args,label) ← inquiry? q
  return ⟨n,← args.mapM input?,label⟩

/-- Avoid reporting the expanded checker's generic refusal as evidence
against an inquiry with an argument outside this profile. -/
def applies (schema : String) : Advanced.Statement → Bool
  | .query q => (inquiry? q).isSome && PLpgSQL.LocalValue.tablesOnly schema
  | _ => false

structure Certificate (stmt : Advanced.Statement) where
  tables : Catalog
  environment : EnvironmentEvidence .basicV37 tables []
  query : Advanced.Query
  source : stmt = .query query
  site : Call
  shape : call? query = some site
  signature : Option Signature
  proof : Resolution site.name site.inputs signature

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate stmt) := do
  match h : stmt with
  | .query q =>
    match site : call? q with
    | some c =>
      guard (PLpgSQL.LocalValue.tablesOnly schema)
      let tables ← (Advanced.decodeCatalogJson schema).toOption
      let .ok env := checkEnvironment .basicV37 tables [] | none
      let p ← resolve? c.name c.inputs
      return ⟨tables,env.down,q,h,c,site,p.val,p.property⟩
    | none => none
  | _ => none

end SQLean.PrivilegeCall
