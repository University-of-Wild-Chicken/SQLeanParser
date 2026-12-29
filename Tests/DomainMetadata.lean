import SQLean.InitialCatalog.DomainMetadata
import SQLean.AdvancedParser

namespace SQLean.Tests.DomainMetadata
open InitialCatalog.DomainMetadata

private inductive Outcome where
  | columns (fields : List (String × Nat × Bool × Option String))
  | error (state : String)
  deriving BEq

private def run (sql : String) (reason := "system_catalog_snapshot") : Option Outcome := do
  let .ok (.query q) := Advanced.parse sql | none
  let c ← check? reason q
  match c.result with
  | .error code => return .error code
  | .ok cols => return .columns (cols.val.map fun (col,oid) =>
      (col.name,oid,col.type.nullable,col.collation.map CollationId.label))

private def selection :=
  "SELECT t.typdefault,a.typname,(SELECT array_agg(pg_get_constraintdef(oid)) FROM pg_constraint " ++
  "WHERE contypid=t.oid) FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid " ++
  "WHERE t.typnamespace='public'::regnamespace AND t.typname="
private def descriptor := some (Outcome.columns [
  ("typdefault",25,true,some "C"),("typname",19,false,some "C"),("array_agg",1009,true,some "default")])

#guard run (selection ++ "'weight' AND t.typtype='d'") == descriptor
-- The two operands must bind before lookup of the operator.
#guard run (selection ++ "%s") == some (.error "42703")
#guard run (selection ++ "%oid") == some (.error "42702")
#guard run (selection ++ "%t.oid") == some (.error "42883")
#guard (run (selection ++ "$1")).isNone
#guard (run (selection ++ "'weight'") "function_signature").isNone

private def lookup (x : String) (parent : String := "base") (filter := "src.contypid=base.oid") :=
  run ("SELECT (SELECT pg_catalog.array_agg(pg_catalog.pg_get_constraintdef(" ++ x ++
    ")) AS definitions FROM pg_catalog.pg_constraint src WHERE " ++ filter ++
    ") FROM pg_catalog.pg_type " ++ parent)
private def definitions := some (Outcome.columns [("definitions",1009,true,some "default")])

#guard lookup "src.oid,true" == definitions
#guard lookup "oid" == definitions
#guard lookup "src.oid" "src" "src.contypid=src.oid" == definitions
#guard lookup "src.oid" "base" "src.contypid=typrelid" == definitions
#guard lookup "src.oid" "src" "src.contypid=src.typrelid" == some (.error "42703")
#guard lookup "src.oid" "base" "src.contypid=missing.oid" == some (.error "42P01")
#guard lookup "pg_constraint.oid" == some (.error "42P01")
#guard (lookup "base.oid").isNone
#guard (lookup "src.tableoid").isNone
#guard (lookup "src.conname").isNone

private def collation :=
  "SELECT pg_collation_for((SELECT array_agg(pg_get_constraintdef(c.oid)) FROM pg_constraint c WHERE false))"
#guard run collation == some (.columns [("pg_collation_for",25,true,some "default")])
#guard run (collation ++ "='unknown'") == some (.columns [("?column?",16,true,none)])
#guard (run (collation ++ "=42")).isNone

end SQLean.Tests.DomainMetadata
