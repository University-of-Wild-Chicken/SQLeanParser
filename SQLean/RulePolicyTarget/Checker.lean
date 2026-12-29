import SQLean.RulePolicyTarget.Spec
import SQLean.ClosedAlter.Checker
import SQLean.RuleContract.Prerequisites
import SQLean.RowPolicyContract.Prerequisites

namespace SQLean.RulePolicyTarget
open Advanced SelectContract
open Lean (Json toJson)

structure RuleMiss (source : String) (c : RuleContract.Definition) where
  lookup : ClosedAlter.Lookup source c.relation.name
  direct : ∀ p s, ¬ Nonempty (RuleContract.Certificate p lookup.tables (some s) c)
  projected : ∀ p ts s, Covers lookup.tables InitialCatalog.relationNames ts (RuleVisible s c) →
    ¬ Nonempty (RuleContract.Certificate p ts (some s) c)

structure PolicyMiss (source : String) (c : PolicyDDL) where
  lookup : ClosedAlter.Lookup source c.table
  direct : ∀ p roles policies composites,
    ¬ Nonempty (RowPolicyContract.Certificate p lookup.tables roles policies c composites)
  projected : ∀ p ts roles policies composites,
    Covers lookup.tables InitialCatalog.relationNames ts (PolicyVisible c) →
    ¬ Nonempty (RowPolicyContract.Certificate p ts roles policies c composites)

def rule? (source : String) (c : RuleContract.Definition) : Option (RuleMiss source c) := do
  guard c.relation.database.isNone
  let l ← ClosedAlter.lookup? source c.relation.schema c.relation.name
  return ⟨l,fun _ _ => noRule l.absent (coversSelf _ _ _),fun _ _ _ => noRule l.absent⟩

def policy? (source : String) (c : PolicyDDL) : Option (PolicyMiss source c) := do
  let l ← ClosedAlter.lookup? source c.schema c.table
  return ⟨l,fun _ _ _ _ => noPolicy l.absent (coversSelf _ _ _),fun _ _ _ _ _ => noPolicy l.absent⟩

def conditions := [
  "The supplied tables, named key indexes and PostgreSQL 16.15 stock relations cover all possible rule and policy targets in the requested schema or on the effective search path, including temporary relations, views and partitions.",
  "Resolution is stable without intervening DDL or hooks. Role lookup, schema access and other checks can change the first SQLSTATE."]

private def report (base : Json) (target : List Name) (code : String) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson "invalid"),("resolution",toJson "closed-tables"),
    ("obligations",Json.arr #[]),("missingRelation",toJson target),
    ("obstruction",toJson code),("conditions",toJson conditions)]
  fields.foldl (fun j pair => j.setObjVal! pair.1 pair.2) base

def RuleMiss.json {source c} (_ : RuleMiss source c) (inspected : RuleContract.Inspection source c) : Json :=
  report inspected.json (c.relation.schema.toList ++ [c.relation.name]) "rule.missing_relation"

def PolicyMiss.json {source c} (_ : PolicyMiss source c) (inspected : RowPolicyContract.Inspection source c) : Json :=
  report inspected.json (c.schema.toList ++ [c.table]) "policy.missing_relation"

end SQLean.RulePolicyTarget
