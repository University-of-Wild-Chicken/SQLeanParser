import SQLean.RoutineContract.InitialFamilyRegistration
import SQLean.RoutineContract.PolymorphicFamily
import SQLean.RoutineContract.SQLPolymorphicProjection
import SQLean.RoutineContract.SQLPolymorphicContainers
import SQLean.RoutineContract.SQLPolymorphicOperators
import SQLean.RoutineContract.SQLPolymorphicFrames

/-! Keep conditional SQL body typing, registration and a particular caller
separate. A fresh-catalog certificate requires the symbolic body rule *and*
a complete partition of the independently generated broad domain. -/
namespace SQLean.RoutineContract.InitialFamily
open Lean

inductive Body (source : String) (stmt : Advanced.Statement) where
  | projection (c : SQLPolymorphicProjection.Certificate source stmt)
  | containers (c : SQLPolymorphicContainers.Certificate source stmt)
  | operators (c : SQLPolymorphicOperators.Certificate source stmt)
  | frames (c : SQLPolymorphicFrames.Certificate source stmt)

variable {source : String} {stmt : Advanced.Statement}

def Body.binding : Body source stmt → PolymorphicObligation.Certificate source stmt
  | .projection c => c.binding
  | .containers c => c.binding
  | .operators c => c.binding
  | .frames c => c.binding

def Body.field : Body source stmt → String × Json
  | .projection c => ("polymorphicProjection",c.report)
  | .containers c => ("polymorphicContainers",c.report)
  | .operators c => ("polymorphicOperators",c.report)
  | .frames c => ("polymorphicFrames",c.report)

def Body.conditions : Body source stmt → List String
  | .projection _ => SQLPolymorphicProjection.conditions
  | .containers _ => SQLPolymorphicContainers.conditions
  | .operators _ => SQLPolymorphicOperators.conditions
  | .frames c => c.conditions

def body? (source : String) (stmt : Advanced.Statement) : Option (Body source stmt) := do
  if let some c := SQLPolymorphicProjection.certify? source stmt then return .projection c
  if let some c := SQLPolymorphicContainers.certify? source stmt then return .containers c
  if let some c := SQLPolymorphicOperators.certify? source stmt then return .operators c
  return .frames (← SQLPolymorphicFrames.certify? source stmt)

structure Certificate (source : String) (stmt : Advanced.Statement) where
  body : Body source stmt
  installation : InitialFamilyRegistration.Certificate body.binding
  partition : PolymorphicFamily.Partition body.binding.routine

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let body ← body? source stmt
  let installation ← InitialFamilyRegistration.certify? body.binding
  let partition ← PolymorphicFamily.partition? body.binding.routine
  return ⟨body,installation,partition⟩

def Certificate.conditions (c : Certificate source stmt) : List String := [
  "After successful creation in a fresh PostgreSQL 16.15 database, select this exact public overload with stock catalogs, default settings and no hooks or intervening changes.",
  "The positive judgment applies only to broadDecisions.accepted in invocationAssurance.polymorphicFamily, with the indicated packed argument types and record descriptor. Refutations have separate SQLSTATEs. No particular caller is assumed."
  ] ++ c.body.conditions

def Certificate.fields? (c : Certificate source stmt) (pending : Json) :
    Option (List (String × Json)) := do
  let family ← PolymorphicFamily.report? c.body.binding.routine (some c.partition)
  let contract ← PolymorphicObligation.report? source stmt
  let caller := (pending.setObjVal! "staticContract" contract).setObjVal! "polymorphicFamily" family
  return [("stage","sql-body"), c.body.field,
    ("familyContext",c.partition.context c.installation.row.schema), ("invocationAssurance",caller)]

end SQLean.RoutineContract.InitialFamily
