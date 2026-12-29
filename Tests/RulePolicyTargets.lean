import SQLean.RulePolicyTarget.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.RulePolicyTargets
open RulePolicyTarget

private def empty := "{\"tables\":[]}"
private def supplied := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"
private def createRule (rel : String) :=
  s!"CREATE RULE log_write AS ON DELETE TO {rel} DO INSTEAD NOTHING"
private def policy (rel : String) := s!"CREATE POLICY visible ON {rel} USING (true)"

private def refuted (source sql : String) : Bool :=
  match Advanced.parse sql with
  | .ok (.rule c) => (rule? source c).isSome
  | .ok (.rowPolicy c) => (policy? source c).isSome
  | _ => false

#guard refuted empty (createRule "t")
#guard refuted empty (policy "t")
#guard refuted supplied (createRule "public.other")
#guard refuted supplied "ALTER POLICY visible ON other TO absent"
#guard refuted empty (policy "\"Mixed Case\"")
#guard !refuted supplied (createRule "t")
#guard !refuted supplied (policy "t")
#guard !refuted supplied (createRule "other.t")
#guard !refuted supplied (policy "other.t")
#guard !refuted empty (createRule "pg_description")
#guard !refuted empty (policy "pg_description")
#guard !refuted empty (createRule "postgres.public.t")
#guard !refuted empty (policy "pg_temp.t")
#guard !refuted empty (policy "information_schema.t")
#guard refuted "{\"tables\":[],\"rawModeVariables\":[]}" (createRule "t")
#guard !refuted "{\"tables\":[],\"ruleState\":{}}" (createRule "t")
#guard !refuted "{\"tables\":[],\"policyState\":[]}" (policy "t")

end SQLean.Tests.RulePolicyTargets
