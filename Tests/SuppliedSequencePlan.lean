import SQLean.SuppliedSequencePlan
import SQLean.AdvancedParser

namespace SQLean.Tests.TemporarySequence
open SelectContract

private def seq : SequenceContract.Row :=
  {id := ⟨"pg_temp_7","ids"⟩, owner := "tester", params := {}, ownedBy := none,
   identity := false, persistence := .temporary}

private def inv : SequenceContract.Inventory :=
  {actor := "tester", closedNames := ["ids"], createSchemas := ["public"],
   usageSchemas := ["public","pg_temp_7"], defaultAclSchemas := [], tables := [],
   entries := [seq], tempNamespace := some "pg_temp_7", tempPrivilege := true}

private def schema (s : SequenceContract.Inventory) :=
  r#"{"tables":[{"name":"items","columns":[{"name":"a","type":"int","nullable":true},{"name":"b","type":"int","nullable":true},{"name":"k","type":"int","nullable":true}]}],"routineRegistry":{"searchPath":["public"],"definitions":[]},"sequenceState":"# ++
    (SequenceContract.inventoryJson s).compress ++ "}"

private def input := schema inv
private def target := "SELECT a,b,nextval('ids') FROM items ORDER BY k LIMIT 10"
private def predicate := "SELECT * FROM (SELECT DISTINCT a FROM items) s WHERE a < 10 + nextval('ids') ORDER BY 1"

private def descriptor (src sql : String) : Option (List (String × ScalarType)) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← SuppliedSequencePlan.check? src q
  guard (c.binding.row.id == seq.id && c.binding.signature.proc.oid == 1574 &&
    c.output.all fun col => col.collation.isNone && col.type.nullable)
  return c.output.map fun col => (col.name,col.type.base)

private def explains (src sql : String) : Bool := Id.run do
  let some (.explain opts q) := (Advanced.parse sql).toOption | return false
  return (SuppliedSequencePlan.plan? src opts q).isSome

#guard descriptor input target == some [("a",.int32),("b",.int32),("nextval",.int64)]
#guard descriptor input (target.replace "BY k" "BY b") == descriptor input target
#guard descriptor input predicate == some [("a",.int32)]
#guard explains input ("EXPLAIN (VERBOSE, COSTS OFF) " ++ target)
#guard !(explains input ("EXPLAIN ANALYZE " ++ target))
#guard explains input ("EXPLAIN (BUFFERS) " ++ target)
#guard !(explains input ("EXPLAIN (TIMING) " ++ target))

-- An exhausted legal counter still binds during analysis.
#guard (descriptor (schema {inv with entries := [{seq with params :=
  {last := SequenceContract.upper .bigint,called := true}}]}) target).isSome
#guard (descriptor (schema {inv with entries := [{seq with params := {increment := 0}}]}) target).isNone
#guard (descriptor (schema {inv with entries := [{seq with persistence := .permanent}]}) target).isNone
#guard (descriptor (schema {inv with entries := [{seq with identity := true}]}) target).isNone
#guard (descriptor (schema {inv with entries := [{seq with owner := "other"}]}) target).isNone
#guard (descriptor (schema {inv with entries := [seq,seq]}) target).isNone
#guard (descriptor (schema {inv with tempNamespace := some "pg_temp_8"}) target).isNone
#guard (descriptor (schema {inv with usageSchemas := ["public"]}) target).isNone
#guard (descriptor (schema {inv with usageSchemas := ["pg_temp_7"]}) target).isNone
#guard (descriptor (schema {inv with closedNames := []}) target).isNone
#guard (SuppliedSequencePlan.inventory? (input.replace "pg_temp_7" "pg_temp")).isNone
#guard (SuppliedSequencePlan.inventory? (input.replace "pg_temp_7" "pg_temp_0")).isNone
#guard (SuppliedSequencePlan.inventory? (input.replace "pg_temp_7" "pg_temp_07")).isNone
#guard (SuppliedSequencePlan.inventory? (input.replace "pg_temp_7" "pg_temp_262143")).isSome
#guard (SuppliedSequencePlan.inventory? (input.replace "pg_temp_7" "pg_temp_262144")).isNone
#guard (SuppliedSequencePlan.inventory? (input.replace "pg_temp_7" "pg_temp_2147483648")).isNone
#guard (descriptor (input.replace "ids" "items") (target.replace "ids" "items")).isNone
#guard (descriptor (input.replace "public" "other") target).isNone
#guard (descriptor (input.replace r#""definitions":[]"#
  r#""definitions":["CREATE FUNCTION public.nextval(text) RETURNS bigint LANGUAGE sql AS 'SELECT 1::bigint'"]"#) target).isNone
#guard (descriptor input (target.replace "ids" "missing")).isNone
#guard (descriptor input (target.replace "ids" "7")).isNone
#guard (descriptor input (target.replace "ids" "public.ids")).isNone
#guard (descriptor input (target.replace "ids" "IDS")).isNone
#guard (descriptor input (target.replace "nextval" "currval")).isNone
#guard (descriptor input (target.replace "BY k" "BY missing")).isNone
#guard (descriptor input (predicate.replace "DISTINCT " "")).isNone
#guard (descriptor input (predicate.replace "WHERE a" "WHERE b")).isNone

end SQLean.Tests.TemporarySequence
