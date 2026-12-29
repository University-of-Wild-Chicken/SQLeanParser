import SQLean.PLpgSQL.PartitionBlock
import SQLean.PLpgSQL.PartitionTree
import SQLean.PLpgSQL.StoredIndexDrop
import SQLean.PLpgSQL.TemporaryInsert
import SQLean.PLpgSQL.TemporaryRandom

namespace SQLean.Tests.PLCatalogCommands
open PLpgSQL

private def block (commands : List String) := (commands.mapM DynamicStatement.parse?).bind PartitionBlock.project?

#guard block ["CREATE TABLE part PARTITION OF parent FOR VALUES IN (1)"] ==
  some ⟨"parent","part",1,none⟩
#guard block ["CREATE TABLE part (a int)", "ALTER TABLE parent ATTACH PARTITION part FOR VALUES IN (1)"] ==
  some ⟨"parent","part",1,some "a"⟩
#guard (block ["CREATE TABLE part (a int)", "ALTER TABLE parent ATTACH PARTITION other FOR VALUES IN (1)"]).isNone
#guard (block ["CREATE TABLE part PARTITION OF parent FOR VALUES IN (1,2)"]).isNone
#guard (block ["CREATE TABLE part PARTITION OF parent FOR VALUES IN (2147483648)"]).isNone
#guard (block ["CREATE TABLE part PARTITION OF parent FOR VALUES IN (1); SELECT 1"]).isNone
#guard PartitionBlock.Stop.duplicate.code == "42P07" && PartitionBlock.Stop.attach.ordinal == 2
#guard PartitionBlock.Stop.createPartition.code == "55006" && PartitionBlock.Stop.createPartition.ordinal == 1

private def drop? (cmd : String) : Bool := Id.run do
  let .ok (.routine r) := Advanced.parse ("CREATE FUNCTION f() RETURNS bool LANGUAGE plpgsql AS " ++
    "$$BEGIN EXECUTE '" ++ cmd ++ "'; RETURN true; END$$") | return false
  return (StoredIndexDrop.certify r).isSome

#guard drop? "DROP INDEX IF EXISTS ix"
#guard drop? "DROP INDEX ix;"
#guard !drop? "DROP INDEX ix CASCADE"
#guard !drop? "DROP INDEX ix, iy"
#guard !drop? "DROP TABLE IF EXISTS ix"
#guard !drop? "DROP INDEX CONCURRENTLY ix"
#guard !drop? "DROP INDEX ix; DROP INDEX iy"

section
open PartitionTree

private def root : Node := ⟨⟨1,"root",0,"p",0⟩,0⟩
private def branch : Node := ⟨⟨2,"branch",0,"p",0⟩,1⟩
private def leaf : Node := ⟨⟨3,"leaf",13,"r",23⟩,2⟩
private def standalone : Node := ⟨⟨4,"plain",14,"r",0⟩,0⟩
private def nodes := [root,standalone,branch,leaf]
private def state : State := ⟨nodes,none,true,["pg_catalog","public"],true⟩

#guard valid state
#guard !valid {state with nodes := nodes.reverse}
#guard !valid {state with nodes := root::nodes}
#guard !valid {state with nodes := [root,⟨⟨5,"idx",15,"i",0⟩,1⟩]}
#guard !valid {state with complete := false}
#guard tree nodes root == [root.row,branch.row,leaf.row]
#guard tree nodes branch == [branch.row,leaf.row]
#guard tree nodes leaf == [leaf.row]
#guard tree nodes standalone == []
#guard compareRows nodes [root.row,leaf.row] == [⟨"leaf","r",unchanged⟩,⟨"root","p",unchanged⟩]
#guard compareOne nodes {leaf.row with oid := 99,relfilenode := 20} == some ⟨"leaf","r",changed⟩
#guard compareOne nodes {leaf.row with relname := "old"} == none
#guard (evaluate state .capture [some "plain",some "absent"] matches some (.missing "absent"))
#guard (evaluate state .capture [some "plain",some "root"] matches some (.occupied "plain"))
#guard (evaluate state .compare [some "plain"]).isNone
end

section
open TemporaryPlan
private def s : TemporaryPlan.Sum := ⟨"t1","f1","total",[11,12,13]⟩
private def p : Series := ⟨"tmp","vv","f1","x",3⟩
private def empty : State := ⟨true,true,true,[]⟩
private def table : Relation := ⟨"tmp","r",none⟩
private def view : Relation := ⟨"vv","v",some "tmp"⟩
private def pair : State := {empty with relations := [table,view]}

#guard closed pair && !closed {pair with relations := [view]}
#guard retained "tmp" pair.relations == []
#guard (evaluate (.sum s) ⟨empty,none⟩ matches .sum 36)
#guard (evaluate (.sum s) ⟨empty,some 2147483611⟩ matches .sum 2147483647)
#guard (evaluate (.sum s) ⟨empty,some 2147483612⟩ matches .failure "22003" _)
#guard (evaluate (.sum s) ⟨{empty with relations := [⟨"t1","r",none⟩]},some 2147483612⟩
  matches .failure "42P07" _)
#guard (evaluate (.series p) ⟨pair,none⟩ matches .series "vv" "f1" [1,2,3] _)
#guard (evaluate (.series p) ⟨{empty with relations := [⟨"vv","r",none⟩]},none⟩
  matches .failure "42P07" _)
#guard (evaluate (.series p) ⟨{empty with relations := [⟨"tmp","v",none⟩]},none⟩
  matches .failure "42809" _)
end

#guard TemporaryRandom.covers 2 "1:0.1|2:0.2"
#guard TemporaryRandom.covers 2 "2:0|1:3.1e-06"
#guard !TemporaryRandom.covers 2 "1:0.1|1:0.2"
#guard !TemporaryRandom.covers 2 "1:0.1"
#guard !TemporaryRandom.covers 1 "1:0.1'"
private def candidate : TemporaryInsert.Candidate :=
  ⟨23,"public","plpgsql","f",[701],701,["n"],true,"begin return 1/n; end"⟩
#guard TemporaryInsert.divides candidate
#guard !TemporaryInsert.divides {candidate with source := "begin return n/1; end"}
#guard !TemporaryInsert.divides {candidate with source := "begin return 1/n; return 2; end"}
#guard !TemporaryInsert.divides {candidate with input := [23]}

end SQLean.Tests.PLCatalogCommands
