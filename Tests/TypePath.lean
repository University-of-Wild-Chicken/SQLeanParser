import SQLean.ObjectOwnerContract.TypePath

namespace SQLean.Tests.TypePath
open ObjectOwnerContract ObjectOwnerContract.TypePath

private def obj (ns : String) (oid : Nat) : Object :=
  ⟨"pg_type",oid,some ns,"x","admin","d",[],none,none,none,false,false,none,false,true⟩

private def sample (os : List Object) : Inventory :=
  let path := ["app","pg_catalog","public"]
  let names : TableNamespace.State :=
    ⟨"app",path,path,path,[],[("app","x"),("public","x")]⟩
  let actor : Role := ⟨"admin",true,true,true,true,path,[]⟩
  ⟨names,⟨"db","admin","admin",[actor],path,path,os,some []⟩⟩

private def resolve? (os : List Object) (path : List String) : Option Nat := do
  let i := sample os
  let b ← bind? i path
  let hit := lookup (project i b.name) "pg_type" true path (fun _ => true)
  return (hit.map (·.oid)).getD 0

#guard resolve? [obj "app" 17511] ["x"] == some 17511
#guard resolve? [obj "public" 17512] ["x"] == none
#guard resolve? [obj "public" 17512] ["db","public","x"] == some 17512
#guard resolve? [obj "public" 17512] ["other","public","x"] == none
#guard resolve? [] ["missing"] == some 0
#guard resolve? [] ["unknown","missing"] == none
#guard resolve? [] ["x"] == none
#guard resolve? [obj "app" 17511, obj "app" 17512] ["x"] == none

example (proof : Bound i path) (left : Extends i a) (right : Extends i b) :
    lookup a "pg_type" true path (fun _ => true) = lookup b "pg_type" true path (fun _ => true) :=
  (proof.stable left).trans (proof.stable right).symm

end SQLean.Tests.TypePath
