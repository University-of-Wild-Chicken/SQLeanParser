import SQLean.CatalogObjectContract.Conversion

namespace SQLean.Tests.AddressLookup
open CatalogObjectContract CatalogObjectContract.Lookup

#guard covered true (.routine .function ["f"] none none)
#guard covered true (.routine .procedure ["p"] (some []) none)
#guard !covered true (.attached .trigger ["t"] "tr")
#guard covered false (.attached .trigger ["t"] "tr")
#guard !covered false (.largeObject "123")

example (s : State) (ds : List Description) (ms : List Membership)
    (casts transforms : List TypePair) (flag : Bool) (only : Bool) :
    slice only {s with descriptions := ds, membership := ms, casts, transforms, loCompatPrivileges := flag} =
      slice only s := rfl

example (s : State) (rels : List RenameContract.Relation) (members : List RenameContract.Member)
    (sigs : List RenameContract.RoutineSignature) :
    slice true {s with inventory := ⟨s.inventory.owners,rels,members,sigs⟩} =
      slice true s := rfl

example (c : Checked source cmd) (ok : c.result = .comment addr value) :
    ∃ cert : Certificate (some c.facts) cmd,
      cert.address = addr ∧ cert.after = storeComment c.facts addr value :=
  c.certificate rfl ok c.consistent

example (c : Checked source cmd) (bad : c.result = .refused code)
    (ms : List Membership) (ds : List Description) :
    ¬ Nonempty (Certificate (some {c.facts with descriptions := ds, membership := ms}) cmd) :=
  c.excludes rfl bad

example (c : Refused source cmd) (s : SchemaMoveContract.State) :
    ¬ Nonempty (SchemaMoveContract.Certificate (some {s with catalog := c.catalog}) cmd) :=
  c.excludes rfl

private def sample : State :=
  let path := ["pg_catalog","public"]
  let actor : ObjectOwnerContract.Role := ⟨"admin",true,true,true,true,path,[]⟩
  let keys := [("pg_class","t"),("pg_type","x"),("pg_largeobject","99")]
  let owner : ObjectOwnerContract.State := ⟨"db","admin","admin",[actor],path,path,[],some keys⟩
  ⟨⟨owner,[],[],[]⟩,keys,[],[],false,[],[],none,none⟩

#guard legal sample
#guard determined true sample (.attached .trigger ["t"] "tr")
#guard determined true sample (.constraint true ["x"] "c")
#guard determined true sample (.largeObject "99")
#guard !determined true sample (.largeObject "100")

example (f s : State) (owners : s.inventory.owners = f.inventory.owners)
    (names : s.closedNames = f.closedNames) (known : fixedByOwners f t = true)
    (failed : resolve f t = .error (.sql code)) :
    ¬ Nonempty (Certificate (some s) (.comment t v)) := by
  apply noCertificate (e := .sql code)
  simp [evaluate,resolve_fixed owners names known,failed]

example (j : Conversion.Judgment s t v (.refused code)) : ¬ Nonempty (Conversion.Write s t v) :=
  j.excludes

example (j : Conversion.Judgment s t v (.comment a text)) (db : State) (wf : legal db = true) :
    legal {db with descriptions := (storeComment db a text).descriptions} = true :=
  (j.stores db wf).2

example (w : Conversion.Write s t v) (w' : Conversion.Write s t v) : w.address = w'.address := by
  have found := Conversion.identified_iff.mp w.identified
  rw [Conversion.identified_iff.mp w'.identified] at found
  have same := Except.ok.inj found
  have oid := w'.exactOid
  rw [same,w.exactOid] at oid
  simp [Conversion.Write.address,same,Option.some.inj oid]

end SQLean.Tests.AddressLookup
