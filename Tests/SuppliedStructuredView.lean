import SQLean.SuppliedStructuredView

namespace SQLean.Tests.SuppliedStructuredView
open Lean (Json toJson)

private def tables := r#"[{"name":"int8_tbl","columns":[
  {"name":"q1","type":"bigint","nullable":true},{"name":"q2","type":"bigint","nullable":true}]},
  {"name":"int8_copy","columns":[
  {"name":"q1","type":"bigint","nullable":true},{"name":"q2","type":"bigint","nullable":true}]}]"#

-- A projection of the PostgreSQL 16.15 composite-cast fixture. The two
-- heaps have identical columns but distinct pg_type entries. No IDs are
-- reserved for the new view, and its descriptor requires no such IDs.
private def row (name : String) (oid arrayOid : Nat) : BaseTypeContract.TypeRow :=
  {oid, schema := "public", name, owner := "sqlean_test", kind := "c", category := "C",
   alignment := "d", storage := "x", input := 2290, output := 2291, receive := 2402,
   send := 2403, arrayOid}

private def objects := [row "int8_tbl" 16386 16385, row "int8_copy" 16389 16388,
  row "nestedcomposite" 16400 16399, row "copywrap" 16406 16405]
private def types := objects.flatMap fun t => [t,BaseTypeContract.companion t t.arrayOid ("_" ++ t.name)]
private def path := ["pg_catalog","public"]

private def catalog : BaseTypeContract.State :=
  {database := "postgres", actor := "sqlean_test", superuser := true, owned := ["sqlean_test"],
   namespaces := [⟨"pg_catalog",11,true,true⟩,⟨"public",2200,true,false⟩],
   creationSchema := some "public", searchPath := path,
   closedTypes := ["tt15v","_tt15v"] ++ objects.map (·.name), closedRoutines := [],
   descendants := types.map (·.oid), freshOids := [], types, routines := [], pinnedRoutines := [], pinnedTypes := []}

private def state : StructuredTypeContract.State :=
  {catalog, collations :=
    {database := "postgres", encoding := "UTF8", superuser := true,
     ownedRoles := ["sqlean_test"], schemas := path, usable := path, searchPath := path, collations := []},
   createSchemas := ["public"], closedCollations := [], typeUsage := types.map (·.oid),
   classes := [], closedOpclassTypes := [], binaryCoercions := [], executable := [], immutable := [],
   ranges := [], constructors := [], casts := [],
   composites := [⟨16398,16400,[⟨"x",16386,-1,0⟩]⟩,⟨16404,16406,[⟨"x",16389,-1,0⟩]⟩],
   closedRelations := "tt15v" :: objects.map (·.name),
   existingRelations := objects.map (fun t => (t.schema,t.name)), freshObjects := []}

private def input (s : StructuredTypeContract.State) :=
  "{\"tables\":" ++ tables ++ ",\"structuredTypeState\":" ++ (toJson s).compress ++ "}"

private def inspect := SQLean.SuppliedStructuredView.parsePostgreSQL?
private def live := input state
private def original := "create view tt15v as select row(i)::nestedcomposite from int8_tbl i;"

#guard (inspect live original).any fun c =>
  c.proof.issue.isNone && c.proof.after == [⟨"public","tt15v"⟩] &&
  (c.proof.child.fields matches [.composite "public" "nestedcomposite" "row" false]) &&
  (c.proof.columns matches [.composite "public" "nestedcomposite" "row" true])

#guard (inspect live ("CREATE VIEW public.tt15v(first_col) AS SELECT " ++
  "ROW(i.*::public.int8_tbl)::public.nestedcomposite, ROW(i)::nestedcomposite AS second_col " ++
  "FROM public.int8_tbl AS i")).any fun c =>
    c.proof.columns matches [.composite "public" "nestedcomposite" "first_col" true,
      .composite "public" "nestedcomposite" "second_col" true]

#guard (inspect live "CREATE VIEW tt15v AS SELECT ROW(i)::copywrap FROM int8_copy i").any fun c =>
  c.proof.columns matches [.composite "public" "copywrap" "row" true]

#guard (inspect live ("CREATE VIEW tt15v AS SELECT ROW(i)::nestedcomposite, " ++
  "ROW(i)::nestedcomposite FROM int8_tbl i")).any fun c =>
    c.proof.issue.any (·.code == "postgresql.42701") && c.proof.after.isEmpty && c.proof.columns.isEmpty
#guard (inspect live (original.replace "tt15v" "tt15v(a,b)")).any fun c =>
  c.proof.issue.any (·.code == "postgresql.42601") && c.proof.after.isEmpty && c.proof.columns.isEmpty

-- Neither identical row layouts nor an earlier CREATE TYPE statement
-- outside the input can stand in for the necessary type evidence.
#guard (inspect live (original.replace "int8_tbl" "int8_copy")).isNone
#guard (inspect live (original.replace "row(i)" "row(i,i)")).isNone
#guard (inspect live (original.replace "tt15v" "elsewhere.tt15v")).isNone
#guard (inspect ("{\"tables\":" ++ tables ++ "}") original).isNone
#guard (inspect ("{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#) original).isNone
#guard (inspect (live.replace "\"q1\"" r#""q1","unexpected":true"#) original).isNone

private def held (s : StructuredTypeContract.State) := (inspect (input s) original).isNone
#guard held {state with composites := []}
#guard held {state with typeUsage := state.typeUsage.erase 16400}
#guard held {state with closedRelations := state.closedRelations.erase "tt15v"}
#guard held {state with existingRelations := ("public","tt15v") :: state.existingRelations}
#guard held {state with catalog := {catalog with closedTypes := catalog.closedTypes.erase "_tt15v"}}
#guard held {state with catalog := {catalog with creationSchema := none}}
#guard held {state with catalog := {catalog with superuser := false}, createSchemas := []}

end SQLean.Tests.SuppliedStructuredView
