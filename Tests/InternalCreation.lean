import SQLean.InitialCatalog.InternalCreation

namespace SQLean.Tests.InternalCreation
open Advanced InitialCatalog.InternalCreation
open LanguageRoutineContract (InputDefault ProcRow)

private def registration? (sql : String) : Option (ProcRow × List InputDefault) := do
  let .ok (.routineDeclaration d) := Advanced.parse sql | none
  let proof ← check? d
  return (proof.row,proof.inputs)

private def excluded (sql : String) : Bool :=
  match Advanced.parse sql with
  | .ok (.routineDeclaration d) => (check? d).isNone
  | _ => false

#guard stock.length == 30
#guard (stock.map Builtin.name).eraseDups.length == 30
#guard (stock.map Builtin.symbol).eraseDups.length == 30

private def backup := "CREATE OR REPLACE FUNCTION pg_backup_stop(wait_for_archive boolean DEFAULT true, OUT lsn pg_lsn, OUT labelfile text, OUT spcmapfile text) RETURNS record STRICT VOLATILE LANGUAGE internal AS 'pg_backup_stop' PARALLEL RESTRICTED;"
#guard (registration? backup).any fun (row,ds) =>
  row.schema == "public" && row.name == "pg_backup_stop" && row.args == [16] &&
  row.parameterLayout == some ⟨[16,3220,25,25],["i","o","o","o"],0⟩ &&
  row.result == 2249 && !row.setResult && ds == [⟨1,16,"true"⟩]

private def slot := "CREATE FUNCTION public.copy_changes(name,pg_lsn,int,VARIADIC options text[] DEFAULT '{}',OUT lsn pg_lsn,OUT xid xid,OUT data text) RETURNS SETOF record LANGUAGE INTERNAL VOLATILE ROWS 1000 COST 1000 AS 'pg_logical_slot_get_changes';"
#guard (registration? slot).any fun (row,ds) =>
  row.name == "copy_changes" && row.source == "pg_logical_slot_get_changes" &&
  row.args == [19,3220,23,1009] && row.setResult && row.rows == 1000 &&
  row.parameterLayout == some ⟨[19,3220,23,1009,3220,28,25],["i","i","i","v","o","o","o"],25⟩ &&
  ds == [⟨4,1009,"{}"⟩]

private def normal := "CREATE FUNCTION public.gaussian(mean float8 DEFAULT 0.0, stddev double precision DEFAULT 1) RETURNS float8 LANGUAGE internal AS 'drandom_normal';"
#guard (registration? normal).any fun (row,ds) =>
  row.args == [701,701] && row.result == 701 && ds == [⟨1,701,"0.0"⟩,⟨2,701,"1"⟩]
#guard (registration? "CREATE FUNCTION public.sleep_copy(integer, int8 DEFAULT 6) RETURNS boolean LANGUAGE internal AS 'pg_terminate_backend'").any fun (row,ds) =>
  row.args == [23,20] && ds == [⟨2,20,"6"⟩]
#guard (registration? "CREATE FUNCTION copy_path(jsonb,jsonpath,jsonb DEFAULT '{}',boolean DEFAULT false) RETURNS boolean LANGUAGE internal AS 'jsonb_path_exists'").any fun (_,ds) =>
  ds == [⟨3,3802,"{}"⟩,⟨4,16,"false"⟩]
#guard (registration? "CREATE FUNCTION copy_form(text,text DEFAULT 'NFD') RETURNS text LANGUAGE internal AS 'unicode_normalize_func'").any fun (_,ds) =>
  ds == [⟨2,25,"NFD"⟩]
#guard (registration? "CREATE FUNCTION copy_promote(boolean, int DEFAULT 42) RETURNS boolean LANGUAGE internal AS 'pg_promote'").any fun (_,ds) =>
  ds == [⟨2,23,"42"⟩]
#guard (registration? "CREATE FUNCTION copy_json(anyelement,json,boolean) RETURNS SETOF anyelement LANGUAGE internal AS 'json_populate_recordset'").any fun (row,ds) =>
  row.args == [2283,114,16] && row.result == 2283 && row.setResult && ds.isEmpty

-- A known link alone is insufficient to certify the layout or the defaults.
#guard excluded (slot.replace "OUT data text" "OUT data bytea")
#guard excluded (slot.replace "SETOF record" "record")
#guard excluded (slot.replace "VARIADIC " "")
#guard excluded (slot.replace "'{}'" "'malformed'")
#guard excluded (normal.replace " DEFAULT 1" "")
#guard excluded (normal.replace "DEFAULT 1" "DEFAULT true")
#guard excluded (normal.replace "float8 DEFAULT" "int4 DEFAULT")
#guard excluded (normal.replace "drandom_normal" "random_normal")
#guard excluded (backup.replace "DEFAULT true" "DEFAULT 0")
#guard excluded (backup.replace "pg_backup_stop(" "pg_catalog.pg_backup_stop(")

end SQLean.Tests.InternalCreation
