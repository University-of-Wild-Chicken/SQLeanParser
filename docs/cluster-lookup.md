# Standalone database, tablespace and library lookup

The [standalone checker](../SQLean/InitialCatalog/StandaloneUtility.lean)
can apply the existing [administration rules](../SQLean/InitialCatalog/Administration.lean)
to an explicit empty table list. Each result includes the additional
cluster assumptions. It preserves the original `staticContract` and
returns a `clusterLookup` with either an effect or a SQLSTATE. The
certificate ties the result to the administration judgment on the
same typed command.

The assumed cluster has the three bootstrap databases, two standard
tablespaces, the bootstrap roles and C-locale UTF8 templates.
Commands run independently as the bootstrap superuser. User-supplied
inventories remain separate. An existing name, permission change,
different library installation or different filesystem can change
the result.

* Database creation checks the options and template and describes
  the new database, including locale, encoding, owner and tablespace.
  A guarded drop of an absent database is a no-op. An owner can be
  missing before the lookup of the database itself.
* Tablespace creation depends on path validity, reserved names and
  in-place tablespace policy. The assumptions name the filesystem
  facts used by the rule. A missing tablespace can fail lookup before
  the checker reaches its options.
* LOAD uses the pinned package and library search assumptions in a fresh
  backend. The successful effect identifies the module. Side effects
  of its hooks are outside this contract.

The [native test](../scripts/check_cluster_lookup_cli.py) checks the
initial inventory on a private PostgreSQL 16.15 cluster. Each spelling
runs in a new backend. Creation is followed by a `pg_database` comparison
and cleanup. The [replay](corpus/typed-coverage-v0.37/2026-12-27-catalog-and-privileges/cluster-lookup.json)
covers 21 database commands, 15 tablespace commands and six library loads
upstream. Eleven succeed and 31 fail. Seven of the 34 generated
commands succeed.
