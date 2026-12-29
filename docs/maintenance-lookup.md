# Extended statistics, tablespace moves and collation refreshes

The [standalone lookup](../SQLean/InitialCatalog/MaintenanceLookup.lean)
assumes the reported bootstrap namespaces, privileges and stock inventories
when a caller supplies an empty table list. Each statement starts independently.

* ALTER STATISTICS checks the target value before resolving the statistics
  name. A target below −1 fails even with IF EXISTS. A valid target and
  an absent statistics object produce a no-op with IF EXISTS and a lookup
  failure otherwise.
* ALTER TABLE, ALTER INDEX and ALTER MATERIALIZED VIEW can move all objects
  between tablespaces. The [administration rule](../SQLean/InitialCatalog/Administration.lean)
  checks the specified roles and source tablespace before scanning objects.
  A missing tablespace rules out a successful move.
* ALTER COLLATION REFRESH VERSION depends on the provider, encoding and
  version. The test checks the bootstrap ICU and libc observations
  for `en-x-icu` and `en_US` in a UTF8 database. Different installations
  require matching provider facts or an explicit version inventory.

The [native comparison](../scripts/check_maintenance_lookup_cli.py)
checks notices, SQLSTATEs, the extended statistics inventory and both
stored and provider versions. The [results](corpus/typed-coverage-v0.37/2026-12-27-definitions-and-lookups/maintenance-lookup.json)
cover eight upstream and 25 generated statements, each in both spellings.
