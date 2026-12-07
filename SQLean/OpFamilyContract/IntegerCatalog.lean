import SQLean.SyntaxBase

namespace SQLean.OpFamilyContract

/-- PostgreSQL 16 pg_catalog.integer_ops strategy OIDs, indexed by its two operand
types and native btree strategy order. Hash equality uses the same operator. -/
def stockOperators : Nat → Nat → List Nat
  | 20, 20 => [412, 414, 410, 415, 413]
  | 20, 21 => [1870, 1872, 1868, 1873, 1871]
  | 20, 23 => [418, 420, 416, 430, 419]
  | 21, 20 => [1864, 1866, 1862, 1867, 1865]
  | 21, 21 => [95, 522, 94, 524, 520]
  | 21, 23 => [534, 540, 532, 542, 536]
  | 23, 20 => [37, 80, 15, 82, 76]
  | 23, 21 => [535, 541, 533, 543, 537]
  | 23, 23 => [97, 523, 96, 525, 521]
  | _, _ => []

/-- Integer comparison and standard/extended hash support pg_proc identities. -/
def stockRoutine : Name → Nat → Nat → Nat → Option (Name × Nat)
  | "btree", 1, 20, 20 => some ("btint8cmp", 842)
  | "btree", 1, 20, 21 => some ("btint82cmp", 2193)
  | "btree", 1, 20, 23 => some ("btint84cmp", 2189)
  | "btree", 1, 21, 20 => some ("btint28cmp", 2192)
  | "btree", 1, 21, 21 => some ("btint2cmp", 350)
  | "btree", 1, 21, 23 => some ("btint24cmp", 2190)
  | "btree", 1, 23, 20 => some ("btint48cmp", 2188)
  | "btree", 1, 23, 21 => some ("btint42cmp", 2191)
  | "btree", 1, 23, 23 => some ("btint4cmp", 351)
  | "hash", 1, 20, 20 => some ("hashint8", 949)
  | "hash", 2, 20, 20 => some ("hashint8extended", 442)
  | "hash", 1, 21, 21 => some ("hashint2", 449)
  | "hash", 2, 21, 21 => some ("hashint2extended", 441)
  | "hash", 1, 23, 23 => some ("hashint4", 450)
  | "hash", 2, 23, 23 => some ("hashint4extended", 425)
  | _, _, _, _ => none

end SQLean.OpFamilyContract
