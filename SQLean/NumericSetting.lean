/-! Stock PostgreSQL 16.15 USERSET bounds shared by the session and
persistent setting rules. This module depends only on Lean's Prelude. -/
namespace SQLean.SessionGucContract

def roundedBlocks (amount block : Nat) :=
  let q := amount / block
  let rem := 2 * (amount % block)
  if rem > block || (rem == block && q % 2 == 1) then q+1 else q

theorem roundedBlocks_nearest (n : Nat) :
    8 * roundedBlocks n 8 ≤ n + 4 ∧ n ≤ 8 * roundedBlocks n 8 + 4 := by
  simp only [roundedBlocks]
  split <;> simp_all <;> omega

theorem roundedBlocks_half (k : Nat) :
    roundedBlocks (8*k+4) 8 = if k % 2 = 1 then k+1 else k := by
  have div : (8*k+4)/8 = k := by omega
  have mod : (8*k+4)%8 = 4 := by omega
  simp [roundedBlocks,div,mod]

/-- For any positive catalog unit, both rounding errors are
bounded by half a unit. A half-unit input selects the even quotient. -/
theorem roundedBlocks_error (n block : Nat) (pos : 0 < block) :
    2 * (block * roundedBlocks n block) ≤ 2 * n + block ∧
    2 * n ≤ 2 * (block * roundedBlocks n block) + block := by
  have splitN := Nat.div_add_mod n block
  have rem := Nat.mod_lt n pos
  simp only [roundedBlocks,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq]
  generalize n / block = q at *
  generalize n % block = r at *
  split
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  · omega

theorem roundedBlocks_even (n block : Nat) (tie : 2 * (n % block) = block) :
    roundedBlocks n block % 2 = 0 := by
  simp [roundedBlocks,tie]
  generalize n / block = q
  split <;> omega

namespace Stock

/-- Only USERSET numbers whose normalizers are independent of the session.
The catalog projection represents a non-integral pg_settings bound as zero. -/
inductive Number where
  | integer (lo hi : Int) (unit : String := "")
  | cost (lo : Int) (hi : Option Int := none)
  | delay
  | timeout

def number? : String → Option Number
  | "work_mem" | "logical_decoding_work_mem" | "gin_pending_list_limit" =>
      some (.integer 64 2147483647 "kB")
  | "maintenance_work_mem" => some (.integer 1024 2147483647 "kB")
  | "wal_skip_threshold" => some (.integer 0 2147483647 "kB")
  | "min_parallel_table_scan_size" | "min_parallel_index_scan_size" =>
      some (.integer 0 715827882 "8kB")
  | "effective_cache_size" => some (.integer 1 2147483647 "8kB")
  | "backend_flush_after" => some (.integer 0 256 "8kB")
  | "max_parallel_workers" | "max_parallel_maintenance_workers" | "max_parallel_workers_per_gather" =>
      some (.integer 0 1024)
  | "extra_float_digits" => some (.integer (-15) 3)
  | "from_collapse_limit" | "join_collapse_limit" | "scram_iterations" => some (.integer 1 2147483647)
  | "gin_fuzzy_search_limit" | "geqo_generations" | "geqo_pool_size" => some (.integer 0 2147483647)
  | "geqo_threshold" => some (.integer 2 2147483647)
  | "geqo_effort" => some (.integer 1 10)
  | "default_statistics_target" | "vacuum_cost_limit" => some (.integer 1 10000)
  | "vacuum_cost_page_dirty" | "vacuum_cost_page_hit" | "vacuum_cost_page_miss" => some (.integer 0 10000)
  | "commit_siblings" => some (.integer 0 1000)
  | "vacuum_failsafe_age" | "vacuum_multixact_failsafe_age" => some (.integer 0 2100000000)
  | "vacuum_freeze_min_age" | "vacuum_multixact_freeze_min_age" => some (.integer 0 1000000000)
  | "vacuum_freeze_table_age" | "vacuum_multixact_freeze_table_age" => some (.integer 0 2000000000)
  | "lock_timeout" | "statement_timeout" | "idle_session_timeout" | "idle_in_transaction_session_timeout"
  | "wal_sender_timeout" | "client_connection_check_interval" => some .timeout
  | "vacuum_cost_delay" => some .delay
  | "hash_mem_multiplier" => some (.cost 1 (some 1000))
  | "cursor_tuple_fraction" | "geqo_seed" => some (.cost 0 (some 1))
  | "jit_above_cost" | "jit_inline_above_cost" | "jit_optimize_above_cost" => some (.cost (-1))
  | "parallel_setup_cost" | "parallel_tuple_cost" | "seq_page_cost" | "random_page_cost"
  | "cpu_index_tuple_cost" | "cpu_operator_cost" | "cpu_tuple_cost" => some (.cost 0)
  | _ => none

def Number.kind : Number → String
  | .integer .. | .timeout => "integer"
  | _ => "real"

def Number.bounds : Number → Int × Int × String
  | .integer lo hi unit => (lo,hi,unit)
  | .cost lo hi => (lo,hi.getD 0,"")
  | .delay => (0,100,"ms")
  | .timeout => (0,2147483647,"ms")

end Stock
end SQLean.SessionGucContract
