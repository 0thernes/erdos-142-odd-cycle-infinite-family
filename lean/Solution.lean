module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import ZeroErrorFrontier.GraphCore
public import ZeroErrorFrontier.CosetQuotient
public import InfiniteFamily

/-!
# Palomar v0.4 Verified Solution (`Solution.lean`) — Zero `sorry`, Zero `native_decide`
-/

@[expose] public section

namespace Solution

open ZeroErrorFrontier.GraphCore
open ZeroErrorFrontier.CosetQuotient
open InfiniteFamily

theorem t1_infinite_family_cgr_beat :
    ∀ j : Nat, 1 ≤ j →
      let k := 2 * j + 1
      let n := 8 * k + 1
      let M := hstarM k
      let m := M - 2
      ∃ N : Nat, HasIndepSetOfSize (strongPow (cycleGraph n) 16) N ∧
        N = (M ^ 4 + (6 * m * m + 8 * m + 6)) * (n * n) ^ 4 ∧
        (M * (n * n)) ^ 4 < N :=
  InfiniteFamily.t1_infinite_family_cgr_beat

theorem t2_c25_new_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 25) 144) M ∧
      12344900235675682 ^ 144 ≤ M * (10 ^ 15) ^ 144 :=
  InfiniteFamily.t_c25_world_record

theorem t3_c41_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 41) 432) M ∧
      20356925009821411 ^ 432 ≤ M * (10 ^ 15) ^ 432 :=
  InfiniteFamily.t_c41_world_record

theorem t4_c57_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 57) 1296) M ∧
      28362024696562072 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 :=
  InfiniteFamily.t_c57_world_record

theorem t5_c73_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 73) 1296) M ∧
      36364873243254030 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 :=
  InfiniteFamily.t_c73_world_record

end Solution

end
