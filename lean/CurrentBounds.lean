module
-- SPDX-License-Identifier: Apache-2.0

public import PalomarSolution

/-!
The four displayed bounds, using only cyclic distance in their statement.
This keeps the historical five-target challenge intact. Bounds are
integer certificates. The real-root argument is given in the paper.
-/

@[expose] public section

namespace OddCycleInfiniteFamily

open Palomar

def Certifies (n p t : Nat) : Prop :=
  ∃ N : Nat, HasCycleStrongPowIndep n p N ∧ t ^ p ≤ N * (10 ^ 15) ^ p

private theorem of_graph {n p t : Nat}
    (h : ∃ N : Nat, ZeroErrorFrontier.GraphCore.HasIndepSetOfSize
      (ZeroErrorFrontier.GraphCore.strongPow (ZeroErrorFrontier.GraphCore.cycleGraph n) p) N ∧
      t ^ p ≤ N * (10 ^ 15) ^ p) : Certifies n p t := by
  obtain ⟨N, ⟨f, hf⟩, hsize⟩ := h
  refine ⟨N, ⟨f, fun i j hij hall => hf i j hij ?_⟩, hsize⟩
  rw [ZeroErrorFrontier.GraphCore.conflict_strongPow_iff]
  intro t
  rw [ZeroErrorFrontier.GraphCore.conflict_cycleGraph_iff]
  exact hall t

theorem current_lower_bounds :
    Certifies 25 144 12344900235675682 ∧
    Certifies 41 432 20356925009821411 ∧
    Certifies 57 864 28362066152175756 ∧
    Certifies 73 1728 36364949330019131 :=
  ⟨target_c25_world_record, target_c41_world_record,
   of_graph InfiniteFamily.t_mixed_c57_lower_bound,
   of_graph InfiniteFamily.t_mixed_c73_lower_bound⟩

end OddCycleInfiniteFamily
