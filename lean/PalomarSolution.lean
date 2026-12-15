/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`PalomarSolution.lean`) — OddCycleInfiniteFamily.
Discharges all 5 headline targets from `PalomarChallenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import InfiniteFamily

@[expose] public section

namespace OddCycleInfiniteFamily.Palomar

def cycDist (n a b : Nat) : Nat :=
  min ((a + n - b) % n) ((b + n - a) % n)

def HasCycleStrongPowIndep (n d N : Nat) : Prop :=
  ∃ f : Fin N → (Fin d → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin d, cycDist n (f i t).val (f j t).val ≤ 1)

def hstarM (k : Nat) : Nat :=
  4 * k * k + k / 2

private theorem lift_indep {n d N : Nat}
    (h : ZeroErrorFrontier.GraphCore.HasIndepSetOfSize
      (ZeroErrorFrontier.GraphCore.strongPow (ZeroErrorFrontier.GraphCore.cycleGraph n) d) N) :
    HasCycleStrongPowIndep n d N := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun i j hij hall => hf i j hij ?_⟩
  rw [ZeroErrorFrontier.GraphCore.conflict_strongPow_iff]
  intro t
  rw [ZeroErrorFrontier.GraphCore.conflict_cycleGraph_iff]
  exact hall t

theorem target_infinite_family_cgr_beat :
    ∀ j : Nat, 1 ≤ j →
      let k := 2 * j + 1
      let n := 8 * k + 1
      let M := hstarM k
      let m := M - 2
      ∃ N : Nat, HasCycleStrongPowIndep n 16 N ∧
        N = (M ^ 4 + (6 * m * m + 8 * m + 6)) * (n * n) ^ 4 ∧
        (M * (n * n)) ^ 4 < N := by
  intro j hj
  rcases InfiniteFamily.t1_infinite_family_cgr_beat j hj with ⟨N, hind, hEq, hLt⟩
  exact ⟨N, lift_indep hind, hEq, hLt⟩

theorem target_c25_world_record :
    ∃ M : Nat, HasCycleStrongPowIndep 25 144 M ∧
      12344900235675682 ^ 144 ≤ M * (10 ^ 15) ^ 144 := by
  rcases InfiniteFamily.t_c25_world_record with ⟨M, hind, hbd⟩
  exact ⟨M, lift_indep hind, hbd⟩

theorem target_c41_world_record :
    ∃ M : Nat, HasCycleStrongPowIndep 41 432 M ∧
      20356925009821411 ^ 432 ≤ M * (10 ^ 15) ^ 432 := by
  rcases InfiniteFamily.t_c41_world_record with ⟨M, hind, hbd⟩
  exact ⟨M, lift_indep hind, hbd⟩

theorem target_c57_world_record :
    ∃ M : Nat, HasCycleStrongPowIndep 57 1296 M ∧
      28362024696562072 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 := by
  rcases InfiniteFamily.t_c57_world_record with ⟨M, hind, hbd⟩
  exact ⟨M, lift_indep hind, hbd⟩

theorem target_c73_world_record :
    ∃ M : Nat, HasCycleStrongPowIndep 73 1296 M ∧
      36364873243254030 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 := by
  rcases InfiniteFamily.t_c73_world_record with ⟨M, hind, hbd⟩
  exact ⟨M, lift_indep hind, hbd⟩

end OddCycleInfiniteFamily.Palomar
