module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import ZeroErrorFrontier.GraphCore
public import ZeroErrorFrontier.CosetQuotient

namespace Challenge
open ZeroErrorFrontier.GraphCore
open ZeroErrorFrontier.CosetQuotient

@[expose] public section

def T1_InfiniteFamilyCGRBeatStmt : Prop :=
  ∀ j : Nat, 1 ≤ j →
    let k := 2 * j + 1
    let n := 8 * k + 1
    let M := hstarM k
    let m := M - 2
    ∃ N : Nat, HasIndepSetOfSize (strongPow (cycleGraph n) 16) N ∧
      N = (M ^ 4 + (6 * m * m + 8 * m + 6)) * (n * n) ^ 4 ∧
      (M * (n * n)) ^ 4 < N

def T2_C25NewRecordStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 25) 144) M ∧
    12344900235675682 ^ 144 ≤ M * (10 ^ 15) ^ 144

def T3_C41WorldRecordStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 41) 432) M ∧
    20356925009821411 ^ 432 ≤ M * (10 ^ 15) ^ 432

def T4_C57WorldRecordStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 57) 1296) M ∧
    28362024696562072 ^ 1296 ≤ M * (10 ^ 15) ^ 1296

def T5_C73WorldRecordStmt : Prop :=
  ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 73) 1296) M ∧
    36364873243254030 ^ 1296 ≤ M * (10 ^ 15) ^ 1296

end
end Challenge
