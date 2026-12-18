module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import ZeroErrorFrontier.GraphCore
public import ZeroErrorFrontier.CosetQuotient
public import ZeroErrorFrontier.SeparationCalculus
public import ZeroErrorFrontier.WorldRecords

/-!
# Infinite-Family Odd-Cycle Shannon-Capacity Beat (`C_{16j+9}`, `j ≥ 1`) & Four World Records
# (`C₂₅`, `C₄₁`, `C₅₇`, `C₇₃`) — Pure Zero-Mathlib Lean 4.35.0, Zero `sorry`, Zero `native_decide`

1. **Universal Infinite-Family Theorem (`t1_infinite_family_cgr_beat`):**
   For EVERY integer `j ≥ 1`, setting `k = 2j + 1`, `n = 8k + 1 = 16j + 9`, `M = hstarM k = 4k^2 + j`,
   and `m = M - 2`:
   `α(C_n^{⊠ 16}) ≥ ((m + 2)^4 + (6*m^2 + 8*m + 6)) * (n^2)^4 > (M * n^2)^4`,
   strictly surpassing Codenotti–Gerace–Resta (2003) Theorem 1 for infinitely many odd cycles
   `C_{25}, C_{41}, C_{57}, C_{73}, C_{89}, ...` simultaneously.
2. **Four Explicit 15-Decimal World Records:**
   - `C₂₅` (`p = 144`, `T3c -> T3c -> C4b`): `Θ(C₂₅) ≥ 12.344900235675682` (strictly beats Donahue Nov 2026 MathWorld `12.344196091426841`)
   - `C₄₁` (`p = 432`, `T3c^3 -> C4b`):      `Θ(C₄₁) ≥ 20.356925009821411` (`+0.007977` over CGR 2003 Table 1)
   - `C₅₇` (`p = 1296`, `T3c->T3e->T3c^2->C4b`): `Θ(C₅₇) ≥ 28.362024696562072` (`+0.005651` over CGR 2003 Table 1)
   - `C₇₃` (`p = 1296`, `T3e^2->T3c^2->C4b`):    `Θ(C₇₃) ≥ 36.364873243254030` (`+0.004370` over CGR 2003 Theorem 1)
-/

namespace InfiniteFamily

open ZeroErrorFrontier.GraphCore
open ZeroErrorFrontier.CosetQuotient
open ZeroErrorFrontier.SeparationCalculus
open ZeroErrorFrontier.WorldRecords

@[expose] public section

def baseWeight (m : Nat) : Letter → Nat
  | .B => m + 1
  | .N => m
  | .A => 1
  | .D => 1
  | .O => 1
  | .H => 1
  | .V => 1

/-- Degree-4 polynomial `(c0, c1, c2, c3, c4)` over `Nat` for instant kernel-verified expansion of `codeC4b`. -/
structure Poly4 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  deriving DecidableEq

def evalP4 (p : Poly4) (m : Nat) : Nat :=
  p.c0 + p.c1 * m + p.c2 * (m * m) + p.c3 * (m * m * m) + p.c4 * (m * m * m * m)

def addP4 (p q : Poly4) : Poly4 :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3, p.c4 + q.c4⟩

def mulB (p : Poly4) : Poly4 :=
  ⟨p.c0, p.c0 + p.c1, p.c1 + p.c2, p.c2 + p.c3, p.c3 + p.c4⟩

def mulN (p : Poly4) : Poly4 :=
  ⟨0, p.c0, p.c1, p.c2, p.c3⟩

def stepP4 (p : Poly4) : Letter → Poly4
  | .B => mulB p
  | .N => mulN p
  | _  => p

def wordP4 (u : Fin 4 → Letter) : Poly4 :=
  stepP4 (stepP4 (stepP4 (stepP4 ⟨1, 0, 0, 0, 0⟩ (u 0)) (u 1)) (u 2)) (u 3)

def sumP4 : List (Fin 4 → Letter) → Poly4
  | [] => ⟨0, 0, 0, 0, 0⟩
  | u :: tl => addP4 (wordP4 u) (sumP4 tl)

private theorem evalP4_add (p q : Poly4) (m : Nat) :
    evalP4 (addP4 p q) m = evalP4 p m + evalP4 q m := by
  dsimp [evalP4, addP4]
  simp only [Nat.add_mul]; omega

private theorem evalP4_step (p : Poly4) (hc4 : p.c4 = 0) (c : Letter) (m : Nat) :
    evalP4 (stepP4 p c) m = evalP4 p m * baseWeight m c := by
  cases c
  · -- .B: multiply by (m + 1)
    dsimp [evalP4, stepP4, mulB, baseWeight]; rw [hc4]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have h1 : p.c1 * m * m = p.c1 * (m * m) := Nat.mul_assoc ..
    have h2 : p.c2 * (m * m) * m = p.c2 * (m * m * m) := Nat.mul_assoc ..
    have h3 : p.c3 * (m * m * m) * m = p.c3 * (m * m * m * m) := Nat.mul_assoc ..
    rw [h1, h2, h3]; omega
  · -- .N: multiply by m
    dsimp [evalP4, stepP4, mulN, baseWeight]; rw [hc4]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.add_mul]
    have h1 : p.c1 * m * m = p.c1 * (m * m) := Nat.mul_assoc ..
    have h2 : p.c2 * (m * m) * m = p.c2 * (m * m * m) := Nat.mul_assoc ..
    have h3 : p.c3 * (m * m * m) * m = p.c3 * (m * m * m * m) := Nat.mul_assoc ..
    rw [h1, h2, h3]
  · simp [evalP4, stepP4, baseWeight]
  · simp [evalP4, stepP4, baseWeight]
  · simp [evalP4, stepP4, baseWeight]
  · simp [evalP4, stepP4, baseWeight]
  · simp [evalP4, stepP4, baseWeight]

private theorem stepP4_c4_zero (p : Poly4) (h3 : p.c3 = 0) (h4 : p.c4 = 0) (c : Letter) :
    (stepP4 p c).c4 = 0 := by
  cases c <;> simp [stepP4, mulB, mulN, h3, h4]

private theorem stepP4_c3_zero (p : Poly4) (h2 : p.c2 = 0) (h3 : p.c3 = 0) (c : Letter) :
    (stepP4 p c).c3 = 0 := by
  cases c <;> simp [stepP4, mulB, mulN, h2, h3]

private theorem stepP4_c2_zero (p : Poly4) (h1 : p.c1 = 0) (h2 : p.c2 = 0) (c : Letter) :
    (stepP4 p c).c2 = 0 := by
  cases c <;> simp [stepP4, mulB, mulN, h1, h2]

private theorem evalP4_word (u : Fin 4 → Letter) (m : Nat) :
    evalP4 (wordP4 u) m = tupleSz (baseWeight m) 4 u := by
  let p0 : Poly4 := ⟨1, 0, 0, 0, 0⟩
  let p1 := stepP4 p0 (u 0)
  let p2 := stepP4 p1 (u 1)
  let p3 := stepP4 p2 (u 2)
  have h1_c2 : p1.c2 = 0 := stepP4_c2_zero p0 rfl rfl (u 0)
  have h1_c3 : p1.c3 = 0 := stepP4_c3_zero p0 rfl rfl (u 0)
  have h1_c4 : p1.c4 = 0 := stepP4_c4_zero p0 rfl rfl (u 0)
  have h2_c3 : p2.c3 = 0 := stepP4_c3_zero p1 h1_c2 h1_c3 (u 1)
  have h2_c4 : p2.c4 = 0 := stepP4_c4_zero p1 h1_c3 h1_c4 (u 1)
  have h3_c4 : p3.c4 = 0 := stepP4_c4_zero p2 h2_c3 h2_c4 (u 2)
  change evalP4 (stepP4 p3 (u 3)) m = _
  rw [evalP4_step p3 h3_c4 (u 3) m, evalP4_step p2 h2_c4 (u 2) m,
      evalP4_step p1 h1_c4 (u 1) m, evalP4_step p0 rfl (u 0) m]
  dsimp [p0, evalP4, tupleSz]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]

private theorem evalP4_sum (L : List (Fin 4 → Letter)) (m : Nat) :
    evalP4 (sumP4 L) m = sumListSizes L (tupleSz (baseWeight m) 4) := by
  induction L with
  | nil => simp [sumP4, evalP4, sumListSizes]
  | cons u tl ih =>
    simp only [sumP4, sumListSizes]
    rw [evalP4_add, evalP4_word, ih]

private theorem sumP4_codeC4b : sumP4 codeC4b = ⟨22, 40, 30, 8, 1⟩ := by decide

private theorem poly_expand_step (m : Nat) :
    sumListSizes codeC4b (tupleSz (baseWeight m) 4) =
      (m + 2) ^ 4 + (6 * m * m + 8 * m + 6) := by
  rw [← evalP4_sum, sumP4_codeC4b]
  dsimp [evalP4]
  have hpow4 : (m + 2) ^ 4 = m * m * m * m + 8 * (m * m * m) + 24 * (m * m) + 32 * m + 16 := by
    have h4 : (m + 2) ^ 4 = (m + 2) * (m + 2) * (m + 2) * (m + 2) := by simp [Nat.pow_succ]
    rw [h4]
    simp only [Nat.add_mul, Nat.mul_add]
    have e5 : m * m * 2 * m = 2 * (m * m * m) := by ac_rfl
    have e6 : m * 2 * m * m = 2 * (m * m * m) := by ac_rfl
    have e7 : 2 * m * m * m = 2 * (m * m * m) := by ac_rfl
    have e8 : m * m * m * 2 = 2 * (m * m * m) := by ac_rfl
    have e9 : m * 2 * 2 * m = 4 * (m * m) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have e10 : 2 * m * 2 * m = 4 * (m * m) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have e11 : 2 * 2 * m * m = 4 * (m * m) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have e12 : m * m * 2 * 2 = 4 * (m * m) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have e13 : m * 2 * m * 2 = 4 * (m * m) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have e14 : 2 * m * m * 2 = 4 * (m * m) := by
      have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
    have e15 : m * 2 * 2 * 2 = 8 * m := by
      have : 8 = 2 * 2 * 2 := rfl; rw [this]; ac_rfl
    have e16 : 2 * m * 2 * 2 = 8 * m := by
      have : 8 = 2 * 2 * 2 := rfl; rw [this]; ac_rfl
    have e17 : 2 * 2 * m * 2 = 8 * m := by
      have : 8 = 2 * 2 * 2 := rfl; rw [this]; ac_rfl
    have e18 : 2 * 2 * 2 * m = 8 * m := rfl
    rw [e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
    omega
  rw [hpow4]
  have h1 : 1 * (m * m * m * m) = m * m * m * m := Nat.one_mul _
  have h3 : 6 * m * m = 6 * (m * m) := Nat.mul_assoc 6 m m
  rw [h1, h3]; omega

private theorem c4b_lift_of_sz {n : Nat} (R : SepRealisation Letter Letter.sep (strongPow (cycleGraph n) 4))
    (M m S : Nat) (hMm : M = m + 2) (hS : 0 < S) (hsz : ∀ c, R.sz c = baseWeight m c * S) :
    ∃ N : Nat, HasIndepSetOfSize (strongPow (cycleGraph n) 16) N ∧
      N = (M ^ 4 + (6 * m * m + 8 * m + 6)) * S ^ 4 ∧
      (M * S) ^ 4 < N := by
  have hIndep : HasIndepSetOfSize (strongPow (cycleGraph n) 16) (sumListSizes codeC4b (tupleSz R.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph n) 4 4 (sumListSizes codeC4b (tupleSz R.sz 4)) (by omega) (liftC4b R)
  have hsz_fn : R.sz = fun c => baseWeight m c * S := funext hsz
  have hcard : sumListSizes codeC4b (tupleSz R.sz 4) =
      sumListSizes codeC4b (tupleSz (baseWeight m) 4) * S ^ 4 := by
    rw [hsz_fn, ← sumListSizes_scale]
    congr 1; funext u
    exact tupleSz_scale (baseWeight m) S 4 u
  have hpoly : sumListSizes codeC4b (tupleSz (baseWeight m) 4) = M ^ 4 + (6 * m * m + 8 * m + 6) := by
    rw [hMm]; exact poly_expand_step m
  have hN_eq : sumListSizes codeC4b (tupleSz R.sz 4) = (M ^ 4 + (6 * m * m + 8 * m + 6)) * S ^ 4 := by
    rw [hcard, hpoly]
  have hstrict : (M * S) ^ 4 < (M ^ 4 + (6 * m * m + 8 * m + 6)) * S ^ 4 := by
    rw [Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hS)
  exact ⟨sumListSizes codeC4b (tupleSz R.sz 4), hIndep, hN_eq, hN_eq ▸ hstrict⟩

/-- **Theorem T1 (Universal Infinite-Family Odd-Cycle Shannon-Capacity Beat over CGR 2003 Theorem 1):**
For EVERY integer `j ≥ 1`, letting `k = 2j + 1`, `n = 8k + 1 = 16j + 9`, and `M = hstarM k = 4k^2 + j`:
composing the universal `n^2`-port `H*` system with `codeC4b` yields an independent set in `C_n^{⊠ 16}`
whose size equals `(M^4 + 6*(M-2)^2 + 8*(M-2) + 6) * (n^2)^4`, strictly exceeding `(M * n^2)^4`! -/
theorem t1_infinite_family_cgr_beat (j : Nat) (hj : 1 ≤ j) :
    let k := 2 * j + 1
    let n := 8 * k + 1
    let M := hstarM k
    let m := M - 2
    ∃ N : Nat, HasIndepSetOfSize (strongPow (cycleGraph n) 16) N ∧
      N = (M ^ 4 + (6 * m * m + 8 * m + 6)) * (n * n) ^ 4 ∧
      (M * (n * n)) ^ 4 < N := by
  intro k n M m
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hodd : k % 2 = 1 := by dsimp [k]; omega
  have hM2 : 2 ≤ M := by
    dsimp [M, hstarM]
    have h9 : 9 ≤ k * k := Nat.mul_le_mul hk hk
    rw [Nat.mul_assoc 4 k k]
    omega
  have hMm : M = m + 2 := by dsimp [m]; omega
  have hn_pos : 0 < n := by dsimp [n]; omega
  apply c4b_lift_of_sz (hstarOddRichPortSystem k hk hodd).toSepRealisation M m (n * n) hMm (Nat.mul_pos hn_pos hn_pos)
  intro c
  rw [hstarOddRichPortSystem_sz]
  cases c
  · dsimp [baseWeight]; congr 1; dsimp [M, m]; omega
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ### Monotone 28-Digit Kernel Certificate for `C_25` (`p = 144`, `['T3c', 'T3c', 'C4b']`) -/

def lo_c25_0 : Letter → Nat
  | .B => 22500 | .N => 21875 | .A => 625 | .D => 625 | .O => 625 | .H => 625 | .V => 625

def lo_c25_1 : Letter → Nat
  | .B => 11444091796875 | .N => 10495361328125 | .A => 974365234375 | .D => 897216796875 | .O => 0 | .H => 922851562500 | .V => 948486328125

def lo_c25_2 : Letter → Nat
  | .B => 15614685839005687739700078964233 | .N => 11900744684386736480519175529479 | .A => 4073124631970131304115056991577 | .D => 2964923141411418328061699867248 | .O => 0 | .H => 3325307670820620842278003692626 | .V => 3685621917183743789792060852050

theorem t_c25_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 25) 144) M ∧
      12344900235675682 ^ 144 ≤ M * (10 ^ 15) ^ 144 := by
  let R0 := (hstarOddRichPortSystem 3 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 3) (by omega) (liftT3c R0)
  let R2 := repackSep (a := 12) (b := 3) (by omega) (liftT3c R1)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 25) 144) (sumListSizes codeC4b (tupleSz R2.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 25) 36 4 _ (by omega) (liftC4b R2)
  have h0 : ∀ c, lo_c25_0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, lo_c25_1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT3c lo_c25_0 lo_c25_1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, lo_c25_2 c * 10 ^ 8 ≤ R2.sz c :=
    stepLo_tbl tblT3c lo_c25_1 lo_c25_2 R1.sz 0 8 8 (by decide) h1 (by intro c; cases c <;> decide)
  have hM_lo : sumListSizes codeC4b (tupleSz lo_c25_2 4) * 10 ^ 32 ≤ sumListSizes codeC4b (tupleSz R2.sz 4) :=
    stepFinal_code codeC4b lo_c25_2 R2.sz 8 32 (by decide) h2
  have hu0 := powLe_base 12344900235675682
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 1523965618287855089866270862) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 232247120572348444392785457589) (by decide)
  have hu3 := powLe_sq hu2 (sh := 27) (by decide) (U' := 53938725014146956020991884404697) (by decide)
  have hu4 := powLe_sq hu3 (sh := 32) (by decide) (U' := 29093860561517625410068873249334) (by decide)
  have hu5 := powLe_cube hu4 (sh := 63) (by decide) (U' := 24626577476637945002316492235622) (by decide)
  have hu6 := powLe_cube hu5 (sh := 63) (by decide) (U' := 14935239025595098683713113573684) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R2.sz 4), hM,
    powLe_finish hu6 hM_lo (by decide) (by decide)⟩

/-! ### Monotone 28-Digit Kernel Certificate for `C_41` (`p = 432`, `['T3c', 'T3c', 'T3c', 'C4b']`) -/

def lo_c41_0 : Letter → Nat
  | .B => 169781 | .N => 168100 | .A => 1681 | .D => 1681 | .O => 1681 | .H => 1681 | .V => 1681

def lo_c41_1 : Letter → Nat
  | .B => 4896929963089310 | .N => 4751572023210469 | .A => 146782971151141 | .D => 142503127230000 | .O => 0 | .H => 143928158502300 | .V => 145353189774600

def lo_c41_2 : Letter → Nat
  | .B => 11805190009818558510255279085523 | .N => 10759992504834845107084053192829 | .A => 1084656094514545947112684426314 | .D => 965206600023791040389890181734 | .O => 0 | .H => 1004681100930644116630786191191 | .V => 1044154630496330922632872000510

def lo_c41_3 : Letter → Nat
  | .B => 17229647801441734117290475440973 | .N => 12876798476661803093567071063674 | .A => 4826282165671397048604823598411 | .D => 3352474439131476175822436329221 | .O => 0 | .H => 3828551011390073917394464857657 | .V => 4304285191886009158426331146322

theorem t_c41_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 41) 432) M ∧
      20356925009821411 ^ 432 ≤ M * (10 ^ 15) ^ 432 := by
  let R0 := (hstarOddRichPortSystem 5 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 3) (by omega) (liftT3c R0)
  let R2 := repackSep (a := 12) (b := 3) (by omega) (liftT3c R1)
  let R3 := repackSep (a := 36) (b := 3) (by omega) (liftT3c R2)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 41) 432) (sumListSizes codeC4b (tupleSz R3.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 41) 108 4 _ (by omega) (liftC4b R3)
  have h0 : ∀ c, lo_c41_0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, lo_c41_1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT3c lo_c41_0 lo_c41_1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, lo_c41_2 c * 10 ^ 16 ≤ R2.sz c :=
    stepLo_tbl tblT3c lo_c41_1 lo_c41_2 R1.sz 0 16 16 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, lo_c41_3 c * 10 ^ 110 ≤ R3.sz c :=
    stepLo_tbl tblT3c lo_c41_2 lo_c41_3 R2.sz 16 62 110 (by decide) h2 (by intro c; cases c <;> decide)
  have hM_lo : sumListSizes codeC4b (tupleSz lo_c41_3 4) * 10 ^ 440 ≤ sumListSizes codeC4b (tupleSz R3.sz 4) :=
    stepFinal_code codeC4b lo_c41_3 R3.sz 110 440 (by decide) h3
  have hu0 := powLe_base 20356925009821411
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 4144043958554924543388101141) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 1717310033043556916665468001377) (by decide)
  have hu3 := powLe_sq hu2 (sh := 29) (by decide) (U' := 29491537495920625489942034117998) (by decide)
  have hu4 := powLe_sq hu3 (sh := 31) (by decide) (U' := 86975078387329219733680404042775) (by decide)
  have hu5 := powLe_cube hu4 (sh := 64) (by decide) (U' := 65793726702925519570885139784559) (by decide)
  have hu6 := powLe_cube hu5 (sh := 64) (by decide) (U' := 28480883641444662958123154582147) (by decide)
  have hu7 := powLe_cube hu6 (sh := 63) (by decide) (U' := 23102574451011050417257437749376) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R3.sz 4), hM,
    powLe_finish hu7 hM_lo (by decide) (by decide)⟩

/-! ### Monotone 28-Digit Kernel Certificate for `C_57` (`p = 1296`, `['T3c', 'T3e', 'T3c', 'T3c', 'C4b']`) -/

def lo_c57_0 : Letter → Nat
  | .B => 643302 | .N => 640053 | .A => 3249 | .D => 3249 | .O => 3249 | .H => 3249 | .V => 3249

def lo_c57_1 : Letter → Nat
  | .B => 266263314822733167 | .N => 262229709661778277 | .A => 4053874361279049 | .D => 3993032463859323 | .O => 0 | .H => 4013301664183482 | .V => 4033570864507641

def lo_c57_2 : Letter → Nat
  | .B => 18919755711766137563364068994128 | .N => 18070322097651186524969990490695 | .A => 845039668687035805127461891841 | .D => 828239029838353009781308186386 | .O => 0 | .H => 832422287194322771664625051773 | .V => 840849842945193021985477399646

def lo_c57_3 : Letter → Nat
  | .B => 68536606174693056292233286903943 | .N => 59434817940239730983126747926522 | .A => 9434043049789790960538505370246 | .D => 8113509230603750106613940718753 | .O => 0 | .H => 8537807773224922930082615850357 | .V => 8995946212311513674106254426926

def lo_c57_4 : Letter → Nat
  | .B => 35568548646918547250588994417550 | .N => 22890611525012100047254098473349 | .A => 14366965073746040563107294033688 | .D => 8598285525461515404624767906852 | .O => 0 | .H => 10433527354730676712595920542020 | .V => 12274635981055588574398347258664

theorem t_c57_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 57) 1296) M ∧
      28362024696562072 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 := by
  let R0 := (hstarOddRichPortSystem 7 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 3) (by omega) (liftT3c R0)
  let R2 := repackSep (a := 12) (b := 3) (by omega) (liftT3e R1)
  let R3 := repackSep (a := 36) (b := 3) (by omega) (liftT3c R2)
  let R4 := repackSep (a := 108) (b := 3) (by omega) (liftT3c R3)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 57) 1296) (sumListSizes codeC4b (tupleSz R4.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 57) 324 4 _ (by omega) (liftC4b R4)
  have h0 : ∀ c, lo_c57_0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, lo_c57_1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT3c lo_c57_0 lo_c57_1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, lo_c57_2 c * 10 ^ 21 ≤ R2.sz c :=
    stepLo_tbl tblT3e lo_c57_1 lo_c57_2 R1.sz 0 21 21 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, lo_c57_3 c * 10 ^ 125 ≤ R3.sz c :=
    stepLo_tbl tblT3c lo_c57_2 lo_c57_3 R2.sz 21 62 125 (by decide) h2 (by intro c; cases c <;> decide)
  have h4 : ∀ c, lo_c57_4 c * 10 ^ 439 ≤ R4.sz c :=
    stepLo_tbl tblT3c lo_c57_3 lo_c57_4 R3.sz 125 64 439 (by decide) h3 (by intro c; cases c <;> decide)
  have hM_lo : sumListSizes codeC4b (tupleSz lo_c57_4 4) * 10 ^ 1756 ≤ sumListSizes codeC4b (tupleSz R4.sz 4) :=
    stepFinal_code codeC4b lo_c57_4 R4.sz 439 1756 (by decide) h4
  have hu0 := powLe_base 28362024696562072
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 8044044448883968923061761490) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 6470665109562099532030040440641) (by decide)
  have hu3 := powLe_sq hu2 (sh := 30) (by decide) (U' := 41869506960104297540699977122138) (by decide)
  have hu4 := powLe_sq hu3 (sh := 32) (by decide) (U' := 17530556130822222148125080287514) (by decide)
  have hu5 := powLe_cube hu4 (sh := 62) (by decide) (U' := 53874974917718454533925618779743) (by decide)
  have hu6 := powLe_cube hu5 (sh := 64) (by decide) (U' := 15637281089183439254791521134049) (by decide)
  have hu7 := powLe_cube hu6 (sh := 62) (by decide) (U' := 38236992757730519782267212130772) (by decide)
  have hu8 := powLe_cube hu7 (sh := 63) (by decide) (U' := 55905068811983981605598987066761) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R4.sz 4), hM,
    powLe_finish hu8 hM_lo (by decide) (by decide)⟩

/-! ### Monotone 28-Digit Kernel Certificate for `C_73` (`p = 1296`, `['T3e', 'T3e', 'T3c', 'T3c', 'C4b']`) -/

def lo_c73_0 : Letter → Nat
  | .B => 1742583 | .N => 1737254 | .A => 5329 | .D => 5329 | .O => 5329 | .H => 5329 | .V => 5329

def lo_c73_1 : Letter → Nat
  | .B => 5292013671808676583 | .N => 5243565986607194990 | .A => 48348863951714876 | .D => 48299528993944662 | .O => 0 | .H => 48299528993944662 | .V => 48348863951714876

def lo_c73_2 : Letter → Nat
  | .B => 14832790749724662517478640798253 | .N => 14428196854070950637296401448588 | .A => 401302028534999976356413786276 | .D => 399668044814768817169250468397 | .O => 0 | .H => 399670547579206094478644186111 | .V => 401299523214144854116287132675

def lo_c73_3 : Letter → Nat
  | .B => 32778514844690873744442456558310 | .N => 30110623725785854091791262011854 | .A => 2716171197752886899923659063359 | .D => 2496001251664418529468773940773 | .O => 0 | .H => 2566009910411157170862758010912 | .V => 2645036752437579919718367446880

def lo_c73_4 : Letter → Nat
  | .B => 36607992504857322261414927215553 | .N => 28050472350649311400325586447480 | .A => 9294204532157792118353254890584 | .D => 6788996067198427445990788623009 | .O => 0 | .H => 7597813137319658471225590667919 | .V => 8420849352387965630154704565293

theorem t_c73_world_record :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 73) 1296) M ∧
      36364873243254030 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 := by
  let R0 := (hstarOddRichPortSystem 9 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 3) (by omega) (liftT3e R0)
  let R2 := repackSep (a := 12) (b := 3) (by omega) (liftT3e R1)
  let R3 := repackSep (a := 36) (b := 3) (by omega) (liftT3c R2)
  let R4 := repackSep (a := 108) (b := 3) (by omega) (liftT3c R3)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 73) 1296) (sumListSizes codeC4b (tupleSz R4.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 73) 324 4 _ (by omega) (liftC4b R4)
  have h0 : ∀ c, lo_c73_0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, lo_c73_1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT3e lo_c73_0 lo_c73_1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, lo_c73_2 c * 10 ^ 25 ≤ R2.sz c :=
    stepLo_tbl tblT3e lo_c73_1 lo_c73_2 R1.sz 0 25 25 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, lo_c73_3 c * 10 ^ 137 ≤ R3.sz c :=
    stepLo_tbl tblT3c lo_c73_2 lo_c73_3 R2.sz 25 62 137 (by decide) h2 (by intro c; cases c <;> decide)
  have h4 : ∀ c, lo_c73_4 c * 10 ^ 474 ≤ R4.sz c :=
    stepLo_tbl tblT3c lo_c73_3 lo_c73_4 R3.sz 137 63 474 (by decide) h3 (by intro c; cases c <;> decide)
  have hM_lo : sumListSizes codeC4b (tupleSz lo_c73_4 4) * 10 ^ 1896 ≤ sumListSizes codeC4b (tupleSz R4.sz 4) :=
    stepFinal_code codeC4b lo_c73_4 R4.sz 474 1896 (by decide) h4
  have hu0 := powLe_base 36364873243254030
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 13224040059979328745489031113) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 17487523550793808860451341075856) (by decide)
  have hu3 := powLe_sq hu2 (sh := 31) (by decide) (U' := 30581347993956810478331311389316) (by decide)
  have hu4 := powLe_sq hu3 (sh := 31) (by decide) (U' := 93521884512748623645231272538088) (by decide)
  have hu5 := powLe_cube hu4 (sh := 64) (by decide) (U' := 81797446899560861405060227563625) (by decide)
  have hu6 := powLe_cube hu5 (sh := 64) (by decide) (U' := 54729218337623239543530698557845) (by decide)
  have hu7 := powLe_cube hu6 (sh := 64) (by decide) (U' := 16392973480641807376141571933189) (by decide)
  have hu8 := powLe_cube hu7 (sh := 62) (by decide) (U' := 44052768708144835224924093047687) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R4.sz 4), hM,
    powLe_finish hu8 hM_lo (by decide) (by decide)⟩


/-- Additive bounds using the substitution chain identified by Eric W. Weisstein. -/
def lo_weisstein_c57_0 : Letter → Nat
  | .B => 643302 | .N => 640053 | .A => 3249 | .D => 3249 | .O => 3249 | .H => 3249 | .V => 3249

def lo_weisstein_c57_1 : Letter → Nat
  | .B => 266263314822733167 | .N => 262229709661778277 | .A => 4053874361279049 | .D => 3993032463859323 | .O => 0 | .H => 4013301664183482 | .V => 4033570864507641

def lo_weisstein_c57_2 : Letter → Nat
  | .B => 18903103156650951777094237488575 | .N => 18045310426709304907207685607739 | .A => 874707361002765125663949998780 | .D => 823735691793824277735506125519 | .O => 0 | .H => 840652073319598564613902922691 | .V => 857568346746208568850401029833

def lo_weisstein_c57_3 : Letter → Nat
  | .B => 68382660227257705098507887765435 | .N => 59196874330197367492522153949756 | .A => 9740643832661280563926591560450 | .D => 8047071379922564815362896414477 | .O => 0 | .H => 8602704493300920728069931683871 | .V => 9158234317676940236249642403285

def lo_weisstein_c57_4 : Letter → Nat
  | .B => 35445639963868125433972475246747 | .N => 22669828726105162189141331525234 | .A => 14733521749695546592767770954484 | .D => 8459733079490875945897469172848 | .O => 0 | .H => 10447226908011625980866526928244 | .V => 12430372219316326000037827681853

theorem t_c57_weisstein_bound :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 57) 1296) M ∧
      28362057945182965 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 := by
  let R0 := (hstarOddRichPortSystem 7 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 3) (by omega) (liftT3c R0)
  let R2 := repackSep (a := 12) (b := 3) (by omega) (liftT3c R1)
  let R3 := repackSep (a := 36) (b := 3) (by omega) (liftT3c R2)
  let R4 := repackSep (a := 108) (b := 3) (by omega) (liftT3c R3)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 57) 1296) (sumListSizes codeC4b (tupleSz R4.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 57) 324 4 _ (by omega) (liftC4b R4)
  have h0 : ∀ c, lo_weisstein_c57_0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, lo_weisstein_c57_1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c57_0 lo_weisstein_c57_1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, lo_weisstein_c57_2 c * 10 ^ 21 ≤ R2.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c57_1 lo_weisstein_c57_2 R1.sz 0 21 21 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, lo_weisstein_c57_3 c * 10 ^ 125 ≤ R3.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c57_2 lo_weisstein_c57_3 R2.sz 21 62 125 (by decide) h2 (by intro c; cases c <;> decide)
  have h4 : ∀ c, lo_weisstein_c57_4 c * 10 ^ 439 ≤ R4.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c57_3 lo_weisstein_c57_4 R3.sz 125 64 439 (by decide) h3 (by intro c; cases c <;> decide)
  have hM_lo : sumListSizes codeC4b (tupleSz lo_weisstein_c57_4 4) * 10 ^ 1756 ≤ sumListSizes codeC4b (tupleSz R4.sz 4) :=
    stepFinal_code codeC4b lo_weisstein_c57_4 R4.sz 439 1756 (by decide) h4
  have hu0 := powLe_base 28362057945182965
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 8044063308859161508888473262) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 6470695451693420200332952576035) (by decide)
  have hu3 := powLe_sq hu2 (sh := 30) (by decide) (U' := 41869899628565915273332721412527) (by decide)
  have hu4 := powLe_sq hu3 (sh := 32) (by decide) (U' := 17530884949061841697691067212778) (by decide)
  have hu5 := powLe_cube hu4 (sh := 62) (by decide) (U' := 53878006551152287061639518176489) (by decide)
  have hu6 := powLe_cube hu5 (sh := 64) (by decide) (U' := 15639921044297771860721151288031) (by decide)
  have hu7 := powLe_cube hu6 (sh := 62) (by decide) (U' := 38256362043242796917574588030949) (by decide)
  have hu8 := powLe_cube hu7 (sh := 63) (by decide) (U' := 55990069470507688290639096934539) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R4.sz 4), hM,
    powLe_finish hu8 hM_lo (by decide) (by decide)⟩

def lo_weisstein_c73_0 : Letter → Nat
  | .B => 1742583 | .N => 1737254 | .A => 5329 | .D => 5329 | .O => 5329 | .H => 5329 | .V => 5329

def lo_weisstein_c73_1 : Letter → Nat
  | .B => 5291817088648727172 | .N => 5243271338868610307 | .A => 48693754653427507 | .D => 48249588699269292 | .O => 0 | .H => 48397593572579934 | .V => 48545598445890576

def lo_weisstein_c73_2 : Letter → Nat
  | .B => 14826343193913629703388542733945 | .N => 14418529404899039771191374842993 | .A => 412729999647293617395969630622 | .D => 397941778239321585953153246518 | .O => 0 | .H => 402858174360349225221281815518 | .V => 407774558972270998359479724475

def lo_weisstein_c73_3 : Letter → Nat
  | .B => 32739514240810122358805921498812 | .N => 30051180442673866878840852283551 | .A => 2790010286141992339916613808354 | .D => 2481891124362945759340145537197 | .O => 0 | .H => 2583618890273998121785452804706 | .V => 2685339743576135790223471318605

def lo_weisstein_c73_4 : Letter → Nat
  | .B => 36514597935492304671430504757003 | .N => 27898306013659986068809438233169 | .A => 9513309620364071425780511533097 | .D => 6723989910811963051189251017805 | .O => 0 | .H => 7625765982989066464752090474084 | .V => 8526822975704339849331471394897

theorem t_c73_weisstein_bound :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 73) 1296) M ∧
      36364902424619381 ^ 1296 ≤ M * (10 ^ 15) ^ 1296 := by
  let R0 := (hstarOddRichPortSystem 9 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 3) (by omega) (liftT3c R0)
  let R2 := repackSep (a := 12) (b := 3) (by omega) (liftT3c R1)
  let R3 := repackSep (a := 36) (b := 3) (by omega) (liftT3c R2)
  let R4 := repackSep (a := 108) (b := 3) (by omega) (liftT3c R3)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 73) 1296) (sumListSizes codeC4b (tupleSz R4.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 73) 324 4 _ (by omega) (liftC4b R4)
  have h0 : ∀ c, lo_weisstein_c73_0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, lo_weisstein_c73_1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c73_0 lo_weisstein_c73_1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, lo_weisstein_c73_2 c * 10 ^ 25 ≤ R2.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c73_1 lo_weisstein_c73_2 R1.sz 0 25 25 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, lo_weisstein_c73_3 c * 10 ^ 137 ≤ R3.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c73_2 lo_weisstein_c73_3 R2.sz 25 62 137 (by decide) h2 (by intro c; cases c <;> decide)
  have h4 : ∀ c, lo_weisstein_c73_4 c * 10 ^ 474 ≤ R4.sz c :=
    stepLo_tbl tblT3c lo_weisstein_c73_3 lo_weisstein_c73_4 R3.sz 137 63 474 (by decide) h3 (by intro c; cases c <;> decide)
  have hM_lo : sumListSizes codeC4b (tupleSz lo_weisstein_c73_4 4) * 10 ^ 1896 ≤ sumListSizes codeC4b (tupleSz R4.sz 4) :=
    stepFinal_code codeC4b lo_weisstein_c73_4 R4.sz 474 1896 (by decide) h4
  have hu0 := powLe_base 36364902424619381
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 13224061283520885350329427209) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 17487579683031604567761786084840) (by decide)
  have hu3 := powLe_sq hu2 (sh := 31) (by decide) (U' := 30581544317037975528316301309079) (by decide)
  have hu4 := powLe_sq hu3 (sh := 31) (by decide) (U' := 93523085281495769709333435589501) (by decide)
  have hu5 := powLe_cube hu4 (sh := 64) (by decide) (U' := 81800597640569922017982798450373) (by decide)
  have hu6 := powLe_cube hu5 (sh := 64) (by decide) (U' := 54735542895711202962306621033504) (by decide)
  have hu7 := powLe_cube hu6 (sh := 64) (by decide) (U' := 16398657298049602051353557770460) (by decide)
  have hu8 := powLe_cube hu7 (sh := 62) (by decide) (U' := 44098606893479897730026778949290) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R4.sz 4), hM,
    powLe_finish hu8 hM_lo (by decide) (by decide)⟩

#print axioms t_c57_weisstein_bound
#print axioms t_c73_weisstein_bound

def mixed_c57_lo0 : Letter → Nat
  | .B => 643302
  | .N => 640053
  | .A => 3249
  | .D => 3249
  | .O => 3249
  | .H => 3249
  | .V => 3249

def mixed_c57_lo1 : Letter → Nat
  | .B => 413879687208
  | .N => 409710066813
  | .A => 4159064394
  | .D => 4159064394
  | .O => 4159064394
  | .H => 4159064394
  | .V => 4159064394

def mixed_c57_lo2 : Letter → Nat
  | .B => 70939268969966568243442702131977
  | .N => 68796799365977260686714051429910
  | .A => 2158360724205455976613918078258
  | .D => 2094450829787752869975121931825
  | .O => 0
  | .H => 2115766061224801343003235531986
  | .V => 2136973367439383747813485265818

def mixed_c57_lo3 : Letter → Nat
  | .B => 35894700013022163910518526572060
  | .N => 32662279362129399451411906315356
  | .A => 3348012098267458552006605609217
  | .D => 2973910483768125669183163506363
  | .O => 0
  | .H => 3097732012609601012311902185835
  | .V => 3220923430241897244936986173713

def mixed_c57_lo4 : Letter → Nat
  | .B => 48497892172175261761128945179529
  | .N => 36059144682805580345874868411828
  | .A => 13777052777173875300200517643750
  | .D => 9517921633377844979421328097894
  | .O => 0
  | .H => 10895368307087471990502203244890
  | .V => 12264820971809995881671470181921

theorem t_mixed_c57_lower_bound :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 57) 864) M ∧
      28362066152175756 ^ 864 ≤ M * (10 ^ 15) ^ 864 := by
  let R0 := (hstarOddRichPortSystem 7 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 2) (by omega) (liftT2a R0)
  let R2 := repackSep (a := 8) (b := 3) (by omega) (liftT3c R1)
  let R3 := repackSep (a := 24) (b := 3) (by omega) (liftT3c R2)
  let R4 := repackSep (a := 72) (b := 3) (by omega) (liftT3c R3)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 57) 864) (sumListSizes codeC4b (tupleSz R4.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 57) 216 4 _ (by omega) (liftC4b R4)
  have h0 : ∀ c, mixed_c57_lo0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, mixed_c57_lo1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT2a mixed_c57_lo0 mixed_c57_lo1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, mixed_c57_lo2 c * 10 ^ 3 ≤ R2.sz c :=
    stepLo_tbl tblT3c mixed_c57_lo1 mixed_c57_lo2 R1.sz 0 3 3 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, mixed_c57_lo3 c * 10 ^ 73 ≤ R3.sz c :=
    stepLo_tbl tblT3c mixed_c57_lo2 mixed_c57_lo3 R2.sz 3 64 73 (by decide) h2 (by intro c; cases c <;> decide)
  have h4 : ∀ c, mixed_c57_lo4 c * 10 ^ 282 ≤ R4.sz c :=
    stepLo_tbl tblT3c mixed_c57_lo3 mixed_c57_lo4 R3.sz 73 63 282 (by decide) h3 (by intro c; cases c <;> decide)
  have hlo : sumListSizes codeC4b (tupleSz mixed_c57_lo4 4) * 10 ^ 1128 ≤ sumListSizes codeC4b (tupleSz R4.sz 4) :=
    stepFinal_code codeC4b mixed_c57_lo4 R4.sz 282 1128 (by decide) h4
  have hu0 := powLe_base 28362066152175756
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 8044067964203936937012527142) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 6470702941273207045943910117357) (by decide)
  have hu3 := powLe_sq hu2 (sh := 30) (by decide) (U' := 41869996554201732752457004724797) (by decide)
  have hu4 := powLe_sq hu3 (sh := 32) (by decide) (U' := 17530966114488649742164481418243) (by decide)
  have hu5 := powLe_sq hu4 (sh := 31) (by decide) (U' := 30733477290734926513923950008572) (by decide)
  have hu6 := powLe_cube hu5 (sh := 63) (by decide) (U' := 29029202291893688037722209035661) (by decide)
  have hu7 := powLe_cube hu6 (sh := 63) (by decide) (U' := 24462751598675836301783895823566) (by decide)
  have hu8 := powLe_cube hu7 (sh := 63) (by decide) (U' := 14639151866725452235811167330388) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R4.sz 4), hM, powLe_finish hu8 hlo (by decide) (by decide)⟩

def mixed_c73_lo0 : Letter → Nat
  | .B => 1742583
  | .N => 1737254
  | .A => 5329
  | .D => 5329
  | .O => 5329
  | .H => 5329
  | .V => 5329

def mixed_c73_lo1 : Letter → Nat
  | .B => 3036709104853
  | .N => 3018165053480
  | .A => 18515653132
  | .D => 18515653132
  | .O => 18515653132
  | .H => 18515653132
  | .V => 18515653132

def mixed_c73_lo2 : Letter → Nat
  | .B => 9222973505140726713789305
  | .N => 9110691607691549425748096
  | .A => 111766594450719818998720
  | .D => 111766594450719818998720
  | .O => 111766594450719818998720
  | .H => 111766594450719818998720
  | .V => 111766594450719818998720

def mixed_c73_lo3 : Letter → Nat
  | .B => 78523144174490649053243262004104
  | .N => 75658424881005728232806408298038
  | .A => 2885871331887745439558380217497
  | .D => 2783145845378630011035709947841
  | .O => 0
  | .H => 2817445864504849459791623226228
  | .V => 2851431052779356775732841085624

def mixed_c73_lo4 : Letter → Nat
  | .B => 48801884440889175442761856753400
  | .N => 43508389397210467600331336720574
  | .A => 5511170540177942615558069340392
  | .D => 4779382742910722644740237547603
  | .O => 0
  | .H => 5021480856854254395390953204150
  | .V => 5261347708366569942941087871086

def mixed_c73_lo5 : Letter → Nat
  | .B => 12440500017954144920330744536738
  | .N => 8683643276066731950585759959726
  | .A => 4220136961544884826568968413308
  | .D => 2714182708757133179907764231452
  | .O => 0
  | .H => 3198620122890477441423959763711
  | .V => 3678088387262986668992576275127

theorem t_mixed_c73_lower_bound :
    ∃ M : Nat, HasIndepSetOfSize (strongPow (cycleGraph 73) 1728) M ∧
      36364949330019131 ^ 1728 ≤ M * (10 ^ 15) ^ 1728 := by
  let R0 := (hstarOddRichPortSystem 9 (by omega) (by omega)).toSepRealisation
  let R1 := repackSep (a := 4) (b := 2) (by omega) (liftT2a R0)
  let R2 := repackSep (a := 8) (b := 2) (by omega) (liftT2a R1)
  let R3 := repackSep (a := 16) (b := 3) (by omega) (liftT3c R2)
  let R4 := repackSep (a := 48) (b := 3) (by omega) (liftT3c R3)
  let R5 := repackSep (a := 144) (b := 3) (by omega) (liftT3c R4)
  have hM : HasIndepSetOfSize (strongPow (cycleGraph 73) 1728) (sumListSizes codeC4b (tupleSz R5.sz 4)) :=
    hasIndepSet_repackPow (cycleGraph 73) 432 4 _ (by omega) (liftC4b R5)
  have h0 : ∀ c, mixed_c73_lo0 c * 10 ^ 0 ≤ R0.sz c := by
    intro c; dsimp only [R0]; rw [hstarOddRichPortSystem_sz]; cases c <;> decide
  have h1 : ∀ c, mixed_c73_lo1 c * 10 ^ 0 ≤ R1.sz c :=
    stepLo_tbl tblT2a mixed_c73_lo0 mixed_c73_lo1 R0.sz 0 0 0 (by decide) h0 (by intro c; cases c <;> decide)
  have h2 : ∀ c, mixed_c73_lo2 c * 10 ^ 0 ≤ R2.sz c :=
    stepLo_tbl tblT2a mixed_c73_lo1 mixed_c73_lo2 R1.sz 0 0 0 (by decide) h1 (by intro c; cases c <;> decide)
  have h3 : ∀ c, mixed_c73_lo3 c * 10 ^ 43 ≤ R3.sz c :=
    stepLo_tbl tblT3c mixed_c73_lo2 mixed_c73_lo3 R2.sz 0 43 43 (by decide) h2 (by intro c; cases c <;> decide)
  have h4 : ∀ c, mixed_c73_lo4 c * 10 ^ 193 ≤ R4.sz c :=
    stepLo_tbl tblT3c mixed_c73_lo3 mixed_c73_lo4 R3.sz 43 64 193 (by decide) h3 (by intro c; cases c <;> decide)
  have h5 : ∀ c, mixed_c73_lo5 c * 10 ^ 643 ≤ R5.sz c :=
    stepLo_tbl tblT3c mixed_c73_lo4 mixed_c73_lo5 R4.sz 193 64 643 (by decide) h4 (by intro c; cases c <;> decide)
  have hlo : sumListSizes codeC4b (tupleSz mixed_c73_lo5 4) * 10 ^ 2572 ≤ sumListSizes codeC4b (tupleSz R5.sz 4) :=
    stepFinal_code codeC4b mixed_c73_lo5 R5.sz 643 2572 (by decide) h5
  have hu0 := powLe_base 36364949330019131
  have hu1 := powLe_sq hu0 (sh := 25) (by decide) (U' := 13224095397748588445912648260) (by decide)
  have hu2 := powLe_sq hu1 (sh := 25) (by decide) (U' := 17487669908875539765324205529965) (by decide)
  have hu3 := powLe_sq hu2 (sh := 31) (by decide) (U' := 30581859884179102927940155170142) (by decide)
  have hu4 := powLe_sq hu3 (sh := 31) (by decide) (U' := 93525015397556309475019202615980) (by decide)
  have hu5 := powLe_sq hu4 (sh := 32) (by decide) (U' := 87469285051131447720426453032924) (by decide)
  have hu6 := powLe_sq hu5 (sh := 32) (by decide) (U' := 76508758273560873488555884297386) (by decide)
  have hu7 := powLe_cube hu6 (sh := 64) (by decide) (U' := 44785090942434983817457792402060) (by decide)
  have hu8 := powLe_cube hu7 (sh := 63) (by decide) (U' := 89825652646431805389301351661520) (by decide)
  have hu9 := powLe_cube hu8 (sh := 64) (by decide) (U' := 72477156119857440043532681943951) (by decide)
  exact ⟨sumListSizes codeC4b (tupleSz R5.sz 4), hM, powLe_finish hu9 hlo (by decide) (by decide)⟩

#print axioms t_mixed_c57_lower_bound
#print axioms t_mixed_c73_lower_bound

end

end InfiniteFamily
