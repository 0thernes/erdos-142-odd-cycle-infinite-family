# Infinite-Family Odd-Cycle Shannon-Capacity Beat ($C_{16j+9}$, $j \ge 1$) & Four World Records ($C_{25}, C_{41}, C_{57}, C_{73}$)

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Date:** December 15, 2026  
**Status:** Unrefereed research preprint & machine-checked Lean 4.35.0 artifact. Exact $\Theta(C_n)$ for odd $n \ge 7$ remains **OPEN**.

---

## Unreleased: credited same-power and mixed-lift improvements

| Cycle | Weisstein's four T3c lifts, then C4b (power 1,296) | Mixed-lift lower bound |
|---|---:|---:|
| C57 | 28.362057945182965 | 28.362066152175756 (power 864) |
| C73 | 36.364902424619381 | 36.364949330019131 (power 1,728) |

Eric W. Weisstein identified the all-T3c improvements. The follow-up mixed search uses one T2a lift for C57 and two for C73, then three T3c lifts and C4b. The four new finite integer existence theorems are public in the Lean module InfiniteFamily. The v1.0.0 challenge types, archival release PDF, C25/C41 bounds and the infinite-family theorem are unchanged. The new results are lower bounds, not exact capacities. Run node verify_mixed.cjs lean/ZeroErrorFrontier/SeparationCalculus.lean for a separate exact replay.

## Five Kernel-Checked Theorems (Zero-Mathlib Lean 4.35.0, `[propext, Classical.choice, Quot.sound]`)

1. **`Solution.t1_infinite_family_cgr_beat` (Universal All-$j \ge 1$ Infinite Family):**
   For EVERY integer $j \ge 1$, setting $k = 2j + 1$, $n = 8k + 1 = 16j + 9$, $M_k = 4k^2 + j = (n^2 - n - 8)/16$, and $m = M_k - 2$:
   $$\alpha\!\left(C_{16j+9}^{\boxtimes 16}\right) \ge \left(M_k^4 + 6m^2 + 8m + 6\right) n^8 = \left(M_k^4 + 6M_k^2 - 16M_k + 14\right) n^8 > (M_k n^2)^4.$$
   Strictly improves Codenotti–Gerace–Resta (2003) Theorem 1 across infinitely many odd cycles $C_{25}, C_{41}, C_{57}, C_{73}, C_{89}, \dots$.
2. **`Solution.t2_c25_new_world_record` ($C_{25}$, $p = 144$, `T3c -> T3c -> C4b`):**
   $\Theta(C_{25}) \ge \mathbf{12.344900235675682}$ (strictly improves Donahue Nov 2026 MathWorld-cited `12.344196091426841` by `+0.000704`, and CGR 2003 `12.331629` by `+0.013272`).
3. **`Solution.t3_c41_world_record` ($C_{41}$, $p = 432$, `T3c -> T3c -> T3c -> C4b`):**
   $\Theta(C_{41}) \ge \mathbf{20.356925009821411}$ (`+0.007977` over CGR 2003 Table 1 `20.348948`).
4. **`Solution.t4_c57_world_record` ($C_{57}$, $p = 1296$, `T3c -> T3e -> T3c -> T3c -> C4b`):**
   $\Theta(C_{57}) \ge \mathbf{28.362024696562072}$ (`+0.005651` over CGR 2003 Table 1 `28.356374`).
5. **`Solution.t5_c73_world_record` ($C_{73}$, $p = 1296$, `T3e -> T3e -> T3c -> T3c -> C4b`):**
   $\Theta(C_{73}) \ge \mathbf{36.364873243254030}$ (`+0.004370` over CGR 2003 Theorem 1 `36.360504`).

## Verification

```bash
python3 -I -B verify.py --controls
cd lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean && lake env leanchecker --fresh Solution
```
