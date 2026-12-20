#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Check the family polynomial and all eight finite floors using integer arithmetic.

Run python3 -I -B verify.py --controls. This script consumes the literal
tables in the Lean source. It does not construct the underlying graph ports.
"""
from __future__ import annotations

import pathlib
import re
import sys


def load_tables(lean_file: pathlib.Path):
    text = lean_file.read_text(encoding="utf-8")

    def parse_tbl(name: str, arity: int, total: int):
        m = re.search(rf"def {name} : Letter → List \(Fin {arity} → Letter\)(.*?)(?:\n\n(?:/--|def |theorem ))", text, re.DOTALL)
        if m is None:
            raise ValueError(f"missing {name}")
        arms = re.split(r"\n\s*\|\s*\.([BNADOHV])\s*=>", m.group(1))
        out = {}
        for i in range(1, len(arms), 2):
            ws = re.findall(r"mk" + str(arity) + r"\s+" + r"\s+".join([r"\.([BNADOHV])"] * arity), arms[i + 1])
            out[arms[i]] = ["".join(w) for w in ws]
        if list(out) != list("BNADOHV") or len(arms) != 15 or sum(map(len, out.values())) != total:
            raise ValueError(f"unexpected rows or word count in {name}")
        return out

    def parse_code(name: str, total: int):
        m = re.search(rf"def {name} : List \(Fin 4 → Letter\) :=(.*?)(?:\n\n(?:/--|def |theorem ))", text, re.DOTALL)
        if m is None:
            raise ValueError(f"missing {name}")
        ws = re.findall(r"mk4\s+" + r"\s+".join([r"\.([BNADOHV])"] * 4), m.group(1))
        if len(ws) != total:
            raise ValueError(f"unexpected length of {name}")
        return ["".join(w) for w in ws]

    return {
        "T2a": parse_tbl("tblT2a", 2, 20),
        "T3c": parse_tbl("tblT3c", 3, 48),
        "T3e": parse_tbl("tblT3e", 3, 53),
        "C4b": parse_code("codeC4b", 57),
    }


def apply_tbl(tbl, w):
    out = {}
    for k, words in tbl.items():
        s = 0
        for wd in words:
            p = 1
            for ch in wd:
                p *= w[ch]
            s += p
        out[k] = s
    return out


def eval_code(code, w):
    s = 0
    for wd in code:
        p = 1
        for ch in wd:
            p *= w[ch]
        s += p
    return s


def fmt15(x: int) -> str:
    return f"{x // 10**15}.{x % 10**15:015d}"


def verify_all(tamper_c25_plus1: bool = False, tamper_poly: bool = False) -> None:
    root = pathlib.Path(__file__).resolve().parent
    tables = load_tables(root / "lean" / "ZeroErrorFrontier" / "SeparationCalculus.lean")

    # The two polynomials in m have degree at most four. Five points suffice.
    for m in range(5):
        row = dict(zip("BNADOHV", [m + 1, m, 1, 1, 1, 1, 1], strict=True))
        if eval_code(tables["C4b"], row) != (m + 2)**4 + 6*m*m + 8*m + 6:
            raise ArithmeticError(f"C4b polynomial failed at m={m}")

    # Sample the full scaling separately. Lean proves the family for all j >= 1.
    for j in range(1, 51):
        k = 2 * j + 1
        n = 8 * k + 1
        M = 4 * k * k + j
        m = M - 2
        w0 = {"B": (M - 1) * n * n, "N": (M - 2) * n * n, "A": n * n, "D": n * n, "O": n * n, "H": n * n, "V": n * n}
        val = eval_code(tables["C4b"], w0)
        expected = (M**4 + 6 * m * m + 8 * m + 6 + (1 if tamper_poly else 0)) * ((n * n) ** 4)
        if val != expected:
            raise ArithmeticError(f"polynomial mismatch at j={j}")
        if not (val > (M * n * n) ** 4):
            raise ArithmeticError(f"strict beat failed at j={j}")

    # 2. Verify all 8 explicit 15-decimal tight integer floors
    records = [
        ("C_25", 3, ["T3c", "T3c", "C4b"], 12344900235675682 + (1 if tamper_c25_plus1 else 0)),
        ("C_41", 5, ["T3c", "T3c", "T3c", "C4b"], 20356925009821411),
        ("C_57", 7, ["T3c", "T3e", "T3c", "T3c", "C4b"], 28362024696562072),
        ("C_73", 9, ["T3e", "T3e", "T3c", "T3c", "C4b"], 36364873243254030),
        ("C_57 (Weisstein)", 7, ["T3c"] * 4 + ["C4b"], 28362057945182965),
        ("C_73 (Weisstein)", 9, ["T3c"] * 4 + ["C4b"], 36364902424619381),
        ("C_57 (mixed)", 7, ["T2a"] + ["T3c"] * 3 + ["C4b"], 28362066152175756),
        ("C_73 (mixed)", 9, ["T2a"] * 2 + ["T3c"] * 3 + ["C4b"], 36364949330019131),
    ]
    for name, k, seq, tgt in records:
        n = 8 * k + 1
        M = 4 * k * k + k // 2
        w = {"B": (M - 1) * n * n, "N": (M - 2) * n * n, "A": n * n, "D": n * n, "O": n * n, "H": n * n, "V": n * n}
        p = 4
        for t in seq[:-1]:
            w = apply_tbl(tables[t], w)
            p *= {"T2a": 2, "T3c": 3, "T3e": 3}[t]
        card = eval_code(tables[seq[-1]], w)
        p *= 4
        lhs = pow(tgt, p)
        rhs = card * pow(10**15, p)
        if not (lhs <= rhs):
            raise ArithmeticError(f"{name} lower bound failed: {tgt}^{p} > M*10^(15*{p})")
        # Also verify exact last-digit tightness: (tgt+1)^p > M*10^(15*p)
        if not (pow(tgt + 1, p) > rhs):
            raise ArithmeticError(f"{name} target not tight to last digit")
        print(f"  [PASS] {name} (p={p:4d}, {seq}): Theta(C_{n}) >= {fmt15(tgt)} (exact 15-dec floor, {len(str(card))} digits)")


if __name__ == "__main__":
    print("=== VERIFYING C4b POLYNOMIAL, j=1..50 AND 8 FINITE FLOORS ===")
    verify_all()
    if "--controls" in sys.argv:
        print("=== RUNNING 2 ADVERSARIAL NEGATIVE CONTROLS ===")
        try:
            verify_all(tamper_c25_plus1=True)
            raise RuntimeError("Control 1 unexpectedly passed")
        except ArithmeticError as e:
            if not str(e).startswith("C_25 lower bound failed"):
                raise
            print(f"  [CONTROL 1 REJECTED OK] C_25 target +1 ULP: {e}")
        try:
            verify_all(tamper_poly=True)
            raise RuntimeError("Control 2 unexpectedly passed")
        except ArithmeticError as e:
            if str(e) != "polynomial mismatch at j=1":
                raise
            print(f"  [CONTROL 2 REJECTED OK] tampered polynomial surplus: {e}")
        print("ALL 2/2 NEGATIVE CONTROLS REJECTED AS REQUIRED.")
