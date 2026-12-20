"""Regression checks for the released paper, finite data and Lean audit.

Run with Python 3.12 from any directory. No network access is needed.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
SOURCE = LEAN / "ZeroErrorFrontier" / "SeparationCalculus.lean"
DATA = [
    (25, 144, 12344900235675682, "c25_world_record"),
    (41, 432, 20356925009821411, "c41_world_record"),
    (57, 864, 28362066152175756, "mixed_c57_lower_bound"),
    (73, 1728, 36364949330019131, "mixed_c73_lower_bound"),
    (57, 1296, 28362024696562072, "c57_world_record"),
    (73, 1296, 36364873243254030, "c73_world_record"),
    (57, 1296, 28362057945182965, "c57_weisstein_bound"),
    (73, 1296, 36364902424619381, "c73_weisstein_bound"),
]
PALOMAR = json.loads((LEAN / "comparator.json").read_text(encoding="utf-8"))
EXPECTED = [
    "Solution.t1_infinite_family_cgr_beat",
    "Solution.t2_c25_new_world_record",
    "Solution.t3_c41_world_record",
    "Solution.t4_c57_world_record",
    "Solution.t5_c73_world_record",
    *["InfiniteFamily.t_" + DATA[i][3] for i in (6, 7, 2, 3)],
    *PALOMAR["theorem_names"],
    "OddCycleInfiniteFamily.current_lower_bounds",
]


def audit(output):
    # Lean may break a long list of dependencies over several lines.
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    if sorted(k for k, _ in entries) != sorted(EXPECTED):
        raise ValueError("missing, repeated or unexpected declaration")
    for decl, values in entries:
        actual = {a.strip() for a in values.split(",")}
        if actual != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axiom list for {decl}: {values}")


class ReleaseTests(unittest.TestCase):
    def test_axiom_coverage(self):
        source = (LEAN / "VerifyAxioms.lean").read_text(encoding="utf-8")
        self.assertEqual(15, len(set(EXPECTED)))
        self.assertCountEqual(re.findall(r"^#print axioms (\S+)$", source, re.M), EXPECTED)
        case = "\n".join(f"'{n}' depends on axioms: [propext,\nClassical.choice, Quot.sound]"
                         for n in EXPECTED)
        audit(case)
        for bad in (case.split("\n", 2)[-1], case.replace("propext", "sorryAx", 1),
                    case + "\n" + case, case.replace("Quot.sound", "custom", 1)):
            with self.assertRaises(ValueError):
                audit(bad)

    def test_exact_targets(self):
        lean = (LEAN / "InfiniteFamily.lean").read_text(encoding="utf-8")
        combined = (LEAN / "CurrentBounds.lean").read_text(encoding="utf-8")
        paper = (ROOT / "paper/main.tex").read_text(encoding="utf-8")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        output = subprocess.check_output(
            [sys.executable, "-I", "-B", ROOT / "verify.py", "--controls"], text=True)
        self.assertEqual(8, output.count("[PASS]"))
        self.assertEqual(2, output.count("REJECTED OK"))
        for i, (n, p, t, name) in enumerate(DATA):
            val = f"{t // 10**15}.{t % 10**15:015d}"
            block = lean.split(f"theorem t_{name} :", 1)[1].split(":= by", 1)[0]
            self.assertIn(f"(cycleGraph {n}) {p}) M", block)
            self.assertIn(f"{t} ^ {p} ≤ M * (10 ^ 15) ^ {p}", block)
            self.assertRegex(paper, rf"(?m)^{n} & {p} & [^\n]* & {re.escape(val)}\\")
            self.assertRegex(output, rf"p=\s*{p}, [^\n]*Theta\(C_{n}\) >= {re.escape(val)} ")
            if i < 4:
                self.assertIn(f"Certifies {n} {p} {t}", combined)
                self.assertIn(f"| {n} | {p} | {val} |", readme)

    def test_mixed_line_endings(self):
        raw = SOURCE.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            results = []
            for ending in ("\n", "\r\n"):
                file = Path(tmp) / "tables.lean"
                file.write_bytes(raw.replace("\n", ending).encode())
                results.append(json.loads(subprocess.check_output(
                    ["node", ROOT / "verify_mixed.cjs", file])))
        self.assertEqual(results[0], results[1])
        result = results[0]
        self.assertEqual(result["controls"], {"T2a": "rejected", "C4b": "rejected"})
        self.assertEqual(result["checks"], 4493)
        self.assertEqual([x["tested"] for x in result["out"]], [1224] * 4)
        for item, (n, p, t, _) in zip(result["out"], DATA[:4], strict=True):
            best = item["best"]
            self.assertEqual((item["n"], best["p"], int(best["d"])), (n, p, t))
            scaled = int(best["N"]) * (10**15)**p
            self.assertLessEqual(t**p, scaled)
            self.assertLess(scaled, (t + 1)**p)

    def test_paper_source(self):
        with tarfile.open(ROOT / "dist/arxiv_submission.tar.gz") as archive:
            self.assertEqual(archive.getnames(), ["main.tex"])
            self.assertEqual(archive.extractfile("main.tex").read(),
                             (ROOT / "paper/main.tex").read_bytes())

    def test_manifest(self):
        paths = set()
        for line in (ROOT / "CHECKSUMS.sha256").read_text(encoding="ascii").splitlines():
            expected, name = line.split("  ", 1)
            self.assertNotIn(name, paths)
            paths.add(name)
            data = (ROOT / name).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), expected, name)
        for path in [*LEAN.glob("*.lean"), *SOURCE.parent.glob("*.lean"), SOURCE,
                     ROOT / "verify.py", ROOT / "verify_mixed.cjs", Path(__file__).resolve(),
                     ROOT / "paper/main.tex", ROOT / "dist/arxiv_submission.tar.gz",
                     ROOT / "dist/Donahue_2026_odd_cycle_infinite_family.pdf"]:
            self.assertIn(path.relative_to(ROOT).as_posix(), paths)


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--lean":
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
                             cwd=LEAN, stdout=subprocess.PIPE, encoding="utf-8")
        print(run.stdout)
        run.check_returncode()
        audit(run.stdout)
        print(f"Verified standard axioms for {len(EXPECTED)} declarations.")
    else:
        unittest.main(verbosity=2)
